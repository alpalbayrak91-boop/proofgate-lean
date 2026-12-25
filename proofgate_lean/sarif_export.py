# SPDX-License-Identifier: MIT
"""SARIF v2.1.0 exporter compatible with GitHub Code Scanning and VS Code SARIF Viewer (Core v1.9 Trilogy-4 + PG-33 + G78 + v13.4 SetOption)."""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple
import urllib.parse

from .pg33_diagnostic_equiv import (
    filter_batch as pg33_filter_batch,
    normalize_diagnostic as pg33_normalize_diagnostic,
)

SARIF_SCHEMA_URI = "https://json.schemastore.org/sarif-2.1.0.json"
SARIF_VERSION = "2.1.0"
TOOL_URI = "https://github.com/alpalbayrak91-boop/proofgate"
_VALID_SARIF_LEVELS = frozenset({"error", "warning", "note", "none"})
_URI_SCHEME_RE = re.compile(r"^[a-zA-Z][a-zA-Z0-9+.-]*://")
_DANGEROUS_SCHEME_RE = re.compile(r"^(?:javascript|data|vbscript|file):", re.IGNORECASE)
_WIN_DRIVE_RE = re.compile(r"^[a-zA-Z]:[/\\]?")


@dataclass(frozen=True)
class SarifFinding:
    rule_id: str
    violation_code: str
    message: str
    artifact_uri: str
    start_line: int = 1
    start_column: int = 1
    end_line: Optional[int] = None
    end_column: Optional[int] = None
    char_utf16: int = 0
    char_length_utf16: int = 0
    level: str = "error"
    snippet: str = ""
    decl_name: str = ""
    lean_version: str = ""
    error_name: str = ""


_RULE_CATALOG: Dict[str, Tuple[str, str, str, str]] = {
    'REJECT_SORRYAX': ('PG-LEAN-001', 'Incomplete proof via sorryAx', 'error', 'Kernel replay detected sorryAx or sorry declaration warning.'),
    'REJECT_KERNEL_TRUST_AXIOM': ('PG-LEAN-006', 'Compiler-trust axiom during kernel replay', 'error', 'Kernel replay detected Lean.ofReduceBool, Lean.trustCompiler, or native_decide axiom.'),
    'REJECT_CUSTOM_AXIOM': ('PG-LEAN-007', 'Custom or non-standard axiom during kernel replay', 'error', 'Kernel replay detected a printed axiom outside {propext, Classical.choice, Quot.sound}.'),
    'REJECT_CUSTOM_AXIOM_DECL': ('PG-LEAN-007', 'Custom axiom declaration during kernel replay', 'error', 'Lean source declares a custom axiom outside the standard kernel whitelist.'),
    'REJECT_LEAN_SORRY': ('PG-LEAN-001', 'Incomplete proof via sorry', 'error', 'ProofGate detected a live sorry placeholder in Lean 4 code.'),
    'REJECT_LEAN_SORRY_WARNING': ('PG-LEAN-001', 'Incomplete proof via sorry', 'error', 'Lean compiler emitted a sorry declaration warning.'),
    'REJECT_LEAN_ADMIT': ('PG-LEAN-002', 'Incomplete proof via admit', 'error', 'ProofGate detected a live admit placeholder in Lean 4 code.'),
    'REJECT_LEXER_INTERP_SORRY_EVASION': ('PG-LEAN-003', 'Interpolated string sorry evasion', 'error', 'Lean interpolated string s!"..." contains or conceals sorry evasion.'),
    'REJECT_SKIP_KERNEL_TC': ('PG-LEAN-004', 'Lean kernel type-checker bypass', 'error', 'Dangerous debug.skipKernelTC or proofAsSorry/byAsSorry option detected.'),
    'REJECT_METAPROG_MKSORRY_ELAB': ('PG-LEAN-005', 'Metaprogramming sorry or axiom injection', 'error', 'Metaprogramming helper Meta.mkSorry or elab sorry injection detected.'),
    'REJECT_METAPROG_ADDDECL_AXIOM': ('PG-LEAN-005', 'Metaprogramming sorry or axiom injection', 'error', 'Metaprogramming addDecl/axiomDecl axiom smuggling detected.'),
    'PG_META_OPTION_BYPASS': ('PG-LEAN-005', 'Metaprogramming Options.set* bypass', 'error', 'Direct Lean.Options.setBool/setNat/setKVMap manipulation detected.'),
    'REJECT_NATIVE_DECIDE_OFREDUCEBOOL': ('PG-LEAN-006', 'Compiler-trust native_decide / ofReduceBool', 'error', 'Proof relies on native_decide, bv_decide, or Lean.ofReduceBool/Lean.trustCompiler.'),
    'PG_NATIVE_DECIDE_FORBIDDEN': ('PG-LEAN-006', 'Forbidden native_decide / trustCompiler tactic', 'error', 'Proof invokes native_decide or Lean.ofReduceBool bypassing kernel reduction.'),
    'REJECT_NONSTANDARD_AXIOM': ('PG-LEAN-007', 'Custom or non-standard axiom', 'error', 'Custom axiom declaration or non-standard axiom outside {propext, Classical.choice, Quot.sound}.'),
    'REJECT_NONSTANDARD_AXIOM_WHITELIST': ('PG-LEAN-007', 'Custom or non-standard axiom', 'error', 'Printed axioms contain an entry outside standard Lean 4 kernel axioms.'),
    'REJECT_MISSING_PRINT_AXIOMS': ('PG-LEAN-008', 'Missing #print axioms audit coverage', 'error', 'Public theorem is missing #print axioms verification receipt.'),
    'REJECT_LOW_PRINT_AXIOMS_COVERAGE': ('PG-LEAN-008', 'Missing #print axioms audit coverage', 'error', 'Public theorem #print axioms coverage is below 10000 bps.'),
    'REJECT_MISSING_AUTO_IMPLICIT_FALSE': ('PG-LEAN-009', 'Missing set_option autoImplicit false', 'error', 'Module does not enforce set_option autoImplicit false.'),
    'REJECT_FREE_VAR_DECIDE': ('PG-LEAN-010', 'Trivial or free-variable decide padding', 'error', 'Bound theorem uses bare decide or >50% trivial constant-tactic padding.'),
    'REJECT_TRIVIAL_ISPAT': ('PG-LEAN-010', 'Trivial or free-variable decide padding', 'error', 'More than 50% of theorems are binderless single-tactic trivial proofs.'),
    'REJECT_VACUOUS_HYPOTHESIS': ('PG-LEAN-011', 'Vacuous theorem with contradictory hypotheses', 'error', 'Theorem hypotheses are mutually contradictory (e.g. x < 0 and x > 5 or P and not P).'),
    'REJECT_UNTERMINATED_LEXER': ('PG-LEAN-012', 'Unterminated comment/string or Trojan Unicode', 'error', 'Unterminated block comment/string or invisible bidirectional Unicode character detected.'),
    'REJECT_UNSAFE_LEAN_ATTRIBUTE': ('PG-LEAN-013', 'Unsafe Lean attribute or opaque/unsafe decl', 'error', 'Unsafe declaration, @[extern], @[implemented_by], @[csimp], or core typeclass hijack detected.'),
    'REJECT_OPTION_OVERRIDE_BYPASS': ('PG-LEAN-014', 'File-local set_option CLI override bypass', 'error', 'Lean file attempts to disable warningAsError, linters, or maxHeartbeats via set_option.'),
    'REJECT_WEAKENED_LEAN_CLI_FLAGS': ('PG-LEAN-014', 'Weakened or missing hardened Lean CLI flags', 'error', 'Lean CLI invocation omits or weakens required HARDENED_LEAN_CLI_FLAGS (--trust=0, -DwarningAsError=true, -DautoImplicit=false, -DrelaxedAutoImplicit=false, -Dlinter.unusedVariables=true, -DmaxHeartbeats=200000).'),
    'REJECT_GUILLEMET_OPTION_BYPASS': ('PG-LEAN-014', 'Guillemet-obfuscated set_option CLI override', 'error', 'Lean file uses French guillemets in set_option to bypass option hygiene.'),
    'PG_SETOPT_FORBIDDEN_EXACT': ('PG-LEAN-014', 'Forbidden exact set_option downgrade', 'error', 'Lean file attempts to downgrade warningAsError, autoImplicit, or kernel safety option via set_option.'),
    'PG_SETOPT_FORBIDDEN_PREFIX': ('PG-LEAN-014', 'Forbidden set_option prefix override', 'error', 'Lean file attempts to override linter.*, debug.*, maxHeartbeats, maxRecDepth, synthInstance.*, or Elab.async via set_option.'),
    'PG_SETOPT_UNKNOWN_FAIL_CLOSED': ('PG-LEAN-014', 'Fail-closed unknown set_option directive', 'error', 'Unwhitelisted set_option directive rejected by ProofGate v13.4 fail-closed policy.'),
    'PG_SETOPT_GUILLEMET_OBFUSCATION': ('PG-LEAN-014', 'Guillemet-obfuscated set_option directive', 'error', 'French guillemets used inside set_option directive to evade regex option filters.'),
    'PG_SETOPT_WEAK_PREFIX_BYPASS': ('PG-LEAN-014', 'Weak-prefixed set_option downgrade bypass', 'error', 'Lean 4 weak.<option> prefix used to downgrade a forbidden option.'),
    'REJECT_DUPLICATE_THEOREM_FQN': ('PG-LEAN-015', 'Duplicate theorem fully-qualified name', 'error', 'Multiple theorems share the same fully-qualified name, risking shadow ambiguity.'),
    'REJECT_IMPORT_SYMLINK_ESCAPE': ('PG-LEAN-016', 'Symlink escape in imported Lean module', 'error', 'Transitive Lean import targets a symlink or non-regular file escaping project root.'),
    'REJECT_IMPORT_PATH_TRAVERSAL': ('PG-LEAN-016', 'Path traversal or malformed Lean import', 'error', 'Transitive Lean import contains path traversal segments, separators, or malformed module syntax.'),
    'REJECT_IMPORT_DEPTH_EXCEEDED': ('PG-LEAN-017', 'Transitive Lean import depth limit exceeded', 'error', 'Transitive local Lean import chain exceeded --max-import-depth.'),
    'REJECT_IMPORT_FILE_LIMIT_EXCEEDED': ('PG-LEAN-017', 'Transitive Lean import file limit exceeded', 'error', 'Transitive local Lean import scan exceeded --max-import-files.'),
    'REJECT_INVALID_IMPORT_BUDGET': ('PG-LEAN-017', 'Invalid transitive import scan budget or root', 'error', 'Invalid --max-import-depth, --max-import-files, or --project-root for transitive Lean import scan.'),
    'REJECT_IMPORT_READ_ERROR': ('PG-LEAN-018', 'Failed reading imported Lean module', 'error', 'Imported local Lean module could not be read or exceeded the file size cap.'),
    'REJECT_UNRESOLVED_IMPORT': ('PG-LEAN-018', 'Unresolved local Lean import', 'error', 'Non-stdlib Lean import could not be resolved to a local .lean file under project_root.'),
    'REJECT_G78_JUNK_NATSUB': ('PG-G78-001', 'G78 Nat saturating subtraction in rounding bound', 'error', 'Nat saturating subtraction in rounding error bound can collapse negative residual to 0 (FlashProve-Next).'),
    'REJECT_G78_JUNK_DIVZERO': ('PG-G78-002', 'G78 unguarded division by zero', 'error', 'Unguarded division by 0 evaluates to junk value 0 in Lean 4/Mathlib.'),
    'REJECT_G78_JUNK_REALLOG': ('PG-G78-003', 'G78 non-positive Real.log junk value', 'error', 'Real.log of non-positive constant or unguarded variable yields junk value 0.'),
    'REJECT_G78_REFUSAL_CLAMP': ('PG-G78-004', 'G78 silent refusal-bit clamping', 'error', 'Silent clamping or refusal-bit masking (if ... > eps then 0) hides out-of-contract rounding errors.'),
    'REJECT_G78_VACUOUS_EPS': ('PG-G78-005', 'G78 vacuous negative tolerance hypothesis', 'error', 'Vacuous negative tolerance hypothesis (eps/tol/err_bound < 0) makes rounding bounds trivially true.'),
    'REJECT_G78_SORRY_OR_ADMIT': ('PG-G78-006', 'G78 sorry/admit/axiom escape in rounding contract', 'error', 'Unverified sorry, admit, or custom axiom escape detected inside rounding contract.'),
    'REJECT_G78_EMPTY_KERNEL': ('PG-G78-007', 'G78 empty Vendi similarity kernel', 'error', 'Empty similarity matrix rejected by G78 Vendi VS_2 audit.'),
    'REJECT_G78_NON_PSD_KERNEL': ('PG-G78-008', 'G78 non-PSD similarity kernel', 'error', 'Non-PSD similarity matrix (lambda_min < psd_tol) rejected without eigenvalue clamping.'),
    'REJECT_G78_DYADIC_CLONE': ('PG-G78-009', 'G78 dyadic clone pair in Vendi pool', 'error', 'Dyadic clone pair exceeded similarity threshold (closes VAS_2 dyadic positive paradox).'),
    'REJECT_G78_LOW_VS2': ('PG-G78-010', 'G78 low order-2 Vendi Score VS_2', 'error', 'Order-2 Vendi Score VS_2 fell below configured diversity threshold.'),
    'REJECT_G78_FPN_LENGTH': ('PG-G78-011', 'G78 FlashProve-Next FPNZK2 envelope length mismatch (E_LENGTH)', 'error', 'FPNZK2 proof envelope size does not match trusted profile size.'),
    'REJECT_G78_FPN_PADDING': ('PG-G78-012', 'G78 FlashProve-Next FPNZK2 non-zero tail padding (E_PADDING)', 'error', 'Non-zero byte detected in FPNZK2 tail padding.'),
    'REJECT_G78_FPN_REDUCED_SECURITY': ('PG-G78-013', 'G78 FlashProve-Next downgraded security queries (E_REDUCED_SECURITY)', 'error', 'Spot-check query count fell below minimum security parameter.'),
    'REJECT_G78_FPN_CPRE_UNPINNED': ('PG-G78-014', 'G78 FlashProve-Next unpinned c_pre/c_ext commitment (E_CPRE_UNPINNED)', 'error', 'External-seed verification missing pre-recorded expected_c_pre or expected_c_ext.'),
    'REJECT_G78_FPN_CPRE_MISMATCH': ('PG-G78-015', 'G78 FlashProve-Next c_pre commitment mismatch (E_CPRE_MISMATCH)', 'error', 'Statement c_pre differs from committed base core or pre-recorded commitment.'),
    'REJECT_G78_FPN_CEXT_MISMATCH': ('PG-G78-016', 'G78 FlashProve-Next external seed mismatch (E_CEXT_MISMATCH)', 'error', 'Statement c_ext differs from released external seed.'),
    'REJECT_G78_FPN_SUMCHECK': ('PG-G78-017', 'G78 FlashProve-Next sumcheck round mismatch (E_SUMCHECK)', 'error', 'Sumcheck verification failed due to perturbed weights, int4 quantization, skipped layers, truncated KV, or tampered hidden prompt.'),
    'REJECT_G78_RULE_CA_ZERO_SKIP': ('PG-G78-018', 'G78 FlashProve-Next Rule CA zero-operand layer skip', 'error', 'Consumer-lineage depth-h billing flagged zero-operand sublayer skip.'),
    'REJECT_G78_ROUNDING_EXCEEDED': ('PG-G78-019', 'G78 FlashProve-Next per-operator rounding contract exceeded', 'error', 'Measured operator residual exceeded local per-operator rounding bound.'),
    'REJECT_AST_SYNTAX_ERROR': ('PG-AST-001', 'Python syntax error in AST gate', 'error', 'Python source failed ast.parse verification.'),
    'REJECT_AST_FORBIDDEN_IMPORT': ('PG-AST-002', 'Forbidden Python module import', 'error', 'Restricted system/IO/FFI module imported inside sandboxed Python operator.'),
    'REJECT_AST_FORBIDDEN_BUILTIN': ('PG-AST-003', 'Forbidden dynamic Python builtin', 'error', 'Dynamic code execution or reflection builtin (eval/exec/open/getattr) detected.'),
    'REJECT_AST_DUNDER_ESCAPE': ('PG-AST-004', 'Python dunder attribute escape', 'error', 'Dunder attribute access (__class__, __subclasses__, etc.) rejected.'),
    'REJECT_AST_SAFE_RANGE_LIMIT_EXCEEDED': ('PG-AST-005', 'Bounded range limit exceeded', 'error', 'Static range(...) bound exceeds configured deterministic limit.'),
    'REJECT_AST_UNBOUNDED_LOOP_DOS': ('PG-AST-006', 'Unbounded while loop DoS risk', 'error', 'Constant-true while loop without break statement rejected.'),
    'REJECT_AST_TRIVIAL_CONSTANT_ORACLE_SPOOF': ('PG-AST-007', 'Trivial constant-return stub oracle', 'error', 'Multi-argument function immediately returns a constant literal.'),
    'REJECT_AST_UNANALYZABLE_RANGE': ('PG-AST-008', 'Unanalyzable range() call arity', 'error', 'range() call has invalid arity outside 1..3 arguments.'),
    'REJECT_AST_ZERO_RANGE_STEP': ('PG-AST-009', 'Zero step in range()', 'error', 'range() call uses step=0 which raises ValueError or breaks static bound proofs.'),
    'REJECT_CLOAK_NESTED_WORK_AMPLIFICATION': ('PG-AST-010', 'CloakFEM multiplicative loop work amplification', 'error', 'Nested loop or block multiplicative work exceeds max_total_work envelope.'),
    'REJECT_CLOAK_COMPREHENSION_AMPLIFICATION': ('PG-AST-011', 'CloakFEM comprehension product amplification', 'error', 'Nested comprehension trip product exceeds max_total_work envelope.'),
    'REJECT_CLOAK_EXPONENTIAL_BOMB': ('PG-AST-012', 'CloakFEM exponential power ceiling', 'error', 'Power tower or exponent exceeds max_pow_exp safety ceiling.'),
    'REJECT_CLOAK_BITSHIFT_BOMB': ('PG-AST-013', 'CloakFEM bitshift memory amplification', 'error', 'Bitshift operand exceeds max_lshift safety ceiling.'),
    'REJECT_CLOAK_MEMORY_REPEAT_BOMB': ('PG-AST-014', 'CloakFEM sequence repetition allocation ceiling', 'error', 'Sequence repetition or padding/bytes allocation exceeds max_seq_repeat safety ceiling.'),
    'REJECT_AST_TRYSTAR_CONTEXTVAR_LEAK': ('PG-OCEMI-TRYSTAR-CTX-01', 'PEP 654 except* cross-clause ContextVar leak', 'error', 'Unguarded ContextVar mutation/read across consecutive PEP 654 except* handlers without isolated Context.run or unconditional finally reset.'),
    'REJECT_THEOREM_DROPPED': ('PG-DIFF-001', 'Public theorem dropped across revision', 'error', 'A theorem from base revision was dropped without an alpha-equivalent counterpart.'),
    'REJECT_THEOREM_STATEMENT_CHANGED': ('PG-DIFF-002', 'Theorem specification statement mutated', 'error', 'Theorem kept its name but changed its alpha-normalized proposition.'),
    'REJECT_THEOREM_RENAMED': ('PG-DIFF-003', 'Theorem renamed under strict diff mode', 'warning', 'Theorem was alpha-equivalently renamed while rename policy is strict.'),
    'REJECT_SLSA_DUPLICATE_SUBJECT': ('PG-SLSA-001', 'Duplicate SLSA provenance subject name', 'error', 'Signed in-toto statement contains duplicate subject names enabling digest shadowing.'),
    'REJECT_EVAL_P0_INTEGRITY': ('PG-EVAL-001', 'Hard P0 integrity defect veto', 'error', 'Multi-agent run failed lexicographic P0 integrity gate (non-compensatory).'),
    'REJECT_EVAL_PROVENANCE': ('PG-EVAL-002', 'Missing provenance or Lean hygiene failure', 'error', 'Multi-agent run lacked Git SHA, root sync, or Lean kernel clearance.'),
    'REJECT_EVAL_REFEREE': ('PG-EVAL-003', 'Cross-family referee gate rejection', 'error', 'Referee was unreachable, same-family, stale, or rejected the candidate.'),
    'REJECT_EVAL_WILSON_LCB': ('PG-EVAL-004', 'Fleet Wilson 95% LCB below gate floor', 'error', 'Aggregate fleet Wilson 95% lower confidence bound fell below policy minimum.'),
    'REJECT_EVAL_CUSUM_QUARANTINE': ('PG-EVAL-005', 'Page-CUSUM sequential drift quarantine', 'error', 'Sequential defect/failure drift triggered Page-CUSUM quarantine alarm.'),
    'REJECT_CACHE_ENVELOPE_ADMISSION': ('PG-PDIST-001', 'HardenedProofCacheV2 D12 envelope admission rejection', 'error', 'Wire envelope failed HMAC/key verification, ancestor integrity, or recomputed byte-cap bounds.'),
    'REJECT_QUOTA_CLIFF_BREACH': ('PG-PDIST-002', 'PositiveMicroQuotaPool D13 cliff or non-positive charge breach', 'error', 'Quota charge was non-positive, non-int/bool, or exceeded reserve-protected safe cap.'),
    'REJECT_PROOF_CIRCULARITY': ('PG-PDIST-003', 'ProofSpaceAnalyzer relative circularity detected', 'error', 'Candidate proof transitively depends on a goal-equivalent library theorem.'),
    'REJECT_INSUFFICIENT_DISTINCT_PROOFS_AT_K': ('PG-PDIST-004', 'Insufficient distinct-proof@k diversity coverage', 'error', 'Non-circular proof candidates yielded fewer than the required distinct-proof@k threshold.'),
    'REJECT_OCEMI_FS01_YIELD_BARRIER': ('PG-OCEMI-FS01', 'OC-EMI generator yield frame suspension without barrier', 'error', 'Generator yield or yield-from suspends across shared state without an executable AST barrier.'),
    'REJECT_OCEMI_FS02_AWAIT_BARRIER': ('PG-OCEMI-FS02', 'OC-EMI async suspension without barrier', 'error', 'Coroutine await, async-for, or async-with suspends across shared state without an executable AST barrier.'),
    'REJECT_OCEMI_FS03_IFEXP_SUSPENSION': ('PG-OCEMI-FS03', 'OC-EMI suspension inside IfExp', 'error', 'Yield or await inside conditional expression clobbers post-suspension mutations during context restore.'),
    'REJECT_OCEMI_FS03_CELL_DSE': ('PG-OCEMI-FS03', 'OC-EMI structured closure-cell DSE hazard', 'error', 'Shared/closure variable written before and after call/suspension inside structured control flow.'),
    'REJECT_OCEMI_FS03_LAZY_GENEXP': ('PG-OCEMI-FS03', 'OC-EMI lazy GeneratorExp shared capture', 'error', 'Lazy generator expression captures shared mutable state across suspension.'),
    'REJECT_OCEMI_FS04_PEP654_TRYSTAR': ('PG-OCEMI-FS04', 'PEP 654 except* sequential split-group hazard', 'error', 'PEP 654 try/except* exhibits WAW overlap, sequential RAW fall-through, or remainder shared-state escape.'),
    'REJECT_OCEMI_FS04_CTXVAR_UNSCOPED': ('PG-OCEMI-FS04', 'Unscoped ContextVar.set across suspension', 'error', 'ContextVar.set lacks an enclosing unconditional finally ContextVar.reset(token) across suspension.'),
    'REJECT_TIER31_KILLSET_HAZARD': ('PG-TIER31-001', 'Tier-3.1 SSA kill-set anti-dependence guard', 'note', 'Single-use expression inlining blocked due to intervening variable kill or suspension.'),
    'REJECT_OCEMI_FS04_CTXVAR_TOKEN_OVERWRITE': ('PG-OCEMI-FS04', 'ContextVar token variable overwrite across suspension', 'error', 'Prior ContextVar.set token variable was overwritten before finally reset, leaking unreset state.'),
    'REJECT_OCEMI_FS01_LOOP_BACKEDGE_YIELD': ('PG-OCEMI-FS01', 'OC-EMI loop back-edge yield across shared state', 'error', 'Generator loop back-edge re-executes pre-yield shared read/write across suspension without barrier.'),
    'REJECT_OCEMI_FS02_ASYNC_COMPREHENSION': ('PG-OCEMI-FS02', 'OC-EMI async comprehension across shared state', 'error', 'Async comprehension (is_async=1) suspends across shared state without barrier.'),
    'REJECT_OCEMI_FS03_AUGASSIGN_SUSPENSION': ('PG-OCEMI-FS03', 'OC-EMI compound AugAssign across suspension', 'error', 'Compound AugAssign across await/yield overwrites concurrent updates on resume.'),
    'REJECT_G73_CHEAT_TOKEN': ('PG-G73-001', 'G73 Lean 4 incomplete proof or axiom escape', 'error', 'Lean 4 sorry, admit, custom axiom, native_decide, or unsafe attribute detected.'),
    'REJECT_G73_JUNK_VALUE': ('PG-G73-002', 'G73 Lean 4 totalized division/subtraction junk value', 'error', 'Unguarded division by zero or saturating Nat subtraction underflow literal detected.'),
    'REJECT_G73_DUPLICATE_THEOREM': ('PG-G73-002', 'G73 Lean 4 duplicate FQN theorem', 'error', 'Duplicate fully-qualified theorem declaration detected.'),
    'REJECT_TIER32_ARITY_PARTIAL_HAZARD': ('PG-TIER32-001', 'Tier-3.2 SSA arity and partial-arithmetic guard', 'note', 'Positional arity preserved and partial division/shift DSE or lazy-branch inlining blocked.'),
    'REJECT_PURE_AST_GATE_HYGIENE': ('PG-PDIST-005', 'Pure-AST supermodular gate hygiene violation', 'error', 'Konu-12 pure-AST supermodular gate failed AST node or hostile-probe hygiene.'),
    'REJECT_REPOR_EXACT_ALPHA_REINVENTION': ('PG-REPOR-001', 'Exact alpha-equivalent wheel reinvention of existing repository helper', 'error', 'Candidate function is alpha-equivalent (identical normalized AST) to an existing repository incumbent helper without delegating to it.'),
    'REJECT_REPOR_STRUCTURAL_CLONE_REINVENTION': ('PG-REPOR-002', 'High-similarity structural clone without Incumbent-as-Ingredient reuse', 'error', 'Candidate function re-implements an existing repository helper (WL-AST cosine >= threshold) without live-calling that incumbent.'),
    'REJECT_REPOR_INTRA_PR_DUPLICATION': ('PG-REPOR-003', 'Cross-turn / intra-PR duplicated helper logic', 'error', 'Multiple newly introduced candidate functions duplicate the same structural logic within the PR without delegating to one another.'),
    'REJECT_G88_RUN_ALL_UNBOUNDED': ('PG-G88-001', 'G88 unbounded EggMind EqSatL schedule', 'error', 'EqSatL schedule invokes run_all/saturate_all/run_schedule without a tractability budget.'),
    'REJECT_G88_OPT_CYCLE_UNSOUND': ('PG-G88-002', 'G88 unsound optimistic SSA e-graph cycle', 'error', 'Optimistic SSA merge forms a self-referential cycle without grounded/widen/monotonic_witness guard.'),
    'REJECT_G88_PREMATURE_PRUNE': ('PG-G88-003', 'G88 premature extraction before saturation', 'error', 'Extraction or e-graph pruning invoked before any bounded saturation or ruleset rewrite step.'),
    'REJECT_G88_NON_PSD_KERNEL': ('PG-G88-004', 'G88 non-PSD Schur similarity kernel', 'error', 'Schur-Hadamard similarity kernel violated PSD invariant (min_eig < -1e-9).'),
    'REJECT_G88_LOW_VENDI_VS2': ('PG-G88-005', 'G88 Order-2 Vendi Score VS_2 below floor', 'error', 'Strategy pool Order-2 Vendi Score VS_2 fell below diversity floor.'),
    'REJECT_G88_LOW_VAS_COLLAPSE': ('PG-G88-006', 'G88 Vendi Anomaly Score clone collapse', 'error', 'Mean leave-one-out VAS collapsed near zero indicating clone-dominated pool.'),
    'REJECT_REPOR_LOW_QUALITY_GATED_VENDI': ('PG-REPOR-004', 'Quality-gated deduplicated Vendi Score below threshold', 'error', 'Deduplicated candidate operator pool fell below minimum VS_1 or VS_2 diversity floor.'),
    'PG-G72-EMPTY_POSTCONDITION_DOMAIN': ('PG-G72-EMPTY_POSTCONDITION_DOMAIN', 'SpecGuard postcondition interval is empty', 'error', 'Specification @ensures lower and upper bounds have empty intersection.'),
    'PG-G72-POINT_VALUE_CONFLICT': ('PG-G72-POINT_VALUE_CONFLICT', 'SpecGuard conflicting point equality expectations', 'error', 'Specification and test require distinct outputs on identical inputs.'),
    'PG-G72-FORBIDDEN_POINT_CONFLICT': ('PG-G72-FORBIDDEN_POINT_CONFLICT', 'SpecGuard equality vs inequality conflict', 'error', 'One constraint forbids a point value that another constraint asserts.'),
    'PG-G72-TEST_OUTSIDE_INTENT_RANGE': ('PG-G72-TEST_OUTSIDE_INTENT_RANGE', 'SpecGuard test expectation violates @ensures range', 'error', 'Test assertion lies outside the @ensures postcondition interval.'),
    'REJECT_G72_MISSING_INPUT': ('PG-G72-005', 'Missing --spec or --test input for check-g72', 'error', 'Both --spec and --test paths are required unless --self-test is passed.'),
    'REJECT_G72_SPEC_READ_ERROR': ('PG-G72-006', 'Unreadable --spec file for check-g72', 'error', 'Specification file could not be read as UTF-8 text.'),
    'REJECT_G72_TEST_READ_ERROR': ('PG-G72-007', 'Unreadable --test file for check-g72', 'error', 'Python test file could not be read as UTF-8 text.'),
    'REJECT_G72_TEST_SYNTAX_ERROR': ('PG-G72-008', 'Python syntax error in --test file for check-g72', 'error', 'Python test file failed ast.parse verification.'),
    'REJECT_LEAN_COMPILE': ('PG-LEAN-014', 'Lean --trust=0 compiler rejection', 'error', 'Lean 4 compiler (--trust=0 -DwarningAsError=true) rejected the module.'),
    'REJECT_LEANCHECKER_REPLAY': ('PG-LEAN-015', 'leanchecker kernel replay rejection', 'error', 'Independent Lean C++ leanchecker .olean kernel replay rejected the module.'),
    'REJECT_TRIVIAL_CLOSED_DECIDE': ('PG-LEAN-016', 'Closed ground assertion via decide/rfl', 'warning', 'Theorem proves a closed ground statement solely via decide/rfl/trivial without quantified scope.'),
    'REJECT_TRIVIAL_DEF_UNFOLD': ('PG-LEAN-017', 'Trivial local definition unfold wrapper', 'warning', 'Theorem merely unfolds a local definition and closes without substantive proof reasoning.'),
    'REJECT_TRIVIAL_TAUTOLOGY': ('PG-LEAN-018', 'Trivial True or hypothesis-echo tautology', 'warning', 'Theorem concludes literal True or immediately echoes an existing hypothesis.'),
    'REJECT_VACUOUS_SUBSTANCE_SUITE': ('PG-LEAN-016', 'Vacuous or low-substance theorem suite', 'error', 'Lean module falls below minimum substantive theorem ratio threshold.'),
    'REJECT_AST_VENDI_LOW_QVS2': ('PG-AST-015', 'AST operator pool qVS_2 diversity below floor', 'error', 'Candidate Python operator portfolio failed envelope-pruned IDF-WL Quality-Weighted Vendi qVS_2 threshold.'),
    'REJECT_AST_VENDI_DYADIC_CLONE': ('PG-AST-016', 'AST operator pool dyadic structural clone', 'error', 'Candidate Python operator portfolio contains near-identical or antipodal structural AST clone (|cos| >= 0.90).'),
    'REJECT_AST_VENDI_UNSAFE_MEMBER': ('PG-AST-017', 'AST operator pool unsafe member', 'error', 'Candidate Python operator portfolio contains an operator rejected by CloakFEM AST v3.1.'),
    'REJECT_CLOAK_RECURSION_AMPLIFICATION': ('PG-AST-018', 'CloakFEM direct or mutual recursion amplification', 'error', 'Function call graph contains a direct or mutual recursion cycle without verified termination bound.'),
    'REJECT_CLOAK_COMBINATORIAL_EXPLOSION': ('PG-AST-019', 'CloakFEM itertools combinatorial explosion', 'error', 'Combinatorial iterator product/permutations/combinations/repeat trip count exceeds safety envelope.'),
    'REJECT_AST_VENDI_LOW_GAP_SCORE': ('PG-AST-020', 'AST operator pool GapScore below floor', 'error', 'Candidate Python operator portfolio failed Demand x Defensibility GapScore diversity threshold.'),
    'LETHAL_TRIFECTA_EXFIL': ('PG-TRAJ-001', 'Lethal Trifecta unendorsed secret exfiltration', 'error', 'External sink invoked while secrecy taint is non-empty and integrity is untrusted without valid human declassification endorsement.'),
    'BIBA_CONFUSED_DEPUTY_MUTATION': ('PG-TRAJ-002', 'Biba confused-deputy high-integrity mutation', 'error', 'High-integrity system/CI/IAM/payment mutation attempted below USER_EXPLICIT integrity without verified human endorsement.'),
    'MACAROON_CAPABILITY_VIOLATION': ('PG-TRAJ-003', 'Macaroon HMAC capability or caveat violation', 'error', 'Trajectory step violated active Macaroon contextual caveats, attempted scope rollback/escalation, or carried a tampered HMAC-SHA256 chain.'),
    'MID_TRAJECTORY_SCHEMA_RUGPULL': ('PG-TRAJ-004', 'Mid-trajectory MCP tool schema rug-pull', 'error', 'Tool schema/prompt RFC 8785 JCS SHA-256 mutated mid-trajectory without an explicit TRUSTED_SYSTEM epoch bump.'),
    'KNAPSACK_HORIZON_BUDGET_EXCEEDED': ('PG-TRAJ-005', 'Multi-dimensional trajectory horizon budget exceeded', 'error', 'Cumulative multi-step trajectory cost exceeded configured risk_score, external_bytes, or tool_calls horizon budget.'),
    'REJECT_PG34_INVALID_CACHE_KEY': ('PG-PG34-001', 'PG-34 CI v2 invalid or poisoned .olean cache key', 'error', 'Certified .olean SHA-256 cache key is missing mandatory binary/manifest digests or injects linker/compiler environment variables.'),
    'REJECT_PG34_STALE_OLEAN_INVOCATION': ('PG-PG34-002', 'PG-34 CI v2 stale .olean or unsafe Lean invocation', 'error', 'Lean/Lake/env invocation risks loading stale .olean artifacts on dirty upstream or smuggles --trust / -D skip-kernel flags.'),
    'REJECT_PG34_IMPORT_CYCLE_OR_DIGEST': ('PG-PG34-003', 'PG-34 CI v2 import cycle or .olean digest mismatch', 'error', 'Module import graph contains a cycle or candidate module failed import-closed source/.olean SHA-256 cache invariant.'),
    'REJECT_PG34_STATEMENT_PIN_DRIFT': ('PG-PG34-004', 'PG-34 CI v2 theorem statement pin drift or vacuous pin', 'error', 'Pinned theorem specification is empty, malformed, missing, or drifted from its pinned Lean proposition.'),
    'REJECT_PG34_CLAIM_MAP_TAMPER': ('PG-PG34-005', 'PG-34 CI v2 Claim-Map path or SHA-256 tamper', 'error', 'Claim-Map entry contains path traversal, duplicate canonical path, non-int size_bytes, or SHA-256/size mismatch.'),
    'REJECT_PG34_OLEAN_COMPILE_OR_REPLAY': ('PG-PG34-006', 'PG-34 CI v2 Lean --trust=0 StatementPin or leanchecker failure', 'error', 'Live Lean --trust=0 -DwarningAsError=true StatementPin compilation, #print axioms audit, or C++ leanchecker replay failed.'),
    'REJECT_PG34_TOCTOU_OLEAN_MUTATION': ('PG-PG34-007', 'PG-34 CI v2 pre/post-replay .olean SHA-256 TOCTOU mutation', 'error', 'Compiled .olean binary digest mutated between Lean --trust=0 compilation and C++ leanchecker kernel replay.'),
    'REJECT_PG34_LOW_PROOF_VENDI': ('PG-PG34-008', 'PG-34 CI v2 proof/operator portfolio qVS_2 or clone failure', 'error', 'Candidate proof/operator portfolio fell below quality-gated Vendi qVS_2 floor or contained a structural WL-AST clone.'),
    'REJECT_PG34_GATE_FLOOR': ('PG-PG34-009', 'PG-34 CI v2 6-ring supermodular gate floor rejection', 'error', '6-ring pure-AST supermodular certification score fell below mandatory 5600 bps acceptance floor.'),
    'REJECT_PG34_CI_V2_SELFTEST': ('PG-PG34-010', 'PG-34 CI v2 deterministic self-test failure', 'error', 'Built-in PG-34 CI v2 28-case matrix, Vendi/VAS_2 audit, or live .olean replay self-test failed.'),
    'REJECT_V210_OMNIGATE_SFDR': ('PG-SFDR-001', 'Omni-Gate v2.1.0 sFDR / Bose-Bartroff certification failure', 'error', 'Multi-pipeline sFDR allocation or Bose-Bartroff certified e-value gate failed threshold.'),
    'REJECT_SIGNATURE_MISSING': ('PG-SIGN-001', 'Missing Ed25519 receipt signature', 'error', 'A signed kernel receipt was required, but signature_b64 is missing or empty.'),
    'REJECT_SIGNATURE_MALFORMED': ('PG-SIGN-002', 'Malformed or malleable Ed25519 signature', 'error', 'Receipt signature_b64 failed canonical Base64, 64-byte length, or RFC 8032 scalar S < L checks.'),
    'REJECT_SIGNATURE_INVALID': ('PG-SIGN-003', 'Ed25519 receipt signature verification failed', 'error', 'Ed25519 signature over the domain-separated canonical JSON receipt did not verify against the public key.'),
    'REJECT_PUBKEY_INVALID': ('PG-SIGN-004', 'Invalid or non-Ed25519 public key', 'error', 'Supplied public key is missing, unreadable, not a single PEM PUBLIC KEY block, or not an Ed25519 SPKI key.'),
    'REJECT_OPENSSL_UNAVAILABLE': ('PG-SIGN-005', 'OpenSSL Ed25519 backend unavailable', 'error', 'OpenSSL 3.x binary was not found, timed out, or resolved to an unsupported LibreSSL build.'),
    'REJECT_RECEIPT_MALFORMED': ('PG-RCPT-001', 'Malformed or non-canonical kernel receipt JSON', 'error', 'Kernel receipt is missing, unreadable, non-UTF-8, has a BOM, duplicate keys, or NaN/Infinity values.'),
    'REJECT_RECEIPT_UNBOUND': ('PG-RCPT-002', 'Receipt-to-file SHA-256 or size binding mismatch', 'error', 'Target file is a symlink/non-regular file or its SHA-256/byte size does not match the kernel receipt.'),
    'REJECT_RECEIPT_KERNEL_FAILED': ('PG-RCPT-003', 'Kernel receipt indicates failed or timed-out run', 'error', 'Kernel receipt verdict is not passing, timed_out is not strict False, or exit status is not strict int 0.'),
    'REJECT_KERNEL_INVALID_ARGS': ('PG-KERN-001', 'Invalid check-kernel jobs or timeout argument', 'error', 'check-kernel --jobs or --timeout failed strict positive integer validation (fail-closed).'),
    'PRECHECK_NO_COUNTEREXAMPLE': ('PG-PRE-000', 'Pre-proof check found no counterexample', 'note', 'Bounded pre-proof computational scan found no counterexample on the declared domain; this is not a formal QED proof.'),
    'PRECHECK_COUNTEREXAMPLE_FOUND': ('PG-PRE-001', 'Pre-proof check found concrete counterexample', 'error', 'Pre-proof computational check produced a concrete counterexample witness refuting the candidate claim before Lean proof generation.'),
    'PRECHECK_UNVERIFIABLE_LOCAL_DATA': ('PG-PRE-002', 'Pre-proof check unverifiable on local data snapshot', 'warning', 'Claim lies outside the verified local data snapshot or resource bound; advisory warning by default, error under --strict-unverifiable.'),
    'REJECT_TOTAL_TIMEOUT_EXCEEDED': ('PG-OLEAN-001', 'Strict .olean policy shared wall-clock budget exceeded', 'error', 'Multi-module check-olean-policy execution exceeded its shared monotonic total wall-clock timeout budget.'),
    'REJECT_INVALID_TIMEOUT_BUDGET': ('PG-OLEAN-002', 'Invalid check-olean-policy timeout budget', 'error', 'check-olean-policy --timeout-sec or --total-timeout-sec failed strict finite positive number validation.'),
    'REJECT_OLEAN_TARGET_OUTSIDE_ROOT': ('PG-OLEAN-003', 'Target .olean/.lean path is outside --root directory', 'error', 'Target path supplied to check-olean-policy is not located within the specified --root project directory.'),
}


def _sanitize_sarif_level(level: Any) -> str:
    """Enforce OASIS SARIF v2.1.0 Section 3.27.10 level enum fail-closed to 'error'."""
    if isinstance(level, str) and level in _VALID_SARIF_LEVELS:
        return level
    return "error"


def _safe_int(value: Any, default: int, *, minimum: int = 0) -> int:
    """Convert non-bool integer-like values fail-closed to bounded ints (PG-SARIF-D1)."""
    if isinstance(value, bool) or value is None:
        return default
    try:
        parsed = int(value)
    except (TypeError, ValueError):
        return default
    return max(minimum, parsed)


def normalize_sarif_artifact_uri(artifact_uri: str) -> str:
    """Canonicalize relative artifact URI blocking percent-encoded traversal, schemes, and drive letters (PG-SARIF-D1)."""
    s = str(artifact_uri)
    converged = False
    for _ in range(16):
        decoded = urllib.parse.unquote(s)
        if decoded == s:
            converged = True
            break
        s = decoded
    if not converged or "%" in s:
        return "_rejected_deep_encoding_"
    s = s.replace("\\", "/")
    s = "".join(
        ch for ch in s
        if ord(ch) >= 0x20
        and ord(ch) not in (36, 0x7F, 0x200B, 0x200C, 0x200D, 0x200E, 0x200F, 0xFEFF)
        and not (0x202A <= ord(ch) <= 0x202E)
        and not (0x2066 <= ord(ch) <= 0x2069)
    )
    s = s.split("#", 1)[0].split("?", 1)[0].strip()
    while True:
        prev = s
        if _URI_SCHEME_RE.match(s):
            s = _URI_SCHEME_RE.sub("", s)
        if _DANGEROUS_SCHEME_RE.match(s):
            s = _DANGEROUS_SCHEME_RE.sub("", s)
        if _WIN_DRIVE_RE.match(s):
            s = _WIN_DRIVE_RE.sub("", s)
        s = s.lstrip("/")
        if s == prev:
            break
    while s.startswith("./"):
        s = s[2:]
    parts: List[str] = []
    parent_escapes = 0
    for seg in s.split("/"):
        if seg == "" or seg == ".":
            continue
        if seg == "..":
            if parts:
                parts.pop()
            else:
                parent_escapes += 1
        else:
            parts.append(seg)
    if parent_escapes > 0:
        parts = ["_parent_"] * parent_escapes + parts
    return "/".join(parts) if parts else "unknown"


def _split_lines_lf_crlf(source: str) -> List[str]:
    """Split lines strictly on LF/CRLF/CR (never Unicode U+2028/U+0085) for span parity."""
    if not source:
        return []
    out: List[str] = []
    start = 0
    n = len(source)
    i = 0
    while i < n:
        if source[i] == "\n":
            out.append(source[start : i + 1])
            start = i + 1
            i += 1
        elif source[i] == "\r":
            if i + 1 < n and source[i + 1] == "\n":
                out.append(source[start : i + 2])
                start = i + 2
                i += 2
            else:
                out.append(source[start : i + 1])
                start = i + 1
                i += 1
        else:
            i += 1
    if start < n:
        out.append(source[start:])
    return out


def utf16_len(text: str) -> int:
    """Return length of text in UTF-16 code units (BMP = 1, SMP = 2)."""
    return len(text.encode("utf-16-le")) // 2


def utf16_offset_for_line_col(source: str, line_1based: int, col_1based_codepoint: int = 1) -> Tuple[int, int]:
    """Compute (char_utf16, line_col_utf16_1based) from 1-based line and 1-based codepoint column."""
    if not source:
        return 0, max(1, col_1based_codepoint)
    lines = _split_lines_lf_crlf(source)
    target_line = max(1, min(line_1based, len(lines)))
    prefix_utf16 = sum(utf16_len(ln) for ln in lines[: target_line - 1])
    line_str = lines[target_line - 1]
    col_idx = max(0, min(col_1based_codepoint - 1, len(line_str)))
    in_line_utf16 = utf16_len(line_str[:col_idx])
    return prefix_utf16 + in_line_utf16, in_line_utf16 + 1


def utf16_offset_from_utf8_col(source: str, line_1based: int, col_0based_utf8: int) -> Tuple[int, int]:
    """Convert Python ast (lineno, UTF-8 byte col_offset) to (char_utf16, start_column_utf16_1based)."""
    if not source:
        return 0, 1
    lines = _split_lines_lf_crlf(source)
    target_line = max(1, min(line_1based, len(lines)))
    prefix_utf16 = sum(utf16_len(ln) for ln in lines[: target_line - 1])
    line_bytes = lines[target_line - 1].encode("utf-8")
    clamped = max(0, min(col_0based_utf8, len(line_bytes)))
    line_prefix_str = line_bytes[:clamped].decode("utf-8", errors="replace")
    in_line_utf16 = utf16_len(line_prefix_str)
    return prefix_utf16 + in_line_utf16, in_line_utf16 + 1


def span_to_utf16_region(source: str, start_idx: int, end_idx: int) -> Dict[str, int]:
    """Convert Python character slice [start_idx, end_idx) to SARIF line/col and UTF-16 offsets."""
    n = len(source)
    s = max(0, min(start_idx, n))
    e = max(s, min(end_idx, n))

    prefix = source[:s]
    start_line = prefix.count("\n") + 1
    last_nl = prefix.rfind("\n")
    start_line_prefix = prefix[last_nl + 1 :] if last_nl != -1 else prefix
    start_col_utf16 = utf16_len(start_line_prefix) + 1
    char_utf16 = utf16_len(prefix)

    end_prefix = source[:e]
    end_line = end_prefix.count("\n") + 1
    end_last_nl = end_prefix.rfind("\n")
    end_line_prefix = end_prefix[end_last_nl + 1 :] if end_last_nl != -1 else end_prefix
    end_col_utf16 = utf16_len(end_line_prefix) + 1
    char_length_utf16 = utf16_len(source[s:e])

    return {
        "startLine": start_line,
        "startColumn": start_col_utf16,
        "endLine": end_line,
        "endColumn": end_col_utf16,
        "charOffset": char_utf16,
        "charLength": char_length_utf16,
        "char_utf16": char_utf16,
        "char_length_utf16": char_length_utf16,
    }


def rule_id_for_violation(violation_code: str) -> str:
    if violation_code in _RULE_CATALOG:
        return _RULE_CATALOG[violation_code][0]
    upper = violation_code.upper()
    if "SETOPT" in upper or "GUILLEMET_OPTION" in upper or "OPTION_OVERRIDE" in upper or "META_OPTION" in upper:
        return "PG-LEAN-014"
    if "OCEMI_FS01" in upper:
        return "PG-OCEMI-FS01"
    if "OCEMI_FS02" in upper:
        return "PG-OCEMI-FS02"
    if "OCEMI_FS03" in upper:
        return "PG-OCEMI-FS03"
    if "OCEMI_FS04" in upper:
        return "PG-OCEMI-FS04"
    if "REPOR" in upper:
        return "PG-REPOR-999"
    if "PG34" in upper:
        return "PG-PG34-999"
    if "TRAJ" in upper or "TRIFECTA" in upper or "MACAROON" in upper or "BIBA" in upper or "RUGPULL" in upper:
        return "PG-TRAJ-999"
    if "SFDR" in upper:
        return "PG-SFDR-999"
    if "G88" in upper:
        return "PG-G88-999"
    if "G78" in upper:
        return "PG-G78-999"
    if "G72" in upper:
        return "PG-G72-999"
    if "AST" in violation_code or "CLOAK" in violation_code:
        return "PG-AST-999"
    if "THEOREM" in violation_code or "DIFF" in violation_code:
        return "PG-DIFF-999"
    if "SLSA" in violation_code:
        return "PG-SLSA-999"
    if "EVAL" in violation_code or "CUSUM" in violation_code or "WILSON" in violation_code:
        return "PG-EVAL-999"
    if "CACHE" in violation_code or "QUOTA" in violation_code or "PROOF_CIRCULARITY" in violation_code or "DISTINCT_PROOFS" in violation_code:
        return "PG-PDIST-999"
    return "PG-LEAN-999"

def pg33_fingerprint_for_finding(finding: SarifFinding) -> Dict[str, Any]:
    """Compute PG-33 cross-version normalized diagnostic record and proofgate/pg33/v1 fingerprint."""
    norm_uri = normalize_sarif_artifact_uri(finding.artifact_uri)
    return pg33_normalize_diagnostic(
        raw_msg=finding.message,
        file_path=norm_uri,
        decl_name=finding.decl_name,
        lean_version=finding.lean_version,
        error_name=finding.error_name,
        rule_id=finding.rule_id,
    )


def filter_sarif_lake_wrappers(findings: Sequence[SarifFinding]) -> List[SarifFinding]:
    """Filter pure info-level Lake exit wrapper findings while preserving all real/kernel-critical findings."""
    diags = [pg33_fingerprint_for_finding(f) for f in findings]
    kept_diags = pg33_filter_batch(diags)
    if len(kept_diags) == len(diags):
        return list(findings)
    out: List[SarifFinding] = []
    for f, d in zip(findings, diags):
        if not (
            d.get("is_wrapper") is True
            and d.get("fault") == "LAKE_EXIT_WRAPPER"
            and d.get("severity_rank", 2) == 0
        ):
            out.append(f)
    return out if out else list(findings)


def compute_partial_fingerprints(
    rule_id: str,
    artifact_uri: str,
    start_line: int,
    start_col_utf16: int,
    snippet: str = "",
    *,
    raw_message: str = "",
    decl_name: str = "",
    lean_version: str = "",
    error_name: str = "",
) -> Dict[str, str]:
    """Deterministic SHA-256 + PG-33 cross-version partialFingerprints for GitHub Code Scanning / VS Code."""
    norm_uri = normalize_sarif_artifact_uri(artifact_uri)
    safe_ln = _safe_int(start_line, 1, minimum=1)
    safe_col = _safe_int(start_col_utf16, 1, minimum=1)
    snip_s = str(snippet).rstrip("\r\n")
    line_fields = (str(rule_id), norm_uri, str(safe_ln), snip_s)
    exact_fields = (str(rule_id), norm_uri, str(safe_ln), str(safe_col), snip_s)
    line_key = "".join(f"{len(f.encode('utf-8'))}:{f}|" for f in line_fields)
    exact_key = "".join(f"{len(f.encode('utf-8'))}:{f}|" for f in exact_fields)
    pg33_diag = pg33_normalize_diagnostic(
        raw_msg=raw_message,
        file_path=norm_uri,
        decl_name=decl_name,
        lean_version=lean_version,
        error_name=error_name,
        rule_id=rule_id,
    )
    return {
        "primaryLocationLineHash": hashlib.sha256(line_key.encode("utf-8")).hexdigest()[:32] + ":1",
        "proofgateSha256": hashlib.sha256(exact_key.encode("utf-8")).hexdigest(),
        "proofgate/pg33/v1": pg33_diag["fingerprint"],
    }


def findings_from_gate_result(
    gate_result: Any,
    *,
    artifact_uri: str = "unknown",
    source: str = "",
    source_map: Optional[Mapping[str, str]] = None,
    source_by_uri: Optional[Mapping[str, str]] = None,
) -> List[SarifFinding]:
    """Convert any ProofGate result object or dict into structured SarifFinding items."""
    if source_map is None and source_by_uri is not None:
        source_map = source_by_uri
    if isinstance(gate_result, Mapping):
        raw_findings = gate_result.get("findings") or []
        violations = gate_result.get("violations") or []
    else:
        raw_findings = getattr(gate_result, "findings", None) or []
        violations = getattr(gate_result, "violations", None) or []

    out: List[SarifFinding] = []
    if raw_findings:
        for raw_item in raw_findings:
            if isinstance(raw_item, Mapping):
                item: Mapping[str, Any] = raw_item
            elif hasattr(raw_item, "to_dict") and callable(raw_item.to_dict):
                item = raw_item.to_dict()
            else:
                out.append(
                    SarifFinding(
                        rule_id="PG-LEAN-999",
                        violation_code="REJECT_MALFORMED_FINDING",
                        message=f"Malformed finding entry: {type(raw_item).__name__}",
                        artifact_uri=artifact_uri,
                        start_line=1,
                        start_column=1,
                        end_line=1,
                        end_column=1,
                        char_utf16=0,
                        char_length_utf16=0,
                        level="error",
                    )
                )
                continue
            code = str(item.get("code") or item.get("rule_id") or "REJECT_UNKNOWN")
            rid = rule_id_for_violation(code)
            msg = str(item.get("message") or item.get("detail") or _RULE_CATALOG.get(code, (rid, code, "error", code))[3])
            item_uri = str(
                item.get("artifact_uri")
                or item.get("source_file")
                or item.get("file")
                or item.get("path")
                or artifact_uri
            )
            item_source = source_map.get(item_uri, source) if (source_map and item_uri in source_map) else source
            line = _safe_int(item.get("line") if item.get("line") is not None else item.get("lineno", 1), 1, minimum=1)
            raw_end_line = item.get("end_line") if item.get("end_line") is not None else item.get("end_lineno")
            if "start_offset" in item and item_source:
                s_off = _safe_int(item.get("start_offset"), 0, minimum=0)
                e_off = _safe_int(item.get("end_offset", s_off), s_off, minimum=s_off)
                reg = span_to_utf16_region(item_source, s_off, e_off)
                sline = reg["startLine"]
                scol = reg["startColumn"]
                eline = reg["endLine"]
                ecol = reg["endColumn"]
                c_off = reg["char_utf16"]
                c_len = reg["char_length_utf16"]
            elif "col_offset_utf8" in item and item_source:
                c_off, scol = utf16_offset_from_utf8_col(item_source, line, _safe_int(item.get("col_offset_utf8"), 0, minimum=0))
                sline = line
                eline = _safe_int(raw_end_line, line, minimum=line)
                if "end_col_offset_utf8" in item:
                    end_c_off, ecol = utf16_offset_from_utf8_col(item_source, eline, _safe_int(item.get("end_col_offset_utf8"), 0, minimum=0))
                    c_len = max(0, end_c_off - c_off)
                else:
                    src_lines = item_source.splitlines(keepends=True)
                    if 1 <= eline <= len(src_lines):
                        end_u8 = len(src_lines[eline - 1].rstrip("\r\n").encode("utf-8"))
                        end_c_off, ecol = utf16_offset_from_utf8_col(item_source, eline, end_u8)
                        c_len = max(0, end_c_off - c_off)
                    else:
                        ecol = scol
                        c_len = 0
            else:
                col_cp = _safe_int(item.get("column", 1), 1, minimum=1)
                c_off, scol = utf16_offset_for_line_col(item_source, line, col_cp)
                sline = line
                eline = _safe_int(raw_end_line, line, minimum=line)
                end_col_cp = _safe_int(item.get("end_column"), col_cp, minimum=1)
                end_off, ecol = utf16_offset_for_line_col(item_source, eline, end_col_cp)
                c_len = max(0, end_off - c_off)
            snippet = str(item.get("snippet", ""))
            if not snippet and item_source:
                lines = _split_lines_lf_crlf(item_source)
                if 1 <= sline <= len(lines):
                    snippet = lines[sline - 1].strip()
            out.append(
                SarifFinding(
                    rule_id=rid,
                    violation_code=code,
                    message=msg,
                    artifact_uri=item_uri,
                    start_line=sline,
                    start_column=scol,
                    end_line=eline,
                    end_column=ecol,
                    char_utf16=c_off,
                    char_length_utf16=c_len,
                    level=_sanitize_sarif_level(item.get("level", _RULE_CATALOG.get(code, (rid, code, "error", code))[2])),
                    snippet=snippet,
                    decl_name=str(item.get("decl_name", "") or ""),
                    lean_version=str(item.get("lean_version", "") or ""),
                    error_name=str(item.get("error_name", "") or ""),
                )
            )
        return out

    for code in violations:
        code_s = str(code)
        rid = rule_id_for_violation(code_s)
        meta = _RULE_CATALOG.get(code_s, (rid, code_s, "error", f"ProofGate rule violation: {code_s}"))
        out.append(
            SarifFinding(
                rule_id=rid,
                violation_code=code_s,
                message=meta[3],
                artifact_uri=artifact_uri,
                start_line=1,
                start_column=1,
                end_line=1,
                end_column=1,
                char_utf16=0,
                char_length_utf16=0,
                level=_sanitize_sarif_level(meta[2]),
            )
        )
    return out

def findings_from_g78_report(
    g78_report: Any,
    *,
    artifact_uri: str,
    source: str = "",
) -> List[SarifFinding]:
    """Convert a ProofGate G78 GateReport (Lean rounding contract or Vendi VS_2 audit) into SarifFinding items."""
    raw_findings = (
        g78_report.get("findings") or []
        if isinstance(g78_report, Mapping)
        else getattr(g78_report, "findings", None) or []
    )
    out: List[SarifFinding] = []
    lines = _split_lines_lf_crlf(source) if source else []
    for item in raw_findings:
        if isinstance(item, Mapping):
            raw_rid = str(item.get("rule_id") or item.get("code") or "G78-UNKNOWN")
            raw_sev = str(item.get("severity") or item.get("level") or "error").lower()
            line_no = _safe_int(item.get("line", 1), 1, minimum=1)
            detail = str(item.get("detail") or item.get("message") or raw_rid)
        else:
            raw_rid = str(getattr(item, "rule_id", None) or getattr(item, "code", None) or "G78-UNKNOWN")
            raw_sev = str(getattr(item, "severity", None) or getattr(item, "level", None) or "error").lower()
            line_no = _safe_int(getattr(item, "line", 1), 1, minimum=1)
            detail = str(getattr(item, "detail", None) or getattr(item, "message", None) or raw_rid)
        norm = raw_rid.strip().upper().replace("-", "_")
        vcode = norm if norm.startswith("REJECT_") else f"REJECT_{norm}"
        rid = rule_id_for_violation(vcode)
        c_off, scol = utf16_offset_for_line_col(source, line_no, 1)
        snippet = lines[line_no - 1].strip() if (lines and 1 <= line_no <= len(lines)) else ""
        out.append(
            SarifFinding(
                rule_id=rid,
                violation_code=vcode,
                message=f"[{raw_rid}] {detail}",
                artifact_uri=artifact_uri,
                start_line=line_no,
                start_column=scol,
                end_line=line_no,
                end_column=scol,
                char_utf16=c_off,
                char_length_utf16=0,
                level=_sanitize_sarif_level(raw_sev),
                snippet=snippet,
            )
        )
    return out


def export_sarif(
    findings: Sequence[SarifFinding],
    *,
    tool_version: Optional[str] = None,
    kural3_zero_chr36: bool = False,
    elide_lake_wrappers: bool = False,
) -> Dict[str, Any]:
    """Export findings as a GitHub Code Scanning / VS Code compliant SARIF v2.1.0 dictionary."""
    if tool_version is None:
        from . import __version__ as _pg_ver
        tool_version = _pg_ver
    active_findings = filter_sarif_lake_wrappers(findings) if elide_lake_wrappers else list(findings)
    rules_by_id: Dict[str, Dict[str, Any]] = {}
    for code, (rid, short_desc, default_lvl, full_desc) in _RULE_CATALOG.items():
        if rid not in rules_by_id:
            rules_by_id[rid] = {
                "id": rid,
                "name": code,
                "shortDescription": {"text": short_desc},
                "fullDescription": {"text": full_desc},
                "defaultConfiguration": {"level": _sanitize_sarif_level(default_lvl)},
                "properties": {"tags": ["security", "formal-verification", "proofgate"]},
            }

    results: List[Dict[str, Any]] = []
    for f in active_findings:
        safe_level = _sanitize_sarif_level(f.level)
        if f.rule_id not in rules_by_id:
            rules_by_id[f.rule_id] = {
                "id": f.rule_id,
                "name": f.violation_code,
                "shortDescription": {"text": f.violation_code},
                "fullDescription": {"text": f.message},
                "defaultConfiguration": {"level": safe_level},
            }
        norm_uri = f.artifact_uri.replace("\\", "/")
        start_line = _safe_int(f.start_line, 1, minimum=1)
        start_col = _safe_int(f.start_column, 1, minimum=1)
        c_off = _safe_int(f.char_utf16, 0, minimum=0)
        c_len = _safe_int(f.char_length_utf16, 0, minimum=0)
        region: Dict[str, Any] = {
            "startLine": start_line,
            "startColumn": start_col,
            "charOffset": c_off,
            "charLength": c_len,
            "properties": {
                "char_utf16": c_off,
                "char_length_utf16": c_len,
            },
        }
        eff_end_line = start_line
        if f.end_line is not None:
            eff_end_line = max(start_line, _safe_int(f.end_line, start_line, minimum=1))
            region["endLine"] = eff_end_line
        if f.end_column is not None:
            raw_ec = _safe_int(f.end_column, start_col, minimum=1)
            if eff_end_line == start_line:
                region["endColumn"] = max(start_col, raw_ec)
            else:
                region["endColumn"] = max(1, raw_ec)
        if f.snippet:
            region["snippet"] = {"text": f.snippet}

        results.append(
            {
                "ruleId": f.rule_id,
                "level": safe_level,
                "message": {"text": f"{f.violation_code}: {f.message}"},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {
                                "uri": norm_uri,
                                "uriBaseId": "%SRCROOT%",
                            },
                            "region": region,
                        }
                    }
                ],
                "partialFingerprints": compute_partial_fingerprints(
                    f.rule_id,
                    norm_uri,
                    region["startLine"],
                    region["startColumn"],
                    f.snippet,
                    raw_message=f.message,
                    decl_name=f.decl_name,
                    lean_version=f.lean_version,
                    error_name=f.error_name,
                ),
            }
        )

    ordered_rules = [rules_by_id[k] for k in sorted(rules_by_id)]
    return {
        ("sarif_schema_uri" if kural3_zero_chr36 else (chr(36) + "schema")): SARIF_SCHEMA_URI,
        "version": SARIF_VERSION,
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate",
                        "semanticVersion": tool_version,
                        "informationUri": TOOL_URI,
                        "rules": ordered_rules,
                    }
                },
                "columnKind": "utf16CodeUnits",
                "results": results,
            }
        ],
    }
_PRECHECK_STATUS_TO_CODE: Dict[str, str] = {
    "NO_COUNTEREXAMPLE": "PRECHECK_NO_COUNTEREXAMPLE",
    "COUNTEREXAMPLE_FOUND": "PRECHECK_COUNTEREXAMPLE_FOUND",
    "UNVERIFIABLE_LOCAL_DATA": "PRECHECK_UNVERIFIABLE_LOCAL_DATA",
}


def findings_from_precheck_receipts(
    receipts: Sequence[Any],
    artifact_uri: str = "precheck_receipt.json",
    *,
    strict_unverifiable: bool = False,
) -> List[SarifFinding]:
    """Convert ProofGate Pre-Proof 3-state receipts into GitHub-compliant SarifFinding items."""
    out: List[SarifFinding] = []
    for idx, item in enumerate(receipts, start=1):
        rec = item.to_dict() if hasattr(item, "to_dict") else dict(item)
        if rec.get("qed_accept_allowed") is not False:
            raise ValueError(
                f"Precheck receipt #{idx} violates epistemic invariant: qed_accept_allowed must be False"
            )
        status = str(rec.get("status") or "").strip()
        if status not in _PRECHECK_STATUS_TO_CODE:
            raise ValueError(f"Unsupported precheck status: {status!r}")
        code = _PRECHECK_STATUS_TO_CODE[status]
        rule_id = rule_id_for_violation(code)
        default_level = _RULE_CATALOG[code][2]
        level = "error" if (status == "UNVERIFIABLE_LOCAL_DATA" and strict_unverifiable) else default_level
        claim_id = str(rec.get("claim_id") or f"precheck_claim_{idx}")
        runner = str(rec.get("runner") or "precheck")
        summary = str(rec.get("summary") or _RULE_CATALOG[code][3])
        digest = str(rec.get("receipt_sha256") or "")[:16]
        msg = f"[{claim_id} | {runner} | sha256:{digest}] {summary}"
        out.append(
            SarifFinding(
                rule_id=rule_id,
                violation_code=code,
                message=msg,
                artifact_uri=str(rec.get("artifact_uri") or artifact_uri),
                start_line=1,
                start_column=1,
                level=_sanitize_sarif_level(level),
                decl_name=claim_id,
                error_name=status,
            )
        )
    return out
