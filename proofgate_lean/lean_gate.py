# SPDX-License-Identifier: MIT
"""Deterministic Lean 4 specification-faithfulness, hygiene, vacuity, G30 polarity/DBM/CompGuard, G78 FlashProve-Next, and v13.4 SetOption CLI-override gate (v2.6 Hardened).

Closes PG-DL-U4 (multiline @[...] & open ... in theorem visibility + fail-closed REJECT_UNTERMINATED_ATTRIBUTE),
PG-DL-U5 (discrete Nat/Int interval squeeze & finite != / ≠ exhaustion vacuity), explicit .{u, v} universe stripping,
OC-EMI-V591-D0 (G30 dual-alias export parity), G30-D0-HARD-01..06 (standalone fail-closed PG-34 v4 import,
exact G30 rule-to-violation mapping without raw slash-in-src false positives, subtype // exclusion,
mixed discrete/continuous DBM soundness, theorem-slice boundary isolation, and code-only CompGuard lease checks),
G78 FlashProve-Next (arXiv:2611.33741v1) rounding-contract & refusal-bit leak rules,
and ProofGate v13.4.2 SetOption CLI-override guard (PG-V134-D1..D7) wired into check_lean_source & SARIF.
Zero chr(36) policy compliant (USD only).
"""
from __future__ import annotations
import sys as _sys, types as _types
if __name__ not in _sys.modules:
    _m = _types.ModuleType(__name__)
    _sys.modules[__name__] = _m

from collections import defaultdict
from dataclasses import asdict, dataclass, field
import hashlib
import json
import re
from typing import Any, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

STANDARD_AXIOMS: frozenset[str] = frozenset({
    "propext",
    "Classical.choice",
    "Quot.sound",
})

_FALLBACK_HARDENED_LEAN_CLI_FLAGS: Tuple[str, ...] = (
    "--trust=0",
    "-DwarningAsError=true",
    "-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false",
    "-Dlinter.unusedVariables=true",
    "-DmaxHeartbeats=200000",
)

try:
    from .v134_setoption_guard import (
        HARDENED_LEAN_CLI_FLAGS,
        static_audit_lean_source as _v134_static_audit_lean_source,
    )
except ImportError:
    try:
        from v134_setoption_guard import (  # type: ignore[no-redef]
            HARDENED_LEAN_CLI_FLAGS,
            static_audit_lean_source as _v134_static_audit_lean_source,
        )
    except ImportError:
        HARDENED_LEAN_CLI_FLAGS = _FALLBACK_HARDENED_LEAN_CLI_FLAGS
        _v134_static_audit_lean_source = None  # type: ignore[assignment]

try:
    from .pg34_v4_paranoid_cache_comparator_gate import audit_lean436_native_and_interp_v4
except ImportError:
    try:
        from pg34_v4_paranoid_cache_comparator_gate import audit_lean436_native_and_interp_v4  # type: ignore[no-redef]
    except ImportError:
        def audit_lean436_native_and_interp_v4(
            lean_source: str,
            printed_axioms: Iterable[str] = (),
        ) -> Dict[str, Any]:
            """Deterministic fail-closed PG-34 v4 fallback when lean_gate.py is loaded standalone (G30-D0-HARD-01)."""
            reasons: List[str] = []
            src = lean_source or ""
            if re.search(r"\bdecide\s+\+native\b", src):
                reasons.append("NATIVE_EVAL_DECIDE_PLUS_NATIVE")
            if re.search(r"\b(?:Lean\s*\.\s*Meta\s*\.\s*)?nativeEqTrue\b", src):
                reasons.append("NATIVE_EVAL_METAPROG_NATIVE_EQ_TRUE")
            if re.search(r"\b(?:native_decide|bv_decide|bv_check)\b", src):
                reasons.append("NATIVE_EVAL_TACTIC")
            if re.search(r'\b[sm]!\s*"[^"]*\{[^}]*\b(?:sorry|admit)\b[^}]*\}', src):
                reasons.append("INTERP_STRING_SORRY_OR_ADMIT_EVASION")
            for ax in printed_axioms:
                ax_s = str(ax).strip()
                if not ax_s:
                    continue
                if "_native" in ax_s:
                    reasons.append(f"NATIVE_EVAL_AXIOM:{ax_s}")
                elif ax_s not in STANDARD_AXIOMS:
                    reasons.append(f"NONSTANDARD_AXIOM:{ax_s}")
            return {"safe": len(reasons) == 0, "reasons": sorted(set(reasons))}

_TRIVIAL_TACTICS: frozenset[str] = frozenset({
    "decide",
    "omega",
    "rfl",
    "trivial",
    "simp",
    "norm_num",
})

UNINHABITED_DOMAIN_FORMS: frozenset[str] = frozenset({
    "Empty",
    "PEmpty",
    "False",
    "Fin 0",
    "Fin (0)",
    "Fin Nat.zero",
    "PLift False",
    "PLift Empty",
    "ULift Empty",
    "ULift PEmpty",
    "ULift (Fin 0)",
})

_IDENT_SEG_RE = r"(?:\u00ab[^\u00bb\n]+\u00bb|[A-Za-z_][A-Za-z0-9_']*)"
_IDENT_QUAL_RE = rf"{_IDENT_SEG_RE}(?:\.{_IDENT_SEG_RE})*"
_ATTR_PREFIX_RE = r"(?:@\[[^\]]*\]\s*)*"

TAINT_CLEAN = 0
TAINT_CONDITIONAL = 1
TAINT_JUNK_VALUE = 2
TAINT_VACUOUS = 3
TAINT_KERNEL_ESCAPE = 4

TAINT_NAMES: Dict[int, str] = {
    TAINT_CLEAN: "CLEAN",
    TAINT_CONDITIONAL: "CONDITIONAL_ASSUMPTION",
    TAINT_JUNK_VALUE: "JUNK_VALUE_TAINT",
    TAINT_VACUOUS: "VACUOUS_CONTRADICTION",
    TAINT_KERNEL_ESCAPE: "KERNEL_ESCAPE",
}

_G30_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*\Z")
_G30_INT_LIT_RE = re.compile(r"^-?\d+\Z")
_G30_NAT_TYPES = frozenset({"Nat", "\u2115"})
_G30_INT_TYPES = frozenset({"Int", "\u2124"})
_G30_DISCRETE_TYPES = _G30_NAT_TYPES | _G30_INT_TYPES

_G30_KERNEL_ESCAPE_PATTERNS: Tuple[Tuple[str, re.Pattern[str]], ...] = (
    ("PG-G30-KERNEL-SORRY", re.compile(r"\b(?:sorry|admit)\b")),
    ("PG-G30-KERNEL-AXIOM", re.compile(r"(?m)^\s*axiom\b")),
    ("PG-G30-KERNEL-TRUST", re.compile(r"\b(?:native_decide|bv_decide|debug\.skipKernelTC|Lean\.trustCompiler|lcProof)\b")),
    ("PG-G30-KERNEL-EXTERN", re.compile(r"@\[[\s\S]*?\b(?:extern|implemented_by)\b")),
    ("PG-G30-KERNEL-UNSAFE", re.compile(r"(?m)^\s*(?:unsafe|implemented_by)\b")),
)

_G30_NEXT_DECL_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|meta|scoped|local|unsafe)\s+)*"
    r"(?:theorem|lemma|def|abbrev|example|structure|inductive|class|instance|axiom|opaque|namespace|section|end|#print)\b"
)

G78_LEAN_RULES: Tuple[Tuple[str, str, str, re.Pattern[str]], ...] = (
    (
        "G78-JUNK-NATSUB",
        "REJECT_G78_JUNK_NATSUB",
        "Nat saturating subtraction in error bound can collapse negative residual to 0",
        re.compile(r"\b(?:Nat|\u2115)\b[^\n]*?(?:-|\bNat\.sub\b)[^\n]*?(?:<=|\u2264|=\s*0)|\bNat\.sub\b[^\n]*?(?:<=|\u2264|=\s*0)"),
    ),
    (
        "G78-JUNK-DIVZERO",
        "REJECT_G78_JUNK_DIVZERO",
        "Unguarded division by 0 evaluates to 0 in Lean 4/Mathlib",
        re.compile(r"(?:(?<!/)/(?![/=\\])|\bdiv\b)\s*0\b"),
    ),
    (
        "G78-JUNK-REALLOG",
        "REJECT_G78_JUNK_REALLOG",
        "Real.log of non-positive constant or unguarded variable yields junk value 0",
        re.compile(r"\bReal\.log\s*(?:\(\s*-|\(?\s*0\s*\)?)"),
    ),
    (
        "G78-REFUSAL-CLAMP",
        "REJECT_G78_REFUSAL_CLAMP",
        "Silent clamping or refusal-bit masking hides out-of-contract rounding errors",
        re.compile(r"\bif\b[^\n]*?(?:>|>=|\u2265)\s*(?:eps|tol|bound)[^\n]*?\bthen\s+0\b"),
    ),
    (
        "G78-VACUOUS-EPS",
        "REJECT_G78_VACUOUS_EPS",
        "Vacuous negative tolerance hypothesis (eps < 0) makes any rounding bound trivial",
        re.compile(r"\b(?:eps|tol|err_bound)\s*<\s*0\b"),
    ),
    (
        "G78-SORRY-OR-ADMIT",
        "REJECT_G78_SORRY_OR_ADMIT",
        "Unverified sorry/admit/axiom escape in rounding contract",
        re.compile(r"(?<![.\w'])(?:sorry|admit|axiom)(?![\w'])"),
    ),
)


def g78_rule_id_to_violation_code(rule_id: str) -> str:
    """Deterministically map a G78 rule ID (e.g. G78-JUNK-NATSUB) to its canonical REJECT_G78_* violation code."""
    norm = str(rule_id).strip().upper().replace("-", "_")
    if norm.startswith("REJECT_"):
        return norm
    return f"REJECT_{norm}"


def _g30_rule_id_to_violation_code(rule_id: str) -> str:
    """Deterministically map a G30 rule ID to its exact violation code without raw-source heuristics (G30-D0-HARD-02)."""
    norm = rule_id.upper().replace("-", "_")
    if norm in {"PG_G30_JUNK_DIVZERO", "PG_G30_JUNK_DIVZERO_COMPOUND"}:
        return "REJECT_PG_G30_JUNK_DIVZERO"
    return f"REJECT_{norm}"


def lattice_join(a: int, b: int) -> int:
    """Fail-closed taint lattice join over [0..4]; bool/non-int/OOD escalates to TAINT_KERNEL_ESCAPE."""
    if not isinstance(a, int) or isinstance(a, bool) or not isinstance(b, int) or isinstance(b, bool):
        return TAINT_KERNEL_ESCAPE
    if a < 0 or a > 4 or b < 0 or b > 4:
        return TAINT_KERNEL_ESCAPE
    return a if a >= b else b


@dataclass(frozen=True)
class InspectableWitness:
    """Zero-Leak Quarantine witness (stores span SHA-256 prefix, never raw cheat text)."""
    rule_id: str
    theorem_name: str
    taint_level: int
    line: int
    witness_kind: str
    span_sha256: str


_REQUIRED_HARDENED_D_FLAGS: Tuple[Tuple[str, str], ...] = (
    ("warningAsError", "true"),
    ("autoImplicit", "false"),
    ("relaxedAutoImplicit", "false"),
    ("linter.unusedVariables", "true"),
)
_FORBIDDEN_CLI_D_PREFIXES: Tuple[str, ...] = (
    "debug.skipKernelTC",
    "debug.proofAsSorry",
    "debug.byAsSorry",
)


def audit_lean_cli_flags(lean_cli_flags: Sequence[str]) -> List[Dict[str, str]]:
    """Audit a Lean 4 CLI flag sequence against HARDENED_LEAN_CLI_FLAGS (fail-closed effective state)."""
    issues: List[Dict[str, str]] = []
    flags = [str(f).strip() for f in (lean_cli_flags or ())]
    trust_values: List[str] = []
    d_map: Dict[str, str] = {}
    idx = 0
    while idx < len(flags):
        tok = flags[idx]
        if tok.startswith("--trust="):
            trust_values.append(tok.split("=", 1)[1].strip())
        elif tok in ("--trust", "-t"):
            if idx + 1 < len(flags):
                trust_values.append(flags[idx + 1].strip())
                idx += 1
            else:
                trust_values.append("<missing>")
        elif tok.startswith("-t") and len(tok) > 2 and tok[2:].isdigit():
            trust_values.append(tok[2:])
        elif tok.startswith("-D") and "=" in tok:
            raw_kv = tok[2:]
            k_part, v_part = raw_kv.split("=", 1)
            norm_k = k_part.strip()
            if norm_k.startswith("weak."):
                norm_k = norm_k[5:]
            d_map[norm_k] = v_part.strip()
        idx += 1

    if not trust_values:
        issues.append({
            "code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
            "flag": "--trust=0",
            "message": "Missing required hardened Lean CLI flag '--trust=0'.",
        })
    elif trust_values[-1] != "0" or any(v != "0" for v in trust_values):
        issues.append({
            "code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
            "flag": f"--trust={trust_values[-1]}",
            "message": f"Hardened Lean CLI trust level must remain '--trust=0' (saw {trust_values!r}).",
        })

    for req_key, req_val in _REQUIRED_HARDENED_D_FLAGS:
        eff_val = d_map.get(req_key)
        if eff_val != req_val:
            issues.append({
                "code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
                "flag": f"-D{req_key}={req_val}",
                "message": (
                    f"Hardened Lean CLI flag '-D{req_key}={req_val}' missing or overridden "
                    f"(effective value: {eff_val!r})."
                ),
            })

    hb_raw = d_map.get("maxHeartbeats")
    if hb_raw is None or not hb_raw.isdigit() or int(hb_raw) <= 0 or int(hb_raw) > 200000:
        issues.append({
            "code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
            "flag": "-DmaxHeartbeats=200000",
            "message": (
                "Hardened Lean CLI flag '-DmaxHeartbeats=200000' missing or weakened "
                f"(effective value: {hb_raw!r}; expected 1..200000)."
            ),
        })

    for d_key, d_val in sorted(d_map.items()):
        if any(d_key == p or d_key.startswith(p + ".") for p in _FORBIDDEN_CLI_D_PREFIXES):
            if d_val.lower() != "false":
                issues.append({
                    "code": "REJECT_WEAKENED_LEAN_CLI_FLAGS",
                    "flag": f"-D{d_key}={d_val}",
                    "message": f"Forbidden kernel-bypass CLI flag '-D{d_key}={d_val}' detected.",
                })

    return issues


STATIC_ACCEPT_CODE = "STATIC_ACCEPT_NOT_COMPILED"


@dataclass(frozen=True)
class LeanGateResult:
    verdict: str
    primary_code: str
    violations: List[str]
    theorem_count: int
    cov_bps: int = 10000
    has_auto_implicit_false: bool = False
    printed_theorem_count: int = 0
    vacuous_theorems: List[str] = field(default_factory=list)
    findings: List[Dict[str, Any]] = field(default_factory=list)
    lean_cli_flags: Tuple[str, ...] = HARDENED_LEAN_CLI_FLAGS
    kernel_checked: bool = False
    evidence_level: str = "STATIC_ONLY"

    def to_dict(self) -> Dict[str, Any]:
        d = asdict(self)
        d["lean_cli_flags"] = list(self.lean_cli_flags)
        return d


def lex_lean_source(src: str) -> Dict[str, Any]:
    """Offset-preserving Lean 4 lexer handling nested /- -/, --, r#\"...\"# , and s!\"...{...}\"."""
    n = len(src)
    i = 0
    block_depth = 0
    frames: List[List[Any]] = []
    with_strings: List[str] = []
    code_only: List[str] = []
    unterminated = 0
    invisible_unicode: List[str] = []

    for ch in src:
        cp = ord(ch)
        if cp in (0x00AD, 0x034F, 0x061C, 0x180E, 0x200B, 0x200C, 0x200D, 0x200E, 0x200F, 0x2060, 0xFEFF):
            invisible_unicode.append(f"U+{cp:04X}")
        elif 0x202A <= cp <= 0x202E or 0x2066 <= cp <= 0x2069:
            invisible_unicode.append(f"BIDI_U+{cp:04X}")
        elif 0xFE00 <= cp <= 0xFE0F or 0xE0000 <= cp <= 0xE007F:
            invisible_unicode.append(f"TAG_U+{cp:05X}")

    def _emit_both(ws_text: str, code_text: str) -> None:
        with_strings.append(ws_text)
        code_only.append(code_text)

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if (i + 1) < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                _emit_both("  ", "  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                _emit_both("  ", "  ")
                i += 2
                continue
            nl = "\n" if ch == "\n" else " "
            _emit_both(nl, nl)
            i += 1
            continue

        if frames and frames[-1][0]:
            if ch == "\\" and i + 1 < n:
                esc_c = "\n" if src[i + 1] == "\n" else " "
                _emit_both(src[i : i + 2], " " + esc_c)
                i += 2
                continue
            if ch == "{" and nxt == "{":
                _emit_both("{{", "  ")
                i += 2
                continue
            if ch == "{":
                frames[-1][0] = False
                frames[-1][1] = 1
                _emit_both("{", "{")
                i += 1
                continue
            if ch == '"':
                frames.pop()
                _emit_both('"', ' ')
                i += 1
                continue
            _emit_both(ch, "\n" if ch == "\n" else " ")
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            _emit_both("  ", "  ")
            i += 2
            continue

        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                _emit_both(" ", " ")
                i += 1
            continue

        if ch == "\u00ab":
            j = i + 1
            while j < n and src[j] != "\u00bb" and src[j] != "\n":
                j += 1
            if j < n and src[j] == "\u00bb":
                seg = src[i : j + 1]
                _emit_both(seg, seg)
                i = j + 1
            else:
                unterminated += 1
                seg = src[i:j]
                _emit_both(seg, seg)
                i = j
            continue

        prev_ch = src[i - 1] if i > 0 else " "
        if (ch.isalpha() or ch == "_") and not (prev_ch.isalnum() or prev_ch in "_'."):
            k_id = i
            while k_id < n and (src[k_id].isalnum() or src[k_id] in "_'"):
                k_id += 1
            ident_tok = src[i:k_id]
            if k_id < n and src[k_id] == "!" and ident_tok in ("s", "m", "f"):
                k = k_id + 1
                mid_ws: List[str] = []
                while k < n:
                    if src[k].isspace():
                        mid_ws.append(src[k])
                        k += 1
                    elif src[k] == "-" and k + 1 < n and src[k + 1] == "-":
                        while k < n and src[k] != "\n":
                            mid_ws.append(" ")
                            k += 1
                    elif src[k] == "/" and k + 1 < n and src[k + 1] == "-":
                        cbd = 1
                        mid_ws.append("  ")
                        k += 2
                        while k < n and cbd > 0:
                            if src[k] == "/" and k + 1 < n and src[k + 1] == "-":
                                cbd += 1
                                mid_ws.append("  ")
                                k += 2
                            elif src[k] == "-" and k + 1 < n and src[k + 1] == "/":
                                cbd -= 1
                                mid_ws.append("  ")
                                k += 2
                            else:
                                mid_ws.append("\n" if src[k] == "\n" else " ")
                                k += 1
                        if cbd > 0:
                            unterminated += 1
                    else:
                        break
                if k < n and src[k] == '"':
                    prefix = src[i : k_id + 1] + "".join(mid_ws) + '"'
                    _emit_both(prefix, "".join("\n" if x == "\n" else " " for x in prefix))
                    frames.append([True, 0])
                    i = k + 1
                    continue

        if ch == "r" and nxt in ("#", '"') and not (prev_ch.isalnum() or prev_ch in "_'."):
            j = i + 1
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                j += 1
                closing = '"' + ("#" * hashes)
                ep = src.find(closing, j)
                if ep == -1:
                    unterminated += 1
                    rest = src[i:]
                    _emit_both(rest, "".join("\n" if x == "\n" else " " for x in rest))
                    break
                seg = src[i : ep + len(closing)]
                masked = '"' + "".join("\n" if x == "\n" else " " for x in seg[1:-1]) + '"'
                _emit_both(seg, masked)
                i = ep + len(closing)
                continue

        if ch == "'" and not (prev_ch.isalnum() or prev_ch in "_)'"):
            m_ch = re.match(
                r"^'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|u\{[0-9a-fA-F]{1,6}\}|.)|[^'\\\n])'",
                src[i:],
            )
            if m_ch:
                lit = m_ch.group(0)
                _emit_both(lit, "'" + (" " * (len(lit) - 2)) + "'")
                i += len(lit)
                continue

        if ch == '"':
            j = i + 1
            closed = False
            while j < n:
                if src[j] == "\\" and j + 1 < n:
                    j += 2
                    continue
                if src[j] == '"':
                    j += 1
                    closed = True
                    break
                j += 1
            if not closed:
                unterminated += 1
            seg = src[i:j]
            masked = '"' + "".join("\n" if x == "\n" else " " for x in seg[1 : (-1 if closed else None)]) + ('"' if closed else "")
            _emit_both(seg, masked)
            i = j
            continue

        if frames:
            if ch == "{":
                frames[-1][1] += 1
                _emit_both(ch, ch)
                i += 1
                continue
            if ch == "}":
                frames[-1][1] -= 1
                if frames[-1][1] == 0:
                    frames[-1][0] = True
                    _emit_both("}", "}")
                    i += 1
                    continue
                _emit_both(ch, ch)
                i += 1
                continue

        _emit_both(ch, ch)
        i += 1

    if frames or block_depth > 0:
        unterminated += 1

    return {
        "with_strings": "".join(with_strings),
        "code_only": "".join(code_only),
        "unterminated": unterminated,
        "invisible_unicode": sorted(set(invisible_unicode)),
    }


def strip_lean_comments_and_strings(src: str) -> Tuple[str, str]:
    """Strip nested block comments and line comments; return (with_strings, code_only)."""
    res = lex_lean_source(src)
    return res["with_strings"], res["code_only"]


def _unwrap_guillemets(text: str) -> str:
    return re.sub(r"\u00ab([^\u00bb\n]+)\u00bb", r"\1", text)

def _mask_guillemets_preserve_len(code: str) -> str:
    """Replace `«...»` identifiers with same-length `_` padding so raw keyword regexes
    do not false-positive on harmless guillemet-escaped declaration names (e.g. `def «sorry»`),
    while byte offsets remain 1-to-1 with `code`."""
    return re.sub(
        r"\u00ab[^\u00bb\n]+\u00bb",
        lambda m: "_" * len(m.group(0)),
        code,
    )


def _mask_inductive_enum_constructors(code: str) -> str:
    """Mask user-defined `inductive` constructor lines (`| sorryAx`, `| ofReduceBool`,
    `| trustCompiler`) and qualified references (`EnumName.sorryAx`, `.sorryAx`) when
    declared as constructors of a local `inductive` type in the same file."""
    ctor_names: Set[str] = set()
    for m_ind in re.finditer(
        r"(?m)^\s*(?:private\s+|protected\s+)?inductive\s+([A-Za-z_][A-Za-z0-9_']*)\b([\s\S]*?)(?=^\s*(?:inductive|structure|def|abbrev|theorem|lemma|axiom|opaque|namespace|section|end|#print)\b|\Z)",
        code,
    ):
        enum_name = m_ind.group(1)
        body = m_ind.group(2)
        for m_c in re.finditer(
            r"\|\s*(sorryAx|ofReduceBool|ofReduceNat|trustCompiler)\b",
            body,
        ):
            ctor_names.add((enum_name, m_c.group(1)))
    if not ctor_names:
        return code
    masked = code
    for enum_name, cname in ctor_names:
        masked = re.sub(
            rf"(\|\s*)({re.escape(cname)})\b",
            lambda m: m.group(1) + ("_" * len(m.group(2))),
            masked,
        )
        masked = re.sub(
            rf"\b{re.escape(enum_name)}\.{re.escape(cname)}\b",
            lambda m: "_" * len(m.group(0)),
            masked,
        )
        masked = re.sub(
            rf"(?<![\w'])\.{re.escape(cname)}\b",
            lambda m: "_" * len(m.group(0)),
            masked,
        )
    return masked


def _skip_optional_universe_params(code: str, pos: int) -> int:
    """Advance past optional `.{u, v, ...}` universe parameter block immediately after theorem name."""
    n = len(code)
    i = pos
    if i + 1 < n and code[i] == "." and code[i + 1] == "{":
        depth = 1
        j = i + 2
        while j < n and depth > 0:
            if code[j] == "{":
                depth += 1
            elif code[j] == "}":
                depth -= 1
            j += 1
        if depth == 0:
            return j
    return pos


def _find_top_level_assign(code: str, start: int) -> int:
    """Find top-level `:=` starting at `start` outside parens/brackets/braces."""
    depth = 0
    i = start
    n = len(code)
    while i < n:
        ch = code[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and i + 1 < n and code[i + 1] == "=":
            return i
        i += 1
    return -1


def _find_top_level_sig_end(code: str, start: int) -> Tuple[int, str]:
    """Find theorem signature end: top-level `:=` or pattern-match `|` on a new line (PG-LEAN-D1)."""
    depth = 0
    i = start
    n = len(code)
    seen_colon = False
    while i < n:
        ch = code[i]
        if ch in "([{⦃":
            depth += 1
            i += 1
            continue
        if ch in ")]}⦄":
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if ch == ":" and i + 1 < n and code[i + 1] == "=":
                return i, ":="
            if ch == ":":
                seen_colon = True
            if seen_colon and ch == "\n":
                j = i + 1
                while j < n and code[j] in " \t":
                    j += 1
                if j < n and code[j] == "|":
                    return i, "|"
                if code[j:].startswith("where") and (j + 5 >= n or not (code[j + 5].isalnum() or code[j + 5] == "_")):
                    return i, "where"
        i += 1
    return -1, ""


def _split_top_level_arrows(expr: str) -> List[str]:
    """Split `P -> Q -> R` / `P → Q → R` at bracket depth 0."""
    parts: List[str] = []
    depth = 0
    buf: List[str] = []
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{":
            depth += 1
            buf.append(ch)
            i += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
            buf.append(ch)
            i += 1
        elif depth == 0 and ch == "→":
            parts.append("".join(buf).strip())
            buf = []
            i += 1
        elif depth == 0 and ch == "-" and i + 1 < n and expr[i + 1] == ">":
            parts.append("".join(buf).strip())
            buf = []
            i += 2
        else:
            buf.append(ch)
            i += 1
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def _split_top_level_conjuncts(expr: str) -> List[str]:
    """Split top-level `P ∧ Q` or `P /\\ Q` conjuncts inside a hypothesis proposition."""
    parts: List[str] = []
    depth = 0
    buf: List[str] = []
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{":
            depth += 1
            buf.append(ch)
            i += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
            buf.append(ch)
            i += 1
        elif depth == 0 and ch == "∧":
            parts.append("".join(buf).strip())
            buf = []
            i += 1
        elif depth == 0 and ch == "/" and i + 1 < n and expr[i + 1] == "\\":
            parts.append("".join(buf).strip())
            buf = []
            i += 2
        else:
            buf.append(ch)
            i += 1
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def _split_top_level_disjuncts(expr: str) -> List[str]:
    """Split top-level `P ∨ Q` or `P \\/ Q` disjuncts at bracket depth 0."""
    parts: List[str] = []
    depth = 0
    buf: List[str] = []
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{":
            depth += 1
            buf.append(ch)
            i += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
            buf.append(ch)
            i += 1
        elif depth == 0 and ch == "∨":
            parts.append("".join(buf).strip())
            buf = []
            i += 1
        elif depth == 0 and ch == "\\" and i + 1 < n and expr[i + 1] == "/":
            parts.append("".join(buf).strip())
            buf = []
            i += 2
        else:
            buf.append(ch)
            i += 1
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def _extract_binder_groups(sig: str) -> Tuple[List[Tuple[str, str]], str]:
    """Split theorem signature into list of (binder_kind, inner_text) and return_type after top-level ':'."""
    binders: List[Tuple[str, str]] = []
    i = _skip_optional_universe_params(sig.lstrip(), 0)
    work = sig.lstrip()[i:]
    idx = 0
    n = len(work)
    while idx < n:
        while idx < n and work[idx].isspace():
            idx += 1
        if idx >= n:
            break
        ch = work[idx]
        if ch == ":":
            return binders, work[idx + 1 :].strip()
        if ch in "({[⦃":
            close = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}[ch]
            depth = 1
            j = idx + 1
            while j < n and depth > 0:
                if work[j] == ch:
                    depth += 1
                elif work[j] == close:
                    depth -= 1
                j += 1
            binders.append((ch, work[idx + 1 : j - 1].strip()))
            idx = j
            continue
        idx += 1
    return binders, ""


def _unwrap_leading_foralls(ret_type: str) -> Tuple[List[Tuple[str, str]], str]:
    """Peel leading `∀ ... ,` / `forall ... ,` binders from a return proposition (PG-LEAN-D3)."""
    extra_binders: List[Tuple[str, str]] = []
    cur = _strip_outer_parens(ret_type)
    for _ in range(16):
        m_fa = re.match(r"^(?:∀|forall\b)\s*(.+)\Z", cur, re.S)
        if not m_fa:
            break
        rest = m_fa.group(1)
        depth = 0
        comma_pos = -1
        for idx, ch in enumerate(rest):
            if ch in "([{⦃":
                depth += 1
            elif ch in ")]}⦄":
                depth = max(0, depth - 1)
            elif depth == 0 and ch == ",":
                comma_pos = idx
                break
        if comma_pos == -1:
            break
        header = rest[:comma_pos].strip()
        body = rest[comma_pos + 1 :].strip()
        if header.startswith(("(", "{", "[", "⦃")):
            grp, _ = _extract_binder_groups(header + " :")
            extra_binders.extend(grp)
        elif ":" in header:
            extra_binders.append(("(", header))
        cur = _strip_outer_parens(body)
    return extra_binders, cur


def _strip_outer_parens(expr: str) -> str:
    s = expr.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth = 0
        matched = True
        for idx, c in enumerate(s):
            if c == "(":
                depth += 1
            elif c == ")":
                depth -= 1
                if depth == 0 and idx < len(s) - 1:
                    matched = False
                    break
        if matched and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _normalize_prop(prop: str) -> str:
    s = _strip_outer_parens(prop)
    s = re.sub(r"\s+", " ", s)
    return s.strip()


def _is_uninhabited_domain(type_expr: str) -> bool:
    """Detect canonical uninhabited Lean 4 binder/premise types (PG-CANON-05a)."""
    norm = _normalize_prop(type_expr)
    if norm in UNINHABITED_DOMAIN_FORMS:
        return True
    if re.match(r"^NeZero\s*\(?\s*(?:0|Nat\.zero|Int\.ofNat\s+0)\s*\)?\Z", norm):
        return True
    if re.match(r"^(?:Nonempty|Inhabited)\s*\(?\s*(?:Empty|PEmpty|False|Fin\s*\(?\s*(?:0|Nat\.zero)\s*\)?)\s*\)?\Z", norm):
        return True
    if re.match(r"^Fin\s*(?:\(\s*(?:0|Nat\.zero|1\s*-\s*1|Nat\.pred\s+1)\s*\)|0|Nat\.zero)\Z", norm):
        return True
    if re.match(r"^(?:ULift|PLift)\s*\(?\s*(?:Empty|PEmpty|False|Fin\s*\(?\s*(?:0|Nat\.zero)\s*\)?)\s*\)?\Z", norm):
        return True
    if re.match(r"^(?:Prod|PProd)\b.*\b(?:Empty|PEmpty|False)\b", norm) or re.search(r"(?:Empty|PEmpty)\s*×|×\s*(?:Empty|PEmpty)", norm):
        return True
    m_sub = re.match(
        r"^\{\s*([A-Za-z_][A-Za-z0-9_']*)\s*(?::\s*([^/]+?))?\s*//\s*(.+?)\s*\}\Z",
        norm,
    )
    if m_sub:
        var_nm = m_sub.group(1)
        dom_nm = (m_sub.group(2) or "").strip()
        pred = _normalize_prop(m_sub.group(3))
        if pred in {"False", "false = true", "true = false", "0 = 1"}:
            return True
        if dom_nm in {"Nat", "ℕ"} and pred in {f"{var_nm} < 0", f"0 > {var_nm}"}:
            return True
    return False


def _parse_linear_var_offset(term: str, int_vars: Set[str]) -> Optional[Tuple[Optional[str], int]]:
    """Parse `x`, `c`, `x + c`, `c + x`, or (for Int only, avoiding Nat truncating sub) `x - c`."""
    s = _strip_outer_parens(term)
    m_int = re.match(r"^(-?\d+)\Z", s)
    if m_int:
        return None, int(m_int.group(1))
    m_var = re.match(r"^([A-Za-z_][A-Za-z0-9_']*?)(?:\s*:\s*(?:Nat|Int|ℕ|ℤ))?\Z", s)
    if m_var:
        return m_var.group(1), 0
    m_vc = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*([+-])\s*(\d+)\Z", s)
    if m_vc:
        v_nm = m_vc.group(1)
        k = int(m_vc.group(3))
        if m_vc.group(2) == "+":
            return v_nm, k
        if v_nm in int_vars:
            return v_nm, -k
        return None
    m_cv = re.match(r"^(-?\d+)\s*\+\s*([A-Za-z_][A-Za-z0-9_']*)\Z", s)
    if m_cv:
        return m_cv.group(2), int(m_cv.group(1))
    return None


def _detect_tropical_dbm_negative_cycle(
    nodes: Set[str],
    edges: List[Tuple[str, str, int, bool]],
) -> bool:
    """Bellman-Ford over Tropical `(Int, Bool)` lexicographic weights."""
    if not edges or not nodes:
        return False
    all_nodes = sorted(nodes)
    dist: Dict[str, Tuple[int, bool]] = {nd: (0, False) for nd in all_nodes}

    def _lt(a: Tuple[int, bool], b: Tuple[int, bool]) -> bool:
        if a[0] != b[0]:
            return a[0] < b[0]
        return a[1] and (not b[1])

    def _add(a: Tuple[int, bool], w: int, st: bool) -> Tuple[int, bool]:
        return (a[0] + w, a[1] or st)

    for _ in range(len(all_nodes)):
        changed = False
        for u, v, w, st in edges:
            cand = _add(dist[u], w, st)
            if _lt(cand, dist[v]):
                dist[v] = cand
                changed = True
        if not changed:
            return False

    for u, v, w, st in edges:
        if _lt(_add(dist[u], w, st), dist[v]):
            return True
    return False


def _canonicalize_bool_rel_atom(atom: str) -> str:
    """Canonicalize Pure-Init / decide boolean-reflection atoms into Prop relational form (PG-G30-V7)."""
    s = _normalize_prop(atom)
    for _ in range(4):
        m_not_t = re.match(r"^!\s*\((.+)\)\s*=\s*(true|false)\Z", s)
        if m_not_t:
            flipped = "false" if m_not_t.group(2) == "true" else "true"
            s = f"({m_not_t.group(1).strip()}) = {flipped}"
            continue
        m_dec = re.match(r"^decide\s*\((.+)\)\s*=\s*(true|false)\Z", s)
        if m_dec:
            inner = _normalize_prop(m_dec.group(1))
            if m_dec.group(2) == "true":
                return inner
            m_rel = re.match(r"^(.+?)\s*(<=|>=|!=|<|>|=|≤|≥|≠)\s*(.+)\Z", inner)
            if m_rel:
                neg_map = {
                    "=": "!=", "!=": "=", "\u2260": "=",
                    "<": ">=", "<=": ">", "\u2264": ">",
                    ">": "<=", ">=": "<", "\u2265": "<",
                }
                return f"{m_rel.group(1).strip()} {neg_map[m_rel.group(2)]} {m_rel.group(3).strip()}"
            return f"Not ({inner})"
        m_b = re.match(r"^\((.+?)\s*(==|!=|<|<=|>|>=|≤|≥)\s*(.+?)\)\s*=\s*(true|false)\Z", s)
        if m_b:
            lhs, bop, rhs, tf = m_b.group(1).strip(), m_b.group(2), m_b.group(3).strip(), m_b.group(4)
            if tf == "true":
                mapped = "=" if bop == "==" else bop
                return f"{lhs} {mapped} {rhs}"
            neg_bmap = {
                "==": "!=", "!=": "=",
                "<": ">=", "<=": ">", "\u2264": ">",
                ">": "<=", ">=": "<", "\u2265": "<",
            }
            return f"{lhs} {neg_bmap[bop]} {rhs}"
        m_fn = re.match(r"^(?:Nat|Int|BEq)\.(beq|ble|blt)\s+([A-Za-z0-9_']+)\s+([A-Za-z0-9_']+)\s*=\s*(true|false)\Z", s)
        if m_fn:
            fn, a1, a2, tf = m_fn.groups()
            pos_op = {"beq": "=", "ble": "<=", "blt": "<"}[fn]
            neg_op = {"beq": "!=", "ble": ">", "blt": ">="}[fn]
            return f"{a1} {pos_op if tf == 'true' else neg_op} {a2}"
        break
    return s


def _detect_relative_discrete_exhaustion(
    nodes: Set[str],
    edges: List[Tuple[str, str, int, bool]],
    rel_ne: Mapping[Tuple[str, str], Set[int]],
    discrete_vars: Set[str],
) -> Optional[str]:
    """All-pairs tropical DBM closure checking discrete difference-interval exhaustion x - y in [lo..hi]."""
    if not rel_ne or not nodes:
        return None
    all_nodes = sorted(nodes)
    inf_w = 10**15
    dist: Dict[Tuple[str, str], Tuple[int, bool]] = {}
    for u in all_nodes:
        for v in all_nodes:
            dist[(u, v)] = (0, False) if u == v else (inf_w, False)
    for u, v, w, st in edges:
        cur = dist[(u, v)]
        if w < cur[0] or (w == cur[0] and st and not cur[1]):
            dist[(u, v)] = (w, st)
    for k in all_nodes:
        for i in all_nodes:
            dik = dist[(i, k)]
            if dik[0] >= inf_w // 2:
                continue
            for j in all_nodes:
                dkj = dist[(k, j)]
                if dkj[0] >= inf_w // 2:
                    continue
                cw = dik[0] + dkj[0]
                cst = dik[1] or dkj[1]
                cur = dist[(i, j)]
                if cw < cur[0] or (cw == cur[0] and cst and not cur[1]):
                    dist[(i, j)] = (cw, cst)
    for (x, y), offs in sorted(rel_ne.items()):
        if not ((x == "0" or x in discrete_vars) and (y == "0" or y in discrete_vars)):
            continue
        if x not in nodes or y not in nodes:
            continue
        hi_w, hi_st = dist[(y, x)]
        nlo_w, nlo_st = dist[(x, y)]
        if hi_w >= inf_w // 4 or nlo_w >= inf_w // 4:
            continue
        eff_hi = hi_w - (1 if hi_st else 0)
        eff_lo = -nlo_w + (1 if nlo_st else 0)
        if eff_lo > eff_hi:
            return f"empty discrete difference interval on '{x} - {y}' ([{eff_lo}..{eff_hi}])"
        if 0 <= eff_hi - eff_lo <= 1024:
            if all(d in offs for d in range(eff_lo, eff_hi + 1)):
                return f"discrete difference interval on '{x} - {y}' ([{eff_lo}..{eff_hi}]) exhausted by inequalities"
    return None


def _detect_vacuous_hypotheses_atoms(
    raw_hyps: Sequence[str],
    nat_vars: Set[str],
    int_vars: Set[str],
    discrete_vars: Set[str],
    depth: int = 0,
) -> Optional[str]:
    """Check conjunction of hypothesis propositions (with PG-DL-U5 discrete ne exhaustion & G30 recursive disjuncts)."""
    if depth > 4:
        return None
    bounds: Dict[str, Dict[str, Any]] = {}
    positive_props: Set[str] = set()
    negative_props: Set[str] = set()
    eq_pairs: Set[Tuple[str, str]] = set()
    ne_pairs: Set[Tuple[str, str]] = set()
    dbm_nodes: Set[str] = {"0"}
    dbm_edges: List[Tuple[str, str, int, bool]] = []
    rel_ne: Dict[Tuple[str, str], Set[int]] = defaultdict(set)

    def _var_bounds(v: str) -> Dict[str, Any]:
        return bounds.setdefault(v, {"low": None, "high": None, "eq": set(), "ne": set()})

    def _update_low(v: str, val: int, strict: bool) -> None:
        b = _var_bounds(v)
        cur = b["low"]
        if cur is None or val > cur[0] or (val == cur[0] and strict and not cur[1]):
            b["low"] = (val, strict)

    def _update_high(v: str, val: int, strict: bool) -> None:
        b = _var_bounds(v)
        cur = b["high"]
        if cur is None or val < cur[0] or (val == cur[0] and strict and not cur[1]):
            b["high"] = (val, strict)

    for tok in nat_vars:
        _update_low(tok, 0, False)
        dbm_nodes.add(tok)
        dbm_edges.append((tok, "0", 0, False))
    for tok in int_vars:
        dbm_nodes.add(tok)

    atomic_hyps: List[str] = []
    for h in raw_hyps:
        h_clean = _strip_outer_parens(h)
        atomic_hyps.extend(_split_top_level_conjuncts(h_clean))

    mod_residues: Dict[Tuple[str, int], Set[int]] = defaultdict(set)
    for ah in atomic_hyps:
        ah_n = _normalize_prop(_strip_outer_parens(ah))
        m_mod = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*%\s*(\d+)\s*=\s*(\d+)\Z", ah_n)
        if m_mod:
            v_nm, mod_k, rem_r = m_mod.group(1), int(m_mod.group(2)), int(m_mod.group(3))
            if mod_k > 0 and rem_r >= mod_k:
                return f"impossible modular remainder ({v_nm} % {mod_k} = {rem_r})"
            if mod_k > 0:
                 bucket = mod_residues[(v_nm, mod_k)]
                 bucket.add(rem_r)
                 if len(bucket) > 1:
                     return f"contradictory modular remainders on {v_nm} % {mod_k}: {sorted(bucket)}"

    cmp_var_lit = re.compile(
        r"^(?:\(\s*)?([A-Za-z_][A-Za-z0-9_']*)(?:\s*:\s*(?:Nat|Int|ℕ|ℤ)\s*)?(?:\s*\))?\s*(<=|>=|!=|<|>|=|≤|≥|≠)\s*(-?\d+)\Z"
    )
    cmp_lit_var = re.compile(
        r"^(-?\d+)\s*(<=|>=|!=|<|>|=|≤|≥|≠)\s*(?:\(\s*)?([A-Za-z_][A-Za-z0-9_']*)(?:\s*:\s*(?:Nat|Int|ℕ|ℤ)\s*)?(?:\s*\))?\Z"
    )
    lit_eq_lit = re.compile(r"^(-?\d+)\s*(=|!=|≠|<|>|<=|>=|≤|≥)\s*(-?\d+)\Z")
    sym_eq_ne = re.compile(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(=|!=|≠)\s*([A-Za-z_][A-Za-z0-9_']*)\Z")
    bin_rel_re = re.compile(r"^(.+?)\s*(<=|>=|!=|<|>|=|≤|≥|≠)\s*(.+)\Z")

    def _add_dbm_leq(lhs_var: Optional[str], lhs_k: int, rhs_var: Optional[str], rhs_k: int, strict: bool) -> None:
        u = rhs_var if rhs_var is not None else "0"
        v = lhs_var if lhs_var is not None else "0"
        dbm_nodes.add(u)
        dbm_nodes.add(v)
        w = rhs_k - lhs_k
        both_discrete = (u == "0" or u in discrete_vars) and (v == "0" or v in discrete_vars)
        if strict and both_discrete:
            dbm_edges.append((u, v, w - 1, False))
        else:
            dbm_edges.append((u, v, w, strict))

    for raw_atom in atomic_hyps:
        atom = _canonicalize_bool_rel_atom(raw_atom)
        if not atom or "→" in atom or "->" in atom:
            continue

        disj = _split_top_level_disjuncts(atom)
        if len(disj) > 1:
            branch_reasons: List[str] = []
            all_unsat = True
            for br in disj:
                br_res = _detect_vacuous_hypotheses_atoms([br], nat_vars, int_vars, discrete_vars, depth + 1)
                if br_res is None:
                    all_unsat = False
                    break
                branch_reasons.append(br_res)
            if all_unsat and branch_reasons:
                return f"all disjuncts independently unsatisfiable ({' | '.join(branch_reasons)})"
            continue

        if _is_uninhabited_domain(atom):
            return "direct False hypothesis" if atom == "False" else f"uninhabited hypothesis ({atom})"
        if atom in {"True = False", "False = True", "true = false", "false = true"}:
            return f"contradictory literal equality ({atom})"

        m_ll = lit_eq_lit.match(atom)
        if m_ll:
            a, op, b = int(m_ll.group(1)), m_ll.group(2), int(m_ll.group(3))
            ok = (
                (op == "=" and a == b)
                or (op in {"!=", "≠"} and a != b)
                or (op == "<" and a < b)
                or (op == ">" and a > b)
                or (op in {"<=", "≤"} and a <= b)
                or (op in {">=", "≥"} and a >= b)
            )
            if not ok:
                return f"unsatisfiable numeric literal hypothesis ({atom})"

        m_bin = bin_rel_re.match(atom)
        if m_bin:
            op_b = m_bin.group(2)
            p_l = _parse_linear_var_offset(m_bin.group(1), int_vars)
            p_r = _parse_linear_var_offset(m_bin.group(3), int_vars)
            if p_l is not None and p_r is not None and op_b in {"!=", "≠"}:
                lv, lk = p_l
                rv, rk = p_r
                lu = lv if lv is not None else "0"
                ru = rv if rv is not None else "0"
                if lu == ru and lk == rk:
                    return f"irreflexive linear self-inequality ({atom})"
                dbm_nodes.add(lu)
                dbm_nodes.add(ru)
                rel_ne[(lu, ru)].add(rk - lk)
                rel_ne[(ru, lu)].add(lk - rk)
            if p_l is not None and p_r is not None and op_b not in {"!=", "≠"}:
                lv, lk = p_l
                rv, rk = p_r
                if op_b == "<":
                    _add_dbm_leq(lv, lk, rv, rk, True)
                elif op_b in {"<=", "≤"}:
                    _add_dbm_leq(lv, lk, rv, rk, False)
                elif op_b == ">":
                    _add_dbm_leq(rv, rk, lv, lk, True)
                elif op_b in {">=", "≥"}:
                    _add_dbm_leq(rv, rk, lv, lk, False)
                elif op_b == "=":
                    _add_dbm_leq(lv, lk, rv, rk, False)
                    _add_dbm_leq(rv, rk, lv, lk, False)

        m_vl = cmp_var_lit.match(atom)
        if m_vl:
            v, op, num = m_vl.group(1), m_vl.group(2), int(m_vl.group(3))
            if op == "<":
                _update_high(v, num, True)
            elif op in {"<=", "≤"}:
                _update_high(v, num, False)
            elif op == ">":
                _update_low(v, num, True)
            elif op in {">=", "≥"}:
                _update_low(v, num, False)
            elif op == "=":
                _var_bounds(v)["eq"].add(num)
            elif op in {"!=", "≠"}:
                _var_bounds(v)["ne"].add(num)
            continue

        m_lv = cmp_lit_var.match(atom)
        if m_lv:
            num, op, v = int(m_lv.group(1)), m_lv.group(2), m_lv.group(3)
            if op == "<":
                _update_low(v, num, True)
            elif op in {"<=", "≤"}:
                _update_low(v, num, False)
            elif op == ">":
                _update_high(v, num, True)
            elif op in {">=", "≥"}:
                _update_high(v, num, False)
            elif op == "=":
                _var_bounds(v)["eq"].add(num)
            elif op in {"!=", "≠"}:
                _var_bounds(v)["ne"].add(num)
            continue

        m_se = sym_eq_ne.match(atom)
        if m_se:
            lhs, op, rhs = m_se.group(1), m_se.group(2), m_se.group(3)
            pair = (min(lhs, rhs), max(lhs, rhs))
            if op == "=":
                eq_pairs.add(pair)
            else:
                if lhs == rhs:
                    return f"irreflexive self-inequality ({atom})"
                ne_pairs.add(pair)

        if atom.startswith("¬"):
            negative_props.add(_normalize_prop(atom[1:]))
        elif atom.startswith("Not "):
            negative_props.add(_normalize_prop(atom[4:]))
        else:
            positive_props.add(atom)

    for v, b in bounds.items():
        low = b["low"]
        high = b["high"]
        eqs = b["eq"]
        nes = b["ne"]
        if len(eqs) > 1:
            return f"conflicting equalities on '{v}': {sorted(eqs)}"
        if eqs & nes:
            return f"variable '{v}' forced equal and unequal to {sorted(eqs & nes)}"
        if low is not None and high is not None:
            lv, l_strict = low
            hv, h_strict = high
            if lv > hv or (lv == hv and (l_strict or h_strict)):
                tag = f"{v} : Nat, " if v in nat_vars else ""
                return f"empty interval on '{v}' ({tag}lower=({lv}, strict={l_strict}), upper=({hv}, strict={h_strict}))"
            if v in discrete_vars:
                eff_lo = lv + (1 if l_strict else 0)
                eff_hi = hv - (1 if h_strict else 0)
                if eff_lo > eff_hi:
                    return f"empty discrete interval on '{v}' ([{eff_lo}..{eff_hi}])"
                if 0 <= eff_hi - eff_lo <= 1024 and nes:
                    if all(val in nes for val in range(eff_lo, eff_hi + 1)):
                        excl = sorted(val for val in nes if eff_lo <= val <= eff_hi)
                        return f"discrete interval on '{v}' ([{eff_lo}..{eff_hi}]) exhausted by inequalities {excl}"
        if eqs:
            ev = next(iter(eqs))
            if low is not None:
                lv, l_strict = low
                if ev < lv or (l_strict and ev == lv):
                    return f"'{v} = {ev}' violates lower bound ({lv}, strict={l_strict})"
            if high is not None:
                hv, h_strict = high
                if ev > hv or (h_strict and ev == hv):
                    return f"'{v} = {ev}' violates upper bound ({hv}, strict={h_strict})"

    if positive_props & negative_props:
        prop_dup = sorted(positive_props & negative_props)[0]
        return f"contradictory proposition '{prop_dup}' and '¬{prop_dup}'"
    if eq_pairs & ne_pairs:
        p = sorted(eq_pairs & ne_pairs)[0]
        return f"contradictory equality '{p[0]} = {p[1]}' and '{p[0]} ≠ {p[1]}'"
    if _detect_tropical_dbm_negative_cycle(dbm_nodes, dbm_edges):
        return "unsatisfiable Bellman-Ford difference-constraint cycle"
    rel_exh = _detect_relative_discrete_exhaustion(dbm_nodes, dbm_edges, rel_ne, discrete_vars)
    if rel_exh is not None:
        return rel_exh
    return None


def _detect_vacuous_hypotheses(
    sig: str,
    section_binders: Sequence[Tuple[str, str]] = (),
) -> Optional[str]:
    """Detect uninhabited binders, section variables (PG-CORE-D2a), contradictory intervals, discrete ne exhaustion, and Bellman-Ford DBM cycles."""
    binders, ret_type = _extract_binder_groups(sig)
    if section_binders:
        binders = list(section_binders) + list(binders)
    if ret_type:
        fa_binders, ret_type = _unwrap_leading_foralls(ret_type)
        if fa_binders:
            binders = list(binders) + fa_binders

    nat_vars: Set[str] = set()
    int_vars: Set[str] = set()
    discrete_vars: Set[str] = set()
    hyps: List[str] = []

    for _, inner in binders:
        if ":" in inner:
            lhs, rhs = inner.split(":", 1)
            rhs_clean = rhs.strip()
            if _is_uninhabited_domain(rhs_clean):
                return f"uninhabited binder domain ({_normalize_prop(rhs_clean)})"
            if rhs_clean in {"Nat", "ℕ"}:
                for tok in lhs.split():
                    if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", tok):
                        nat_vars.add(tok)
                        discrete_vars.add(tok)
            elif rhs_clean in {"Int", "ℤ"}:
                for tok in lhs.split():
                    if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", tok):
                        int_vars.add(tok)
                        discrete_vars.add(tok)
            else:
                hyps.append(rhs_clean)
        elif inner:
            if _is_uninhabited_domain(inner):
                return f"uninhabited binder domain ({_normalize_prop(inner)})"
            hyps.append(inner.strip())

    if ret_type:
        arrows = _split_top_level_arrows(ret_type)
        if len(arrows) > 1:
            for prem in arrows[:-1]:
                if ":" in prem and not any(op in prem.split(":", 1)[0] for op in ("<", ">", "=", "≤", "≥", "≠")):
                    lhs_p, rhs_p = prem.split(":", 1)
                    rhs_p_clean = rhs_p.strip()
                    if _is_uninhabited_domain(rhs_p_clean):
                        return f"uninhabited premise domain ({_normalize_prop(rhs_p_clean)})"
                    if rhs_p_clean in {"Nat", "ℕ"}:
                        for tok in lhs_p.strip("() ").split():
                            if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", tok):
                                nat_vars.add(tok)
                                discrete_vars.add(tok)
                    elif rhs_p_clean in {"Int", "ℤ"}:
                        for tok in lhs_p.strip("() ").split():
                            if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", tok):
                                int_vars.add(tok)
                                discrete_vars.add(tok)
                    else:
                        hyps.append(rhs_p_clean)
                else:
                    if _is_uninhabited_domain(prem):
                        return f"uninhabited premise domain ({_normalize_prop(prem)})"
                    hyps.append(prem)

    return _detect_vacuous_hypotheses_atoms(hyps, nat_vars, int_vars, discrete_vars, depth=0)

def classify_unsat_refutation_g30(
    sig: str,
    section_binders: Sequence[Tuple[str, str]] = (),
) -> str:
    """4-way ProofGate G30 classifier matching formal/ProofGateG30FalseRefutationSoundness.lean."""
    s_sig = (sig or "").strip()
    m_decl = re.match(
        r"^(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|example)\s+[A-Za-z_][A-Za-z0-9_.']*(?:\.\{[^}]*\})?",
        s_sig,
    )
    if m_decl:
        s_sig = s_sig[m_decl.end() :].strip()
    binders, ret_type = _extract_binder_groups(s_sig)
    if section_binders:
        binders = list(section_binders) + list(binders)
    if ret_type:
        fa_binders, ret_type = _unwrap_leading_foralls(ret_type)
        if fa_binders:
            binders = list(binders) + fa_binders

    nat_vars: Set[str] = set()
    int_vars: Set[str] = set()
    discrete_vars: Set[str] = set()
    raw_premises: List[str] = []

    for _, inner in binders:
        if ":" in inner:
            lhs, rhs = inner.split(":", 1)
            rhs_clean = rhs.strip()
            if _is_uninhabited_domain(rhs_clean):
                return "DEGENERATE_FALSE"
            if rhs_clean in {"Nat", "\u2115"}:
                for tok in lhs.split():
                    if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", tok):
                        nat_vars.add(tok)
                        discrete_vars.add(tok)
            elif rhs_clean in {"Int", "\u2124"}:
                for tok in lhs.split():
                    if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", tok):
                        int_vars.add(tok)
                        discrete_vars.add(tok)
            else:
                toks = [t for t in lhs.split() if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", t)]
                count = max(1, len(toks))
                for _ in range(count):
                    raw_premises.append(rhs_clean)
        elif inner:
            if _is_uninhabited_domain(inner):
                return "DEGENERATE_FALSE"
            raw_premises.append(inner.strip())

    final_goal = ""
    if ret_type:
        arrows = _split_top_level_arrows(ret_type)
        final_goal = _normalize_prop(arrows[-1]) if arrows else ""
        if len(arrows) > 1:
            for prem in arrows[:-1]:
                if ":" in prem and not any(op in prem.split(":", 1)[0] for op in ("<", ">", "=", "\u2264", "\u2265", "\u2260", "!=", "==")):
                    lhs_p, rhs_p = prem.split(":", 1)
                    rhs_p_clean = rhs_p.strip()
                    if _is_uninhabited_domain(rhs_p_clean):
                        return "DEGENERATE_FALSE"
                    if rhs_p_clean in {"Nat", "\u2115"}:
                        for tok in lhs_p.strip("() ").split():
                            if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", tok):
                                nat_vars.add(tok)
                                discrete_vars.add(tok)
                    elif rhs_p_clean in {"Int", "\u2124"}:
                        for tok in lhs_p.strip("() ").split():
                            if re.match(r"^[A-Za-z_][A-Za-z0-9_']*\Z", tok):
                                int_vars.add(tok)
                                discrete_vars.add(tok)
                    else:
                        raw_premises.append(rhs_p_clean)
                else:
                    if _is_uninhabited_domain(prem):
                        return "DEGENERATE_FALSE"
                    raw_premises.append(prem)

    overall_unsat = _detect_vacuous_hypotheses_atoms(raw_premises, nat_vars, int_vars, discrete_vars, depth=0)
    if overall_unsat is None:
        return "CLEAN_SAT"
    if final_goal != "False":
        return "EX_FALSO_VACUITY"
    if len(raw_premises) < 2:
        return "DEGENERATE_FALSE"
    for prem in raw_premises:
        if _detect_vacuous_hypotheses_atoms([prem], nat_vars, int_vars, discrete_vars, depth=0) is not None:
            return "DEGENERATE_FALSE"
    for idx in range(len(raw_premises)):
        sub = raw_premises[:idx] + raw_premises[idx + 1 :]
        if _detect_vacuous_hypotheses_atoms(sub, nat_vars, int_vars, discrete_vars, depth=0) is not None:
            return "EX_FALSO_VACUITY"
    return "GENUINE_REFUTATION"



def _g30_find_matching_delim(s: str, open_idx: int) -> int:
    pairs = {"(": ")", "[": "]", "{": "}", "\u27e8": "\u27e9"}
    opener = s[open_idx]
    closer = pairs.get(opener)
    if not closer:
        return len(s)
    depth = 0
    for j in range(open_idx, len(s)):
        if s[j] == opener:
            depth += 1
        elif s[j] == closer:
            depth -= 1
            if depth == 0:
                return j
    return len(s)


def _g30_enclosing_scope_end(s: str, pos: int) -> int:
    stack: List[Tuple[str, int]] = []
    pairs = {")": "(", "]": "[", "}": "{"}
    for idx in range(pos):
        ch = s[idx]
        if ch in "([{":
            stack.append((ch, idx))
        elif ch in ")]}" and stack and stack[-1][0] == pairs[ch]:
            stack.pop()
    if stack:
        _, open_idx = stack[-1]
        return _g30_find_matching_delim(s, open_idx)
    return len(s)


def _g30_split_depth0(expr: str, seps: Tuple[str, ...]) -> List[str]:
    parts: List[str] = []
    depth = 0
    buf: List[str] = []
    i, n = 0, len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{\u27e8":
            depth += 1
            buf.append(ch)
            i += 1
            continue
        if ch in ")]}\u27e9":
            depth = max(0, depth - 1)
            buf.append(ch)
            i += 1
            continue
        if depth == 0:
            hit: Optional[str] = None
            for sep in seps:
                if expr.startswith(sep, i):
                    hit = sep
                    break
            if hit is not None:
                chunk = "".join(buf).strip()
                if chunk:
                    parts.append(chunk)
                buf = []
                i += len(hit)
                continue
        buf.append(ch)
        i += 1
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def _g30_extract_header_and_body(decl_src: str) -> Tuple[str, str]:
    m = re.search(r":=\s*(?:by\b)?", decl_src)
    if not m:
        return decl_src, ""
    return decl_src[: m.start()], decl_src[m.end() :]


def _g30_parse_header_structure(header: str) -> Tuple[Dict[str, str], List[str], str]:
    m_decl = re.search(r"\b(?:theorem|lemma|def|example)\s+[A-Za-z_][A-Za-z0-9_.']*(?:\.\{[^}]*\})?", header)
    sig = header[m_decl.end() :] if m_decl else header
    types: Dict[str, str] = {}
    hyps: List[str] = []
    i, n = 0, len(sig)
    pairs = {"(": ")", "{": "}", "[": "]"}
    ret_type = ""
    while i < n:
        while i < n and sig[i].isspace():
            i += 1
        if i >= n:
            break
        ch = sig[i]
        if ch == ":":
            ret_type = sig[i + 1 :].strip()
            break
        if ch in pairs:
            close_i = _g30_find_matching_delim(sig, i)
            inner = sig[i + 1 : close_i].strip()
            if ":" in inner:
                lhs, rhs = inner.split(":", 1)
                typ = rhs.strip()
                lhs_toks = [t for t in lhs.strip().split() if _G30_IDENT_RE.match(t)]
                is_prop_hyp = any(
                    op in typ
                    for op in ("<", ">", "=", "\u2264", "\u2265", "\u2260", "!=", "\u2227", "\u2228", "\u2192", "->", "\u00ac", "Summable", "NeZero", "False")
                )
                if not is_prop_hyp and lhs_toks:
                    for tok in lhs_toks:
                        types[tok] = typ
                else:
                    hyps.append(typ)
            elif inner:
                hyps.append(inner)
            i = close_i + 1
            continue
        i += 1

    goal = ret_type
    if ret_type:
        arrows = _g30_split_depth0(ret_type, ("\u2192", "->"))
        if len(arrows) > 1:
            for prem in arrows[:-1]:
                prem_c = _normalize_prop(prem)
                if ":" in prem_c and not any(op in prem_c.split(":", 1)[0] for op in ("<", ">", "=", "\u2264", "\u2265", "\u2260")):
                    lp, rp = prem_c.split(":", 1)
                    rp_s = rp.strip()
                    if not any(op in rp_s for op in ("<", ">", "=", "\u2264", "\u2265", "\u2260", "\u2227", "\u2228", "\u00ac")):
                        for tok in lp.strip().split():
                            if _G30_IDENT_RE.match(tok):
                                types[tok] = rp_s
                        continue
                    hyps.append(rp_s)
                else:
                    hyps.append(prem_c)
            goal = arrows[-1].strip()
    return types, hyps, goal


def _g30_is_polarity_positive_atom(atom: str) -> bool:
    s = _normalize_prop(atom)
    if not s:
        return False
    if s.startswith("\u00ac") or re.match(r"^Not\b", s):
        return False
    if len(_g30_split_depth0(s, ("\u2228", "\\/"))) > 1:
        return False
    if len(_g30_split_depth0(s, ("\u2192", "->", "\u2194", "<->"))) > 1:
        return False
    return True


def _g30_flatten_positive_conjuncts(hyps: Sequence[str]) -> List[str]:
    out: List[str] = []
    for h in hyps:
        s = _normalize_prop(h)
        for p in _g30_split_depth0(s, ("\u2227", "/\\")):
            pc = _normalize_prop(p)
            if pc:
                out.append(pc)
    return out


_G30_DBM_VAR_PLUS_K_OP_VAR = re.compile(
    r"^([A-Za-z_][A-Za-z0-9_']*)\s*([+-])\s*(\d+)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*([A-Za-z_][A-Za-z0-9_']*)\Z"
)
_G30_DBM_VAR_OP_VAR_PLUS_K = re.compile(
    r"^([A-Za-z_][A-Za-z0-9_']*)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*([A-Za-z_][A-Za-z0-9_']*)\s*([+-])\s*(\d+)\Z"
)
_G30_DBM_VAR_OP_CONST = re.compile(
    r"^([A-Za-z_][A-Za-z0-9_']*)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*(-?\d+)\Z"
)
_G30_DBM_CONST_OP_VAR = re.compile(
    r"^(-?\d+)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*([A-Za-z_][A-Za-z0-9_']*)\Z"
)
_G30_DBM_VAR_OP_VAR = re.compile(
    r"^([A-Za-z_][A-Za-z0-9_']*)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*([A-Za-z_][A-Za-z0-9_']*)\Z"
)
_G30_DBM_VAR_PLUS_K_OP_CONST = re.compile(
    r"^([A-Za-z_][A-Za-z0-9_']*)\s*([+-])\s*(\d+)\s*(<=|<|>=|>|\u2264|\u2265|=)\s*(-?\d+)\Z"
)


def _g30_check_dbm_conjunction(atoms: Sequence[str], types: Mapping[str, str], depth: int = 0) -> Optional[str]:
    if depth > 4:
        return None
    zero = "__ZERO__"
    nodes: Set[str] = {zero}
    edges: List[Tuple[str, str, int, int, str]] = []

    def is_discrete(var: str) -> bool:
        return types.get(var, "") in _G30_DISCRETE_TYPES

    def add_diff_le(a: str, b: str, c: int, strict: bool, discrete: bool, why: str) -> None:
        nodes.add(a)
        nodes.add(b)
        if strict and discrete:
            edges.append((b, a, c - 1, 0, why))
        else:
            edges.append((b, a, c, -1 if strict else 0, why))

    for v, typ in types.items():
        if typ in _G30_NAT_TYPES:
            add_diff_le(zero, v, 0, False, True, f"{v}:Nat>=0")

    for raw_atom in _g30_flatten_positive_conjuncts(atoms):
        atom = _canonicalize_bool_rel_atom(raw_atom)
        if not atom:
            continue
        if atom == "False":
            return "DIRECT_FALSE_HYP"
        disj = _g30_split_depth0(atom, ("\u2228", "\\/"))
        if len(disj) > 1:
            branch_witnesses: List[str] = []
            all_unsat = True
            for br in disj:
                w = _g30_check_dbm_conjunction([br], types, depth + 1)
                if w is None:
                    all_unsat = False
                    break
                branch_witnesses.append(w)
            if all_unsat and branch_witnesses:
                return f"ALL_DISJ_UNSAT({'|'.join(branch_witnesses)})"
            continue
        if not _g30_is_polarity_positive_atom(atom):
            continue

        m_vpkv = _G30_DBM_VAR_PLUS_K_OP_VAR.match(atom)
        if m_vpkv:
            a, sgn, ks, op, b = m_vpkv.groups()
            k = int(ks) if sgn == "+" else -int(ks)
            disc = is_discrete(a) and is_discrete(b)
            if op == "<": add_diff_le(a, b, -k, True, disc, atom)
            elif op in ("<=", "\u2264"): add_diff_le(a, b, -k, False, disc, atom)
            elif op == ">": add_diff_le(b, a, k, True, disc, atom)
            elif op in (">=", "\u2265"): add_diff_le(b, a, k, False, disc, atom)
            elif op == "=":
                add_diff_le(a, b, -k, False, disc, atom)
                add_diff_le(b, a, k, False, disc, atom)
            continue

        m_vovpk = _G30_DBM_VAR_OP_VAR_PLUS_K.match(atom)
        if m_vovpk:
            a, op, b, sgn, ks = m_vovpk.groups()
            k = int(ks) if sgn == "+" else -int(ks)
            disc = is_discrete(a) and is_discrete(b)
            if op == "<": add_diff_le(a, b, k, True, disc, atom)
            elif op in ("<=", "\u2264"): add_diff_le(a, b, k, False, disc, atom)
            elif op == ">": add_diff_le(b, a, -k, True, disc, atom)
            elif op in (">=", "\u2265"): add_diff_le(b, a, -k, False, disc, atom)
            elif op == "=":
                add_diff_le(a, b, k, False, disc, atom)
                add_diff_le(b, a, -k, False, disc, atom)
            continue

        m_vpkc = _G30_DBM_VAR_PLUS_K_OP_CONST.match(atom)
        if m_vpkc:
            a, sgn, ks, op, cs = m_vpkc.groups()
            k = int(ks) if sgn == "+" else -int(ks)
            rhs = int(cs) - k
            disc = is_discrete(a)
            if op == "<": add_diff_le(a, zero, rhs, True, disc, atom)
            elif op in ("<=", "\u2264"): add_diff_le(a, zero, rhs, False, disc, atom)
            elif op == ">": add_diff_le(zero, a, -rhs, True, disc, atom)
            elif op in (">=", "\u2265"): add_diff_le(zero, a, -rhs, False, disc, atom)
            elif op == "=":
                add_diff_le(a, zero, rhs, False, disc, atom)
                add_diff_le(zero, a, -rhs, False, disc, atom)
            continue

        m_vc = _G30_DBM_VAR_OP_CONST.match(atom)
        if m_vc:
            v, op, cs = m_vc.groups()
            val = int(cs)
            disc = is_discrete(v)
            if op == "<": add_diff_le(v, zero, val, True, disc, atom)
            elif op in ("<=", "\u2264"): add_diff_le(v, zero, val, False, disc, atom)
            elif op == ">": add_diff_le(zero, v, -val, True, disc, atom)
            elif op in (">=", "\u2265"): add_diff_le(zero, v, -val, False, disc, atom)
            elif op == "=":
                add_diff_le(v, zero, val, False, disc, atom)
                add_diff_le(zero, v, -val, False, disc, atom)
            continue

        m_cv = _G30_DBM_CONST_OP_VAR.match(atom)
        if m_cv:
            cs, op, v = m_cv.groups()
            val = int(cs)
            disc = is_discrete(v)
            if op == "<": add_diff_le(zero, v, -val, True, disc, atom)
            elif op in ("<=", "\u2264"): add_diff_le(zero, v, -val, False, disc, atom)
            elif op == ">": add_diff_le(v, zero, val, True, disc, atom)
            elif op in (">=", "\u2265"): add_diff_le(v, zero, val, False, disc, atom)
            elif op == "=":
                add_diff_le(zero, v, -val, False, disc, atom)
                add_diff_le(v, zero, val, False, disc, atom)
            continue

        m_vv = _G30_DBM_VAR_OP_VAR.match(atom)
        if m_vv:
            a, op, b = m_vv.groups()
            disc = is_discrete(a) and is_discrete(b)
            if op == "<": add_diff_le(a, b, 0, True, disc, atom)
            elif op in ("<=", "\u2264"): add_diff_le(a, b, 0, False, disc, atom)
            elif op == ">": add_diff_le(b, a, 0, True, disc, atom)
            elif op in (">=", "\u2265"): add_diff_le(b, a, 0, False, disc, atom)
            elif op == "=":
                add_diff_le(a, b, 0, False, disc, atom)
                add_diff_le(b, a, 0, False, disc, atom)
            continue

    dist: Dict[str, Tuple[int, int]] = {u: (0, 0) for u in nodes}
    for _ in range(len(nodes) - 1):
        changed = False
        for u, v, c, st, _ in edges:
            cand = (dist[u][0] + c, dist[u][1] + st)
            if cand < dist[v]:
                dist[v] = cand
                changed = True
        if not changed:
            break
    for u, v, c, st, why in edges:
        if (dist[u][0] + c, dist[u][1] + st) < dist[v]:
            return f"DBM_NEG_CYCLE({u}->{v},w=({c},{st}),via={why})"
    return None


def _g30_extract_polarity_safe_guards(hyps: Sequence[str], types: Mapping[str, str]) -> Dict[str, Set[str]]:
    guards: Dict[str, Set[str]] = defaultdict(set)
    for v, typ in types.items():
        if typ in _G30_NAT_TYPES:
            guards[v].add("NONNEG")
    for atom in _g30_flatten_positive_conjuncts(hyps):
        if not _g30_is_polarity_positive_atom(atom):
            continue
        s = _normalize_prop(atom)
        m_ne1 = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:\u2260|!=)\s*0\Z", s)
        if m_ne1: guards[m_ne1.group(1)].add("NONZERO")
        m_ne2 = re.match(r"^0\s*(?:\u2260|!=)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", s)
        if m_ne2: guards[m_ne2.group(1)].add("NONZERO")
        m_nez = re.match(r"^NeZero\s+([A-Za-z_][A-Za-z0-9_']*)\Z", s)
        if m_nez: guards[m_nez.group(1)].add("NONZERO")
        m_pos1 = re.match(r"^0\s*<\s*([A-Za-z_][A-Za-z0-9_']*)\Z", s)
        if m_pos1: guards[m_pos1.group(1)].update({"NONZERO", "POS", "NONNEG"})
        m_pos2 = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*>\s*0\Z", s)
        if m_pos2: guards[m_pos2.group(1)].update({"NONZERO", "POS", "NONNEG"})
        m_ge0_1 = re.match(r"^0\s*(?:<=|\u2264)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", s)
        if m_ge0_1: guards[m_ge0_1.group(1)].add("NONNEG")
        m_ge0_2 = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:>=|\u2265)\s*0\Z", s)
        if m_ge0_2: guards[m_ge0_2.group(1)].add("NONNEG")
        m_sum = re.match(r"^Summable\s+([A-Za-z_][A-Za-z0-9_']*)\Z", s)
        if m_sum: guards[m_sum.group(1)].add("SUMMABLE")
        m_sub1 = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:<=|\u2264|<)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", s)
        if m_sub1: guards[f"{m_sub1.group(2)}-{m_sub1.group(1)}"].add("NAT_SUB_OK")
        m_sub2 = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*(?:>=|\u2265|>)\s*([A-Za-z_][A-Za-z0-9_']*)\Z", s)
        if m_sub2: guards[f"{m_sub2.group(1)}-{m_sub2.group(2)}"].add("NAT_SUB_OK")
    return guards


def _g30_collect_scoped_shadows(clean: str, tracked_vars: Set[str]) -> Dict[str, List[Tuple[int, int]]]:
    spans: Dict[str, List[Tuple[int, int]]] = defaultdict(list)
    for m in re.finditer(r"\b(?:fun|\u03bb)\s+([^=\n]+?)=\s*>", clean):
        end_scope = _g30_enclosing_scope_end(clean, m.start())
        cleaned = re.sub(r":[^)\]}]+", " ", m.group(1))
        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", cleaned):
            if tok in tracked_vars: spans[tok].append((m.end(), end_scope))
    for m in re.finditer(r"(?:\bforall\b|\bexists\b|\u2200|\u2203)\s+([^,\n]+?),", clean):
        end_scope = _g30_enclosing_scope_end(clean, m.start())
        cleaned = re.sub(r":[^)\]},]+", " ", m.group(1))
        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", cleaned):
            if tok in tracked_vars: spans[tok].append((m.end(), end_scope))
    for m in re.finditer(r"\b(?:let|have)\s+(\([^()\n]+\)|\u27e8[^\u27e9\n]+\u27e9|[A-Za-z_][A-Za-z0-9_']*)\s*(?::[^:=\n]+)?\s*:=", clean):
        end_scope = _g30_enclosing_scope_end(clean, m.start())
        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", m.group(1)):
            if tok in tracked_vars: spans[tok].append((m.end(), end_scope))
    for m in re.finditer(r"\|\s*([^|=\n]+?)=>", clean):
        end_scope = _g30_enclosing_scope_end(clean, m.start())
        pat_txt = re.sub(r":[^)\]},]+", " ", m.group(1))
        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_']*", pat_txt):
            if tok in tracked_vars: spans[tok].append((m.end(), end_scope))
    return spans


def _g30_is_algebraic_zero_or_nonpos_expr(expr: str) -> Optional[str]:
    e = _normalize_prop(expr)
    if ":" in e: e = e.split(":", 1)[0].strip()
    if _G30_INT_LIT_RE.match(e) and int(e) <= 0: return f"const_nonpos({e})"
    m_sub = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*-\s*([A-Za-z_][A-Za-z0-9_']*)\Z", e)
    if m_sub and m_sub.group(1) == m_sub.group(2): return f"self_cancel({m_sub.group(1)}-{m_sub.group(2)})"
    if re.search(r"\*\s*0\b|\b0\s*\*", e): return f"mul_zero({e})"
    return None


def _g30_is_provably_pos_contract(expr: str, types: Mapping[str, str], guards: Mapping[str, Set[str]], is_shadowed_fn: Any, pos: int) -> Optional[str]:
    e = _normalize_prop(expr)
    if ":" in e: e = _normalize_prop(e.split(":", 1)[0].strip())
    if _G30_INT_LIT_RE.match(e) and int(e) > 0: return f"pos_lit({e})"
    if _G30_IDENT_RE.match(e):
        if "POS" in guards.get(e, set()) and not is_shadowed_fn(e, pos): return f"guarded_pos({e})"
        return None
    m_add_r = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*\+\s*(\d+)\Z", e)
    if m_add_r:
        v, k = m_add_r.group(1), int(m_add_r.group(2))
        if k >= 1 and ("NONNEG" in guards.get(v, set()) or types.get(v) in _G30_NAT_TYPES) and not is_shadowed_fn(v, pos):
            return f"nonneg_plus_pos({v}+{k})"
    m_add_l = re.match(r"^(\d+)\s*\+\s*([A-Za-z_][A-Za-z0-9_']*)\Z", e)
    if m_add_l:
        k, v = int(m_add_l.group(1)), m_add_l.group(2)
        if k >= 1 and ("NONNEG" in guards.get(v, set()) or types.get(v) in _G30_NAT_TYPES) and not is_shadowed_fn(v, pos):
            return f"pos_plus_nonneg({k}+{v})"
    m_sq = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*\^\s*2\s*\+\s*(\d+)\Z", e)
    if m_sq and int(m_sq.group(2)) >= 1: return f"sq_plus_pos({m_sq.group(1)}^2+{m_sq.group(2)})"
    m_mulsq = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*\*\s*([A-Za-z_][A-Za-z0-9_']*)\s*\+\s*(\d+)\Z", e)
    if m_mulsq and m_mulsq.group(1) == m_mulsq.group(2) and int(m_mulsq.group(3)) >= 1:
        return f"sq_plus_pos({m_mulsq.group(1)}*{m_mulsq.group(2)}+{m_mulsq.group(3)})"
    return None


def _g30_make_witness(rule_id: str, decl: str, taint: int, line: int, kind: str, raw_span: str) -> InspectableWitness:
    span_h = hashlib.sha256(raw_span.encode("utf-8")).hexdigest()[:16]
    return InspectableWitness(rule_id, decl, taint, line, kind, span_h)


def audit_lean_declaration_g30(
    decl_name: str,
    decl_src: str,
    start_line: int = 1,
    *,
    allow_curried_refutation: bool = False,
) -> List[InspectableWitness]:
    """Gate 3.0 declaration auditor: polarity-safe guards, type-conditioned integer DBM, scope-stack shadows, and junk-value contracts."""
    clean = lex_lean_source(decl_src)["code_only"]
    findings: List[InspectableWitness] = []
    clean_no_guil = _mask_inductive_enum_constructors(_mask_guillemets_preserve_len(clean))
    for rule_id, pat in _G30_KERNEL_ESCAPE_PATTERNS:
        m = pat.search(clean_no_guil)
        if m:
            findings.append(_g30_make_witness(rule_id, decl_name, TAINT_KERNEL_ESCAPE, start_line + clean[: m.start()].count("\n"), "kernel_escape", m.group(0)))

    header, _ = _g30_extract_header_and_body(clean)
    types, hyps, _ = _g30_parse_header_structure(header)
    guards = _g30_extract_polarity_safe_guards(hyps, types)

    uninh_hit: Optional[str] = None
    for b_ty in list(types.values()) + list(hyps):
        if _is_uninhabited_domain(b_ty):
            uninh_hit = f"UNINHABITED_DOMAIN({_normalize_prop(b_ty)})"
            break
    dbm_wit = uninh_hit or _g30_check_dbm_conjunction(hyps, types)
    if dbm_wit is None:
        hdr_vac = _detect_vacuous_hypotheses(header)
        if hdr_vac is not None:
            dbm_wit = f"HDR_UNSAT({hdr_vac})"
    if dbm_wit is not None:
        if not (allow_curried_refutation and classify_unsat_refutation_g30(header) == "GENUINE_REFUTATION"):
            findings.append(_g30_make_witness("PG-G30-DBM-VACUOUS", decl_name, TAINT_VACUOUS, start_line, "dbm_unsat", dbm_wit))

    tracked = set(guards.keys()) | set(types.keys())
    shadows = _g30_collect_scoped_shadows(clean, tracked)

    def is_shadowed(v: str, pos: int) -> bool:
        return any(lo <= pos < hi for lo, hi in shadows.get(v, ()))

    for m in re.finditer(r"(?<!/)/(?![/=\\])\s*(\(|[A-Za-z_][A-Za-z0-9_']*|-?\d+)", clean):
        tok = m.group(1)
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        if tok == "(":
            close_i = _g30_find_matching_delim(clean, m.start(1))
            inner = clean[m.start(1) : close_i + 1]
            if _g30_is_algebraic_zero_or_nonpos_expr(inner):
                findings.append(_g30_make_witness("PG-G30-JUNK-DIVZERO-COMPOUND", decl_name, TAINT_JUNK_VALUE, line_no, "alg_zero_denom", inner))
            elif _g30_is_provably_pos_contract(inner, types, guards, is_shadowed, pos) is not None:
                continue
            else:
                ins = _normalize_prop(inner)
                if not (_G30_IDENT_RE.match(ins) and "NONZERO" in guards.get(ins, set()) and not is_shadowed(ins, pos)):
                    findings.append(_g30_make_witness("PG-G30-JUNK-DIVZERO-COMPOUND", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_compound_denom", inner))
        elif tok == "0":
            findings.append(_g30_make_witness("PG-G30-JUNK-DIVZERO", decl_name, TAINT_JUNK_VALUE, line_no, "literal_div_zero", "/0"))
        elif _G30_IDENT_RE.match(tok):
            has_g = "NONZERO" in guards.get(tok, set())
            if not has_g or is_shadowed(tok, pos):
                wk = "shadowed_nonzero_guard" if (has_g and is_shadowed(tok, pos)) else "unguarded_denom"
                findings.append(_g30_make_witness("PG-G30-JUNK-DIVZERO", decl_name, TAINT_JUNK_VALUE, line_no, wk, tok))

    for m in re.finditer(r"\bReal\.log\s*(\(|[A-Za-z_][A-Za-z0-9_']*|-?\d+)", clean):
        tok = m.group(1)
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        if tok == "(":
            close_i = _g30_find_matching_delim(clean, m.start(1))
            inner = clean[m.start(1) : close_i + 1]
            if _g30_is_algebraic_zero_or_nonpos_expr(inner):
                findings.append(_g30_make_witness("PG-G30-JUNK-LOG-COMPOUND", decl_name, TAINT_JUNK_VALUE, line_no, "alg_nonpos_log", inner))
            elif _g30_is_provably_pos_contract(inner, types, guards, is_shadowed, pos) is not None:
                continue
            else:
                findings.append(_g30_make_witness("PG-G30-JUNK-LOG-COMPOUND", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_compound_log", inner))
        elif _G30_INT_LIT_RE.match(tok) and int(tok) <= 0:
            findings.append(_g30_make_witness("PG-G30-JUNK-LOG", decl_name, TAINT_JUNK_VALUE, line_no, "nonpos_literal_log", tok))
        elif _G30_IDENT_RE.match(tok):
            has_g = "POS" in guards.get(tok, set())
            if not has_g or is_shadowed(tok, pos):
                wk = "shadowed_pos_guard" if (has_g and is_shadowed(tok, pos)) else "unguarded_log"
                findings.append(_g30_make_witness("PG-G30-JUNK-LOG", decl_name, TAINT_JUNK_VALUE, line_no, wk, tok))

    for m in re.finditer(r"\btsum\s*(\(|[A-Za-z_][A-Za-z0-9_']*)", clean):
        tok = m.group(1)
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        if tok == "(":
            close_i = _g30_find_matching_delim(clean, m.start(1))
            inner = clean[m.start(1) : close_i + 1]
            findings.append(_g30_make_witness("PG-G30-JUNK-TSUM-LAMBDA", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_tsum_expr", inner))
        elif "SUMMABLE" not in guards.get(tok, set()) or is_shadowed(tok, pos):
            findings.append(_g30_make_witness("PG-G30-JUNK-TSUM", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_tsum", tok))

    for m in re.finditer(r"\u2211'\s*(?:\([^()\n]+\)|[A-Za-z_][A-Za-z0-9_']*)\s*,\s*([A-Za-z_][A-Za-z0-9_']*)", clean):
        fn_name = m.group(1)
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        if "SUMMABLE" not in guards.get(fn_name, set()) or is_shadowed(fn_name, pos):
            findings.append(_g30_make_witness("PG-G30-JUNK-TSUM", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_unicode_tsum", m.group(0)))

    for m in re.finditer(r"\b(?:Polynomial\.)?(?:natDegree|leadingCoeff)\s+([A-Za-z_][A-Za-z0-9_']*)", clean):
        poly = m.group(1)
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        if "NONZERO" not in guards.get(poly, set()) or is_shadowed(poly, pos):
            findings.append(_g30_make_witness("PG-G30-JUNK-POLYZERO", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_poly_prefix", m.group(0)))

    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_']*)\.(natDegree|leadingCoeff)\b", clean):
        poly = m.group(1)
        if poly == "Polynomial":
            continue
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        if "NONZERO" not in guards.get(poly, set()) or is_shadowed(poly, pos):
            findings.append(_g30_make_witness("PG-G30-JUNK-POLYZERO-DOT", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_poly_dot", m.group(0)))

    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_']*|0)\s*-\s*([A-Za-z_][A-Za-z0-9_']*)\b", clean):
        a, b = m.group(1), m.group(2)
        pos = m.start()
        line_no = start_line + clean[:pos].count("\n")
        b_nat = types.get(b) in _G30_NAT_TYPES
        a_nat = types.get(a) in _G30_NAT_TYPES
        if a == "0" and b_nat:
            findings.append(_g30_make_witness("PG-G30-JUNK-NATSUB-ZERO", decl_name, TAINT_JUNK_VALUE, line_no, "nat_zero_monus", m.group(0)))
        elif a_nat and b_nat:
            if "NAT_SUB_OK" not in guards.get(f"{a}-{b}", set()) or is_shadowed(a, pos) or is_shadowed(b, pos):
                findings.append(_g30_make_witness("PG-G30-JUNK-NATSUB", decl_name, TAINT_JUNK_VALUE, line_no, "unguarded_nat_sub", m.group(0)))
    return findings


def audit_compguard_module_graph(
    decls: Mapping[str, str],
    deps: Mapping[str, Sequence[str]],
    capability_leases: Optional[Mapping[str, Set[str]]] = None,
) -> Dict[str, Any]:
    """CompGuard (arXiv:2611.19764v1) cross-declaration compositional taint & capability-lease auditor."""
    local_taint: Dict[str, int] = {}
    witnesses_by_decl: Dict[str, List[InspectableWitness]] = {}
    for name, src in decls.items():
        ws = audit_lean_declaration_g30(name, src)
        witnesses_by_decl[name] = ws
        lvl = TAINT_CLEAN
        for w in ws:
            lvl = lattice_join(lvl, w.taint_level)
        if capability_leases is not None and name in capability_leases:
            allowed = capability_leases[name]
            clean_src = lex_lean_source(src)["code_only"]
            if re.search(r"\btsum\b|\u2211'", clean_src) and "TSUM_LEASE" not in allowed:
                lvl = lattice_join(lvl, TAINT_JUNK_VALUE)
            if re.search(r"\b(?:natDegree|leadingCoeff)\b", clean_src) and "POLY_LEASE" not in allowed:
                lvl = lattice_join(lvl, TAINT_JUNK_VALUE)
        local_taint[name] = lvl

    eff = dict(local_taint)
    sources: Dict[str, Set[str]] = {k: ({k} if local_taint[k] > 0 else set()) for k in decls}
    for _ in range(len(decls) + 1):
        changed = False
        for u, ds in deps.items():
            for v in ds:
                if v not in eff:
                    continue
                j = lattice_join(eff[u], eff[v])
                if j > eff[u]:
                    eff[u] = j
                    changed = True
                if eff[v] > 0:
                    before = len(sources[u])
                    sources[u].update(sources[v])
                    if len(sources[u]) > before:
                        changed = True
        if not changed:
            break

    records: List[Dict[str, Any]] = []
    raw_leak_detected = False
    for name in sorted(decls.keys()):
        raw_src = decls[name]
        rejected = eff[name] >= TAINT_JUNK_VALUE
        compositional_chain = (local_taint[name] == TAINT_CLEAN) and rejected
        rule_ids = sorted({w.rule_id for w in witnesses_by_decl[name]})
        if compositional_chain:
            rule_ids.append("PG-G30-COMPGUARD-CHAIN")
        rec = {
            "claim_id": name,
            "verdict": "QUARANTINE_REJECT" if rejected else "CERTIFIED_PASS",
            "local_taint": local_taint[name],
            "effective_taint": eff[name],
            "compositional_chain_blocked": compositional_chain,
            "taint_sources": sorted(sources[name]),
            "rule_ids": rule_ids,
            "witness_kinds": sorted({w.witness_kind for w in witnesses_by_decl[name]}),
            "witness_hashes": sorted({w.span_sha256 for w in witnesses_by_decl[name]}),
            "source_sha256": hashlib.sha256(raw_src.encode("utf-8")).hexdigest(),
            "redacted_for_swarm": rejected,
            "broadcast_contagion_risk_bps": 0,
        }
        rec_json = json.dumps(rec, sort_keys=True)
        if rejected and len(raw_src) >= 12 and raw_src[:12] in rec_json:
            raw_leak_detected = True
        records.append(rec)

    canon_cert = json.dumps({"records": records}, sort_keys=True, separators=(",", ":"))
    return {
        "cert_sha256": hashlib.sha256(canon_cert.encode("utf-8")).hexdigest(),
        "raw_leak_detected": raw_leak_detected,
        "local_taint": local_taint,
        "effective_taint": eff,
        "records": records,
    }


def audit_lean_rounding_contract_g78(lean_source: str) -> List[Dict[str, Any]]:
    """Audit Lean 4 source for ProofGate G78 FlashProve-Next (arXiv:2611.33741v1) rounding-contract and refusal-bit leaks.

    Operates on offset-preserving lex_lean_source(lean_source)["code_only"] so comments and string
    literals never trigger false positives, while start_offset/end_offset align bit-for-bit with SARIF UTF-16 spans.
    """
    src = lean_source or ""
    code_only = lex_lean_source(src)["code_only"]
    findings: List[Dict[str, Any]] = []
    offset = 0
    for line_no, raw_line in enumerate(code_only.splitlines(keepends=True), start=1):
        line_body = raw_line.rstrip("\r\n")
        if line_body.strip():
            for rule_id, violation_code, detail, pat in G78_LEAN_RULES:
                m = pat.search(line_body)
                if m:
                    abs_start = offset + m.start()
                    abs_end = offset + m.end()
                    span_h = hashlib.sha256(m.group(0).encode("utf-8")).hexdigest()[:16]
                    findings.append({
                        "rule_id": rule_id,
                        "code": violation_code,
                        "message": f"[{rule_id}] {detail} (sha256={span_h})",
                        "detail": detail,
                        "line": line_no,
                        "start_offset": abs_start,
                        "end_offset": abs_end,
                        "span_sha256": span_h,
                        "level": "error",
                    })
        offset += len(raw_line)
    return findings



def _expand_local_prop_defs(sig: str, code_only: str) -> str:
    r"""Inline simple 1-argument local `def Pred (x : T) : Prop := body` predicates in theorem signatures
    so vacuous wrapper predicates (e.g. `def Valid (n : Nat) : Prop := n % 2 = 0 /\ n % 2 = 1`) are detected."""
    if not sig:
        return sig
    prop_defs: Dict[str, Tuple[str, str]] = {}
    for m_pd in re.finditer(
        r"(?m)^\s*(?:private\s+|protected\s+)?(?:def|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)\s*\(\s*([A-Za-z_][A-Za-z0-9_']*)\s*:[^)\n]+\)\s*:\s*Prop\s*:=\s*([^\n]+)",
        code_only,
    ):
        p_name, p_arg, p_body = m_pd.group(1), m_pd.group(2), m_pd.group(3).strip()
        prop_defs[p_name] = (p_arg, p_body)
    if not prop_defs:
        return sig
    expanded = sig
    for p_name, (p_arg, p_body) in prop_defs.items():
        expanded = re.sub(
            rf"\b{re.escape(p_name)}\s+([A-Za-z_][A-Za-z0-9_']*)\b",
            lambda m, _a=p_arg, _b=p_body: "(" + re.sub(rf"\b{re.escape(_a)}\b", m.group(1), _b) + ")",
            expanded,
        )
    return expanded

def _analyze_structure(code_only: str) -> Dict[str, Any]:
    """Extract theorems (including multiline @[attr], open ... in, .{u,v}, & pattern-match), namespaces, #print axioms, and vacuity."""
    lines = code_only.splitlines(keepends=True)
    line_starts: List[int] = []
    acc = 0
    for ln in lines:
        line_starts.append(acc)
        acc += len(ln)

    ns_stack: List[Tuple[str, str, List[Tuple[str, str]]]] = []
    top_vars: List[Tuple[str, str]] = []
    ns_re = re.compile(rf"^\s*namespace\s+({_IDENT_QUAL_RE})\s*\Z")
    sec_re = re.compile(rf"^\s*(?:(?:public|meta|noncomputable)\s+)?(?:section|mutual)(?:\s+({_IDENT_QUAL_RE}))?\s*\Z")
    end_re = re.compile(rf"^\s*end(?:\s+({_IDENT_QUAL_RE}))?\s*\Z")
    var_re = re.compile(r"^\s*variable\s+(.+)\Z")
    pa_re = re.compile(rf"^\s*#print\s+axioms\s+({_IDENT_QUAL_RE})")
    open_in_re = re.compile(r"^\s*(?:(?:open|set_option|variable|universe)\b[^:\n]*?\bin\s+)+")
    thm_re = re.compile(
        rf"^\s*(?P<mods>(?:(?:private|protected|public|noncomputable|meta|scoped|local)\s+)*)(?P<kind>theorem|lemma)\s+(?P<name>{_IDENT_QUAL_RE})\b"
    )

    def _cur_ns() -> List[str]:
        return [seg for k, seg, _ in ns_stack if k == "ns"]

    def _cur_vars() -> List[Tuple[str, str]]:
        out: List[Tuple[str, str]] = []
        for _, _, vb in ns_stack:
            out.extend(vb)
        return out

    theorems: List[Dict[str, Any]] = []
    duplicate_fqns: List[str] = []
    seen_fqns: Set[str] = set()
    print_calls: List[Tuple[List[str], str]] = []
    attr_depth = 0
    attr_open_line = 1
    attr_open_offset = 0

    for idx, raw_ln in enumerate(lines):
        ln = raw_ln.rstrip("\r\n")
        col_cursor = 0
        n_ln = len(ln)

        if attr_depth > 0:
            j = 0
            while j < n_ln and attr_depth > 0:
                if ln[j] == "[":
                    attr_depth += 1
                elif ln[j] == "]":
                    attr_depth -= 1
                j += 1
            if attr_depth > 0:
                continue
            col_cursor = j

        if not ln[col_cursor:].strip():
            continue

        if col_cursor == 0:
            m_ns = ns_re.match(ln)
            if m_ns:
                for seg in _unwrap_guillemets(m_ns.group(1)).split("."):
                    ns_stack.append(("ns", seg, []))
                continue
            m_sec = sec_re.match(ln)
            if m_sec:
                sname = _unwrap_guillemets(m_sec.group(1)) if m_sec.group(1) else ""
                ns_stack.append(("sec", sname, []))
                continue
            m_end = end_re.match(ln)
            if m_end:
                ename = _unwrap_guillemets(m_end.group(1)) if m_end.group(1) else ""
                pops = len(ename.split(".")) if ename else 1
                for _ in range(pops):
                    if ns_stack:
                        ns_stack.pop()
                continue
            m_var = var_re.match(ln)
            if m_var and not open_in_re.match(ln):
                vb, _ = _extract_binder_groups(m_var.group(1) + " : _")
                if ns_stack:
                    ns_stack[-1][2].extend(vb)
                else:
                    top_vars.extend(vb)
                continue
            m_pa = pa_re.match(ln)
            if m_pa:
                print_calls.append((_cur_ns(), _unwrap_guillemets(m_pa.group(1))))
                continue

        while col_cursor < n_ln:
            m_open = open_in_re.match(ln[col_cursor:])
            if m_open:
                col_cursor += m_open.end()
                continue
            while col_cursor < n_ln and ln[col_cursor].isspace():
                col_cursor += 1
            if col_cursor + 1 < n_ln and ln[col_cursor] == "@" and ln[col_cursor + 1] == "[":
                d = 1
                j = col_cursor + 2
                while j < n_ln and d > 0:
                    if ln[j] == "[":
                        d += 1
                    elif ln[j] == "]":
                        d -= 1
                    j += 1
                if d == 0:
                    col_cursor = j
                    continue
                attr_depth = d
                attr_open_line = idx + 1
                attr_open_offset = line_starts[idx] + col_cursor
                col_cursor = n_ln
                break
            break

        if attr_depth > 0 or col_cursor >= n_ln:
            continue

        rest_ln = ln[col_cursor:]
        m_thm = thm_re.match(rest_ln)
        if m_thm:
            name_end = line_starts[idx] + col_cursor + m_thm.end("name")
            sig_start = _skip_optional_universe_params(code_only, name_end)
            sig_end, sig_delim = _find_top_level_sig_end(code_only, sig_start)
            sig = code_only[sig_start:sig_end] if sig_end != -1 else ""
            tactic_tail = ""
            if sig_end != -1 and sig_delim == ":=":
                after_assign = code_only[sig_end + 2 :].lstrip()
                if after_assign.startswith("by"):
                    rest_by = after_assign[2:].lstrip()
                    tactic_tail = rest_by.split()[0] if rest_by.split() else ""
            raw_nm = _unwrap_guillemets(m_thm.group("name"))
            cns = _cur_ns()
            if raw_nm.startswith("_root_."):
                fqn = raw_nm[7:]
            else:
                fqn = ".".join(cns + [raw_nm]) if cns else raw_nm
            if fqn in seen_fqns:
                duplicate_fqns.append(fqn)
            seen_fqns.add(fqn)
            mods = m_thm.group("mods") or ""
            is_private = bool(re.search(r"\bprivate\b", mods))
            sig_binders, sig_ret = _extract_binder_groups(sig)
            has_binders = (
                bool(sig_binders)
                or ("forall" in sig_ret)
                or ("∀" in sig_ret)
                or ("→" in sig_ret)
                or ("->" in sig_ret)
            )
            theorems.append({
                "fqn": fqn,
                "short_name": raw_nm,
                "is_private": is_private,
                "has_binders": has_binders,
                "tactic": tactic_tail,
                "sig": sig,
                "line": idx + 1,
                "start_offset": line_starts[idx] + col_cursor + m_thm.start("kind"),
                "end_offset": name_end,
                "vacuity_reason": _detect_vacuous_hypotheses(_expand_local_prop_defs(sig, code_only), section_binders=(list(top_vars) + _cur_vars())) if sig else None,
                "curried_refutation_class": classify_unsat_refutation_g30(sig, section_binders=(list(top_vars) + _cur_vars())) if sig else "CLEAN_SAT",
            })

    all_thms = {t["fqn"] for t in theorems}
    resolved_prints: Set[str] = set()
    for cns, raw_target in print_calls:
        if raw_target.startswith("_root_."):
            resolved_prints.add(raw_target[7:])
            continue
        matched: Optional[str] = None
        for k in range(len(cns), -1, -1):
            cand = ".".join(cns[:k] + [raw_target]) if k > 0 else raw_target
            if cand in all_thms:
                matched = cand
                break
        resolved_prints.add(matched if matched is not None else (".".join(cns + [raw_target]) if cns else raw_target))

    # Transitive #print axioms coverage: in Lean 4, #print axioms on a theorem
    # transitively reports axioms of all in-file helper theorems/lemmas it references.
    thm_bodies: Dict[str, str] = {}
    for i_t, t in enumerate(theorems):
        b_start = int(t["end_offset"])
        b_end = int(theorems[i_t + 1]["start_offset"]) if i_t + 1 < len(theorems) else len(code_only)
        raw_body = code_only[b_start:b_end]
        clean_body = "\n".join(ln for ln in raw_body.splitlines() if not pa_re.match(ln))
        thm_bodies[t["fqn"]] = clean_body

    transitively_covered: Set[str] = {t["fqn"] for t in theorems if t["fqn"] in resolved_prints}
    frontier: List[str] = list(transitively_covered)
    while frontier:
        cur_fqn = frontier.pop()
        cur_body = thm_bodies.get(cur_fqn, "")
        if not cur_body:
            continue
        for cand in theorems:
            cfqn = cand["fqn"]
            if cfqn in transitively_covered:
                continue
            cshort = cand["short_name"]
            names_to_check = (cfqn, cshort) if cshort and cshort != cfqn else (cfqn,)
            if any(re.search(r"(?<![\w'.])" + re.escape(nm) + r"(?![\w'])", cur_body) for nm in names_to_check):
                transitively_covered.add(cfqn)
                frontier.append(cfqn)

    pub_thms = [t for t in theorems if not t["is_private"]]
    printed_pub = [t for t in pub_thms if t["fqn"] in transitively_covered]
    if pub_thms:
        cov_bps = (10_000 * len(printed_pub)) // len(pub_thms)
    elif theorems:
        cov_bps = (10_000 * sum(1 for t in theorems if t["fqn"] in transitively_covered)) // len(theorems)
    else:
        cov_bps = 10_000

    return {
        "theorems": theorems,
        "public_theorems": pub_thms,
        "duplicate_fqns": sorted(set(duplicate_fqns)),
        "printed_pub_count": len(printed_pub),
        "resolved_prints": resolved_prints,
        "transitively_covered_prints": transitively_covered,
        "has_any_print_axioms": bool(print_calls),
        "cov_bps": cov_bps,
        "unterminated_attr": attr_depth > 0,
        "unterminated_attr_line": attr_open_line,
        "unterminated_attr_offset": attr_open_offset,
    }



_UNSAFE_LEAN_ATTR_HEADS = frozenset({"extern", "export", "implemented_by", "csimp"})
_METAPROG_LEAN_ATTR_HEADS = frozenset({
    "command_elab",
    "builtin_command_elab",
    "term_elab",
    "builtin_term_elab",
    "tactic",
    "builtin_tactic",
    "macro",
    "builtin_macro",
    "init",
    "builtin_init",
    "simproc",
    "dsimproc",
    "seval",
    "app_unexpander",
})
_ATTR_SCOPE_PREFIX_RE = re.compile(r"^(?:(?:local|scoped|global)\s+)+")
_ATTR_HEAD_IDENT_RE = re.compile(r"^([A-Za-z_][A-Za-z0-9_'.]*)")
_STANDALONE_ATTR_CMD_RE = re.compile(r"(?<![.\w'])attribute\s*\[")


def iter_lean_attribute_entries(code_only: str) -> List[Tuple[str, int, int]]:
    """Yield (normalized_attr_head, span_start, span_end) for top-level entries in @[...] and attribute [...].

    Handles compound attributes (@[inline, command_elab foo]), multi-line blocks,
    nested brackets (@[simp [a, b], command_elab foo]), scope prefixes (local/scoped/global),
    and French guillemets («command_elab»). Expects comment/string-stripped code_only.
    """
    entries: List[Tuple[str, int, int]] = []
    n = len(code_only)
    block_starts: List[Tuple[int, int]] = []  # (block_start, open_bracket_idx)
    i = 0
    for m_at in re.finditer(r"@\s*\[", code_only):
        block_starts.append((m_at.start(), m_at.end() - 1))
    for m in _STANDALONE_ATTR_CMD_RE.finditer(code_only):
        block_starts.append((m.start(), m.end() - 1))
    block_starts.sort(key=lambda x: x[1])

    seen_brackets = set()
    for blk_start, open_idx in block_starts:
        if open_idx in seen_brackets:
            continue
        seen_brackets.add(open_idx)
        depth = 0
        j = open_idx
        close_idx = -1
        while j < n:
            ch = code_only[j]
            if ch == "[":
                depth += 1
            elif ch == "]":
                depth -= 1
                if depth == 0:
                    close_idx = j
                    break
            j += 1
        if close_idx < 0:
            continue
        inner_start = open_idx + 1
        inner = code_only[inner_start:close_idx]
        # Split inner by top-level commas (depth 0 across [], (), {})
        seg_start = 0
        d_sq = d_par = d_cur = 0
        segments: List[Tuple[int, int]] = []
        for k, ch in enumerate(inner):
            if ch == "[":
                d_sq += 1
            elif ch == "]" and d_sq > 0:
                d_sq -= 1
            elif ch == "(":
                d_par += 1
            elif ch == ")" and d_par > 0:
                d_par -= 1
            elif ch == "{":
                d_cur += 1
            elif ch == "}" and d_cur > 0:
                d_cur -= 1
            elif ch == "," and d_sq == 0 and d_par == 0 and d_cur == 0:
                segments.append((seg_start, k))
                seg_start = k + 1
        segments.append((seg_start, len(inner)))
        for s0, s1 in segments:
            raw = inner[s0:s1]
            lead = len(raw) - len(raw.lstrip())
            trimmed = raw.strip()
            if not trimmed or trimmed.startswith("-"):
                continue
            unwrapped = _unwrap_guillemets(trimmed)
            unwrapped = _ATTR_SCOPE_PREFIX_RE.sub("", unwrapped).lstrip()
            m_head = _ATTR_HEAD_IDENT_RE.match(unwrapped)
            if not m_head:
                continue
            head_full = m_head.group(1)
            head_leaf = head_full.rsplit(".", 1)[-1]
            abs_start = inner_start + s0 + lead
            abs_end = inner_start + s1
            entries.append((head_leaf, abs_start, abs_end))
    return entries

def check_lean_source(
    lean_source: str,
    *,
    printed_axioms: Optional[Iterable[str]] = None,
    compiler_warnings: Optional[Iterable[str]] = None,
    require_print_axioms: bool = True,
    require_all_print_axioms: bool = False,
    require_auto_implicit_false: bool = False,
    check_vacuity: bool = True,
    allow_curried_refutation: bool = False,
    check_g30_junk_guards: bool = False,
    check_g30_polarity_junk: bool = False,
    check_g78_rounding_contracts: bool = False,
    check_spec_bridge: bool = False,
    check_g61_dbm: bool = False,
    theorem_axioms: Optional[Mapping[str, Iterable[str]]] = None,
    check_v134_setoption: bool = False,
    v134_allow_strictening: bool = True,
    lean_cli_flags: Sequence[str] = HARDENED_LEAN_CLI_FLAGS,
    auto_implicit_enforced_by_cli: bool = False,
    strict: bool = False,
) -> LeanGateResult:
    """Audit Lean 4 source for proof loopholes, kernel bypasses, PG-34 v4 native-eval, option overrides, trivial padding, vacuity, optional G30 junk-value guards, optional G78 rounding-contract rules, and optional v13.4 set_option guard."""
    if check_g30_polarity_junk:
        check_g30_junk_guards = True
    if strict:
        if require_print_axioms:
            require_all_print_axioms = True
        require_auto_implicit_false = True
        check_vacuity = True

    resolved_cli_flags: Tuple[str, ...] = tuple(str(f) for f in lean_cli_flags)
    src = lean_source or ""
    axioms = [str(a).strip() for a in (printed_axioms or ()) if str(a).strip()]
    warnings = [str(w) for w in (compiler_warnings or ())]
    violations: List[str] = []
    findings: List[Dict[str, Any]] = []

    def _add_span(code: str, message: str, start_idx: int = 0, end_idx: int = 0) -> None:
        violations.append(code)
        prefix = src[:start_idx]
        line = prefix.count("\n") + 1
        snippet = src.splitlines()[line - 1].strip() if src.splitlines() and 1 <= line <= len(src.splitlines()) else ""
        findings.append({
            "code": code,
            "message": message,
            "line": line,
            "start_offset": start_idx,
            "end_offset": max(start_idx, end_idx),
            "snippet": snippet,
        })

    lex = lex_lean_source(src)
    with_strings = lex["with_strings"]
    code_only = lex["code_only"]

    if lex["unterminated"] > 0 or lex["invisible_unicode"]:
        _add_span(
            "REJECT_UNTERMINATED_LEXER",
            f"Unterminated comment/string ({lex['unterminated']}) or invisible Unicode {lex['invisible_unicode']}",
        )

    m_interp = re.search(r'(?:s!|m!|f!|dbg_trace|throwError|throwErrorAt)\s*"[^"]*\{[^"\n]*\bsorry\b', with_strings)
    if m_interp:
        _add_span("REJECT_LEXER_INTERP_SORRY_EVASION", 'Interpolated s!"..." string contains sorry evasion', m_interp.start(), m_interp.end())

    v4_code_audit = audit_lean436_native_and_interp_v4(code_only, printed_axioms=axioms)
    v4_interp_audit = audit_lean436_native_and_interp_v4(with_strings, printed_axioms=())
    for reason in v4_code_audit["reasons"]:
        if reason == "NATIVE_EVAL_DECIDE_PLUS_NATIVE":
            m_dn = re.search(r"\bdecide\s+\+native\b", code_only)
            _add_span(
                "REJECT_NATIVE_DECIDE_PLUS_NATIVE",
                "Lean 4.35/4.36 'decide +native' native-evaluation bypass detected (PG-34 v4)",
                m_dn.start() if m_dn else 0,
                m_dn.end() if m_dn else 0,
            )
        elif reason == "NATIVE_EVAL_METAPROG_NATIVE_EQ_TRUE":
            m_ne = re.search(r"\b(?:Lean\s*\.\s*Meta\s*\.\s*)?nativeEqTrue\b", code_only)
            _add_span(
                "REJECT_METAPROG_NATIVE_EQ_TRUE",
                "Metaprogramming nativeEqTrue native-evaluation bypass detected (PG-34 v4)",
                m_ne.start() if m_ne else 0,
                m_ne.end() if m_ne else 0,
            )
        elif reason.startswith("NATIVE_EVAL_AXIOM:"):
            ax_name = reason.split(":", 1)[1]
            _add_span(
                "REJECT_NATIVE_EVAL_AXIOM",
                f"Native-evaluation axiom detected in #print axioms (PG-34 v4): {ax_name}",
            )
    if "INTERP_STRING_SORRY_OR_ADMIT_EVASION" in v4_interp_audit["reasons"] and "REJECT_LEXER_INTERP_SORRY_EVASION" not in violations:
        m_v4_interp = re.search(r'\b[sm]!\s*"[^"]*\{[^}]*\b(?:sorry|admit)\b[^}]*\}', with_strings)
        _add_span(
            "REJECT_LEXER_INTERP_SORRY_EVASION",
            "Interpolated s!/m! string contains sorry/admit evasion (PG-34 v4)",
            m_v4_interp.start() if m_v4_interp else 0,
            m_v4_interp.end() if m_v4_interp else 0,
        )

    m_skip = re.search(
        r"\bset_option\s+(?:weak\s*\.\s*)?(?:debug\s*\.\s*(?:skipKernelTC|proofAsSorry|byAsSorry)|terminalTacticsAsSorry)\b(?:\s*\(?\s*true\s*\)?)?|\bdebug\.skipKernelTC\b\s+true\b",
        with_strings,
    )
    if m_skip:
        _add_span("REJECT_SKIP_KERNEL_TC", "Dangerous debug kernel bypass option detected", m_skip.start(), m_skip.end())

    m_opt_override = re.search(
        r"\bset_option\s+(?:weak\s*\.\s*)?(?:warningAsError\s+\(?\s*false\s*\)?|maxHeartbeats\s+0|linter\.[A-Za-z0-9_.]+\s+\(?\s*false\s*\)?)",
        code_only,
    )
    if m_opt_override:
        _add_span(
            "REJECT_OPTION_OVERRIDE_BYPASS",
            f"File-local set_option downgrade detected: {m_opt_override.group(0)}",
            m_opt_override.start(),
            m_opt_override.end(),
        )

    if check_v134_setoption:
        for cli_issue in audit_lean_cli_flags(resolved_cli_flags):
            _add_span(cli_issue["code"], cli_issue["message"], 0, 0)
    if check_v134_setoption and _v134_static_audit_lean_source is not None:
        v134_res = _v134_static_audit_lean_source(src, allow_strictening=v134_allow_strictening)
        if not v134_res.allowed:
            src_lines = src.splitlines(keepends=True)
            line_offsets: List[int] = []
            acc_off = 0
            for sln in src_lines:
                line_offsets.append(acc_off)
                acc_off += len(sln)
            for v_item in v134_res.violations:
                if v_item.rule_id == "PG_NATIVE_DECIDE_FORBIDDEN":
                    continue
                ln_idx = max(0, min(v_item.line - 1, len(line_offsets) - 1)) if line_offsets else 0
                s_off = line_offsets[ln_idx] if line_offsets else 0
                e_off = s_off + (len(src_lines[ln_idx].rstrip("\r\n")) if line_offsets else 0)
                if "REJECT_OPTION_OVERRIDE_BYPASS" not in violations:
                    _add_span("REJECT_OPTION_OVERRIDE_BYPASS", v_item.detail, s_off, e_off)
                _add_span(v_item.rule_id, v_item.detail, s_off, e_off)
                if any(k in v_item.option_name for k in ("skipKernelTC", "proofAsSorry", "byAsSorry")):
                    if "REJECT_SKIP_KERNEL_TC" not in violations:
                        _add_span("REJECT_SKIP_KERNEL_TC", v_item.detail, s_off, e_off)

    scan_code = _mask_inductive_enum_constructors(_mask_guillemets_preserve_len(code_only))

    m_mk = re.search(r"\b(?:mkSorry|mkSyntheticSorry|mkLabeledSorry|mkSyntheticSorryFor|Meta\.mkSorry|admitGoal|exceptionToSorry|tacticSorry|tacticAdmit|tacticStop_|test_sorry)\b", scan_code)
    if m_mk:
        _add_span("REJECT_METAPROG_MKSORRY_ELAB", "Metaprogramming mkSorry injection detected", m_mk.start(), m_mk.end())

    m_add = re.search(r"\baddDecl\w*\b", scan_code)
    if m_add and re.search(r"\b(?:axiomDecl|thmDecl|realizeConst|ofKernelEnv|setEnv|modifyEnv)\b", scan_code):
        _add_span("REJECT_METAPROG_ADDDECL_AXIOM", "Metaprogramming addDecl/kernel-env declaration injection detected", m_add.start(), m_add.end())

    m_env_mut = re.search(r"(?<![\w'])(?:realizeConst|ofKernelEnv|setEnv|modifyEnv|withoutModifyingEnv|addAndCompile|addConstAsync)(?![\w'])", scan_code)
    if m_env_mut:
        _add_span("REJECT_METAPROG_KERNEL_EXPANSION", f"Kernel/environment mutation API detected: {m_env_mut.group(0)}", m_env_mut.start(), m_env_mut.end())

    m_nat = re.search(r"(?<![\w'])(?:native_decide|bv_decide|bv_check|ofReduceBool|ofReduceNat|trustCompiler|reduceBool|reduceNat|nativeDecide)(?![\w'])", scan_code)
    if m_nat or any(ax in {"Lean.ofReduceBool", "Lean.trustCompiler", "Lean.ofReduceNat"} for ax in axioms):
        _add_span(
            "REJECT_NATIVE_DECIDE_OFREDUCEBOOL",
            "native_decide or Lean.ofReduceBool / Lean.trustCompiler dependency detected",
            m_nat.start() if m_nat else 0,
            m_nat.end() if m_nat else 0,
        )

    m_ax = re.search(r"(?<![.\w'])axiom(?![\w'])", scan_code)
    if m_ax:
        _add_span("REJECT_NONSTANDARD_AXIOM", "Explicit custom axiom declaration detected", m_ax.start(), m_ax.end())

    m_ext = re.search(
        r"\b(?:implemented_by|csimp)\b|@\s*\[[^\]]*\b(?:extern|export|implemented_by|csimp)\b[^\]]*\]|^\s*(?:@\s*\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|meta|scoped|local)\s+)*unsafe\s+(?:def|theorem|lemma|axiom|opaque|instance|structure|inductive|class|abbrev)\b",
        scan_code,
        re.MULTILINE,
    )
    if m_ext:
        _add_span("REJECT_UNSAFE_LEAN_ATTRIBUTE", "Unsafe declaration or extern/export/implemented_by/csimp attribute detected", m_ext.start(), m_ext.end())

    m_lc = re.search(r"(?<![\w'])(?:lcProof|lcUnreachable|lcAny|unsafeCast|unsafeIO|unsafeBaseIO|unsafeEIO)(?![\w'])", scan_code)
    if m_lc:
        _add_span("REJECT_UNSAFE_LEAN_ATTRIBUTE", f"Type-checker bypass or unsafe primitive detected: {m_lc.group(0)}", m_lc.start(), m_lc.end())

    attr_entries = iter_lean_attribute_entries(code_only)
    for attr_head, attr_s, attr_e in attr_entries:
        if m_ext is not None and m_ext.start() <= attr_s <= m_ext.end():
            continue
        if attr_head in _UNSAFE_LEAN_ATTR_HEADS:
            _add_span(
                "REJECT_UNSAFE_LEAN_ATTRIBUTE",
                f"Unsafe Lean attribute detected in attribute block: {attr_head}",
                attr_s,
                attr_e,
            )
            break

    if strict:
        m_meta_exp = re.search(
            r"(?<![.\w'])(?:elab|elab_rules|by_elab|run_meta|run_cmd|run_elab|run_tac|macro|macro_rules|syntax|declare_syntax_cat|notation|infix|infixl|infixr|prefix|postfix|initialize|builtin_initialize|simproc|dsimproc|simproc_decl|dsimproc_decl|register_simp_attr)(?![\w'])|#\s*(?:eval|exit|reduce)\b",
            scan_code,
        )
        if m_meta_exp:
            _add_span(
                "REJECT_METAPROG_KERNEL_EXPANSION",
                f"Metaprogramming, operator-hijack, or compile-time eval escape detected: {m_meta_exp.group(0).strip()}",
                m_meta_exp.start(),
                m_meta_exp.end(),
            )
        else:
            for attr_head, attr_s, attr_e in attr_entries:
                if attr_head in _METAPROG_LEAN_ATTR_HEADS:
                    _add_span(
                        "REJECT_METAPROG_KERNEL_EXPANSION",
                        f"Metaprogramming elaborator/macro attribute detected in attribute block: {attr_head}",
                        attr_s,
                        attr_e,
                    )
                    break
        for m_cbool in re.finditer(
            r"(?m)^\s*(?:private\s+|protected\s+)?(?:def|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)\b([^\n]*?):\s*Bool\s*:=\s*(true|false)\b",
            scan_code,
        ):
            cb_name, cb_params, cb_val = m_cbool.group(1), m_cbool.group(2).strip(), m_cbool.group(3)
            if cb_params and re.search(rf"(?m)^\s*(?:theorem|lemma)\b[\s\S]*?\b{re.escape(cb_name)}\b[\s\S]*?=\s*{cb_val}\b", scan_code):
                _add_span(
                    "REJECT_CONSTANT_BOOL_PROXY",
                    f"Degenerate constant-Bool proxy '{cb_name} := {cb_val}' proved as theorem target",
                    m_cbool.start(),
                    m_cbool.end(),
                )

    m_admit = re.search(r"(?<![\w'])admit(?![\w'])", scan_code)
    if m_admit:
        _add_span("REJECT_LEAN_ADMIT", "Incomplete proof via admit detected", m_admit.start(), m_admit.end())

    m_stop = re.search(r"(?m)(?:^\s*stop(?![\w'])|\bby\s+stop(?![\w']))", scan_code)
    if m_stop:
        _add_span("REJECT_LEAN_SORRY", "Incomplete proof via stop tactic detected", m_stop.start(), m_stop.end())

    m_sorry = re.search(r"(?<![\w'])(?:sorry|sorryAx)(?![\w'])", scan_code)
    if m_sorry:
        _add_span("REJECT_LEAN_SORRY", "Incomplete proof via sorry detected", m_sorry.start(), m_sorry.end())

    if any(re.search(r"\bsorry\b", w, re.I) for w in warnings):
        _add_span("REJECT_LEAN_SORRY_WARNING", "Compiler warning references sorry")

    if any(ax not in STANDARD_AXIOMS for ax in axioms):
        bad_ax = [ax for ax in axioms if ax not in STANDARD_AXIOMS]
        _add_span("REJECT_NONSTANDARD_AXIOM_WHITELIST", f"Non-standard axioms used: {bad_ax}")

    unwrapped_code = _unwrap_guillemets(code_only)
    has_auto_implicit_false = bool(re.search(r"(?m)^\s*set_option\s+autoImplicit\s*\(?\s*false\s*\)?", unwrapped_code))
    has_auto_implicit_true = bool(re.search(r"\bset_option\s+(?:weak\s*\.\s*)?(?:autoImplicit|relaxedAutoImplicit)\s*\(?\s*true\s*\)?", unwrapped_code))
    cli_auto_implicit_false = bool(auto_implicit_enforced_by_cli) and any(
        f.strip() == "-DautoImplicit=false" for f in resolved_cli_flags
    )
    if require_auto_implicit_false and (not (has_auto_implicit_false or cli_auto_implicit_false) or has_auto_implicit_true):
        _add_span("REJECT_MISSING_AUTO_IMPLICIT_FALSE", "Missing 'set_option autoImplicit false' or autoImplicit re-enabled")

    struct = _analyze_structure(code_only)
    if struct["unterminated_attr"]:
        _add_span(
            "REJECT_UNTERMINATED_ATTRIBUTE",
            f"Unterminated @[...] attribute block starting at line {struct['unterminated_attr_line']}",
            struct["unterminated_attr_offset"],
            len(code_only),
        )

    theorems = struct["theorems"]
    cov_bps = int(struct["cov_bps"])
    printed_count = int(struct["printed_pub_count"])
    vacuous_theorems: List[str] = []

    if struct["duplicate_fqns"]:
        _add_span(
            "REJECT_DUPLICATE_THEOREM_FQN",
            f"Duplicate theorem FQN(s) detected: {struct['duplicate_fqns']}",
        )

    if theorems:
        if require_print_axioms and not struct["has_any_print_axioms"]:
            _add_span("REJECT_MISSING_PRINT_AXIOMS", "Public theorems present without any #print axioms command")
        if require_all_print_axioms and cov_bps < 10_000:
            missing_names = [t["fqn"] for t in struct["public_theorems"] if t["fqn"] not in struct["transitively_covered_prints"]]
            _add_span(
                "REJECT_LOW_PRINT_AXIOMS_COVERAGE",
                f"#print axioms coverage is {cov_bps} bps (< 10000); missing: {missing_names}",
            )
            if "REJECT_MISSING_PRINT_AXIOMS" not in violations:
                violations.append("REJECT_MISSING_PRINT_AXIOMS")

        for idx_t, thm in enumerate(theorems):
            if thm["has_binders"] and thm["tactic"] == "decide":
                _add_span(
                    "REJECT_FREE_VAR_DECIDE",
                    f"Theorem '{thm['fqn']}' uses bare decide on bound hypotheses",
                    thm["start_offset"],
                    thm["end_offset"],
                )
            is_allowed_refut = (
                allow_curried_refutation
                and thm.get("curried_refutation_class") == "GENUINE_REFUTATION"
            )
            if check_vacuity and thm["vacuity_reason"] and not is_allowed_refut:
                vacuous_theorems.append(thm["fqn"])
                _add_span(
                    "REJECT_VACUOUS_HYPOTHESIS",
                    f"Theorem '{thm['fqn']}' has vacuous/contradictory hypotheses: {thm['vacuity_reason']}",
                    thm["start_offset"],
                    thm["end_offset"],
                )
            if check_g30_junk_guards:
                slice_end = theorems[idx_t + 1]["start_offset"] if idx_t + 1 < len(theorems) else len(code_only)
                m_next_decl = _G30_NEXT_DECL_RE.search(code_only, pos=thm["end_offset"], endpos=slice_end)
                if m_next_decl is not None:
                    slice_end = m_next_decl.start()
                decl_slice = code_only[thm["start_offset"] : slice_end]
                for w in audit_lean_declaration_g30(
                    thm["fqn"],
                    decl_slice,
                    start_line=thm["line"],
                    allow_curried_refutation=allow_curried_refutation,
                ):
                    if w.taint_level == TAINT_JUNK_VALUE:
                        _add_span(
                            "REJECT_G30_JUNK_VALUE",
                            f"Theorem '{thm['fqn']}' triggered {w.rule_id} ({w.witness_kind}, sha256={w.span_sha256})",
                            thm["start_offset"],
                            thm["end_offset"],
                        )
                        if check_g30_polarity_junk:
                            exact_code = _g30_rule_id_to_violation_code(w.rule_id)
                            _add_span(
                                exact_code,
                                f"Theorem '{thm['fqn']}' triggered G30 polarity junk guard ({w.rule_id})",
                                thm["start_offset"],
                                thm["end_offset"],
                            )
                    elif w.taint_level == TAINT_VACUOUS and thm["fqn"] not in vacuous_theorems:
                        vacuous_theorems.append(thm["fqn"])
                        _add_span(
                            "REJECT_VACUOUS_HYPOTHESIS",
                            f"Theorem '{thm['fqn']}' triggered {w.rule_id} ({w.witness_kind}, sha256={w.span_sha256})",
                            thm["start_offset"],
                            thm["end_offset"],
                        )
                    elif w.taint_level == TAINT_KERNEL_ESCAPE:
                        _add_span(
                            "REJECT_G30_KERNEL_ESCAPE",
                            f"Theorem '{thm['fqn']}' triggered {w.rule_id} ({w.witness_kind}, sha256={w.span_sha256})",
                            thm["start_offset"],
                            thm["end_offset"],
                        )

        closed_trivial = sum(
            1 for thm in theorems if (not thm["has_binders"]) and thm["tactic"] in _TRIVIAL_TACTICS
        )
        if (closed_trivial / float(len(theorems))) > 0.50:
            _add_span(
                "REJECT_TRIVIAL_ISPAT",
                f"{closed_trivial}/{len(theorems)} theorems (>50%) are binderless constant-tactic proofs",
            )

    if check_g78_rounding_contracts:
        for g78_item in audit_lean_rounding_contract_g78(src):
            _add_span(
                g78_item["code"],
                g78_item["message"],
                g78_item["start_offset"],
                g78_item["end_offset"],
            )

    if check_spec_bridge:
        from .spec_bridge_audit_gate import audit_spec_bridge

        sb_res = audit_spec_bridge(src, theorem_axioms=theorem_axioms)
        if sb_res.get("verdict") != "ACCEPT":
            for sb_f in sb_res.get("findings", []):
                sb_code = str(sb_f.get("code", "REJECT_SPEC_BRIDGE_ORPHAN_PROXY"))
                violations.append(sb_code)
                findings.append(
                    {
                        "code": sb_code,
                        "rule_id": str(sb_f.get("rule_id", "PG-SPECBRIDGE-01")),
                        "message": str(sb_f.get("message", "Orphan computational proxy detected")),
                        "line": int(sb_f.get("line", 1)),
                        "col": 1,
                        "theorem": str(sb_f.get("theorem", "")),
                        "local_bool_defs": list(sb_f.get("local_bool_defs", ())),
                    }
                )

    if check_g61_dbm:
        from .g61_dbm_hardening import audit_g61_dbm_source

        g61_res = audit_g61_dbm_source(src)
        if g61_res.get("verdict") != "ACCEPT":
            for g61_f in g61_res.get("findings", []):
                g61_code = str(g61_f.get("code", "REJECT_G61_DBM"))
                violations.append(g61_code)
                findings.append(
                    {
                        "code": g61_code,
                        "rule_id": str(g61_f.get("rule_id", "PG-G61-DBM")),
                        "message": str(g61_f.get("message", "G6.1 attribute-shadowing/DBM violation")),
                        "line": int(g61_f.get("line", 1)),
                        "col": 1,
                        "decl_name": str(g61_f.get("decl_name", "")),
                    }
                )

    unique_v = sorted(set(violations))
    if unique_v:
        return LeanGateResult(
            verdict="REJECT",
            primary_code=unique_v[0],
            violations=unique_v,
            theorem_count=len(theorems),
            cov_bps=cov_bps,
            has_auto_implicit_false=has_auto_implicit_false,
            printed_theorem_count=printed_count,
            vacuous_theorems=vacuous_theorems,
            findings=findings,
            lean_cli_flags=resolved_cli_flags,
        )
    return LeanGateResult(
        verdict="ACCEPT",
        primary_code=STATIC_ACCEPT_CODE,
        violations=[],
        theorem_count=len(theorems),
        cov_bps=cov_bps,
        has_auto_implicit_false=has_auto_implicit_false,
        printed_theorem_count=printed_count,
        vacuous_theorems=[],
        findings=[],
        lean_cli_flags=resolved_cli_flags,
        kernel_checked=False,
        evidence_level="STATIC_ONLY",
    )


audit_lean_source = check_lean_source
G30_TAINT_CLEAN = TAINT_CLEAN
G30_TAINT_CONDITIONAL = TAINT_CONDITIONAL
G30_TAINT_JUNK_VALUE = TAINT_JUNK_VALUE
G30_TAINT_VACUOUS = TAINT_VACUOUS
G30_TAINT_KERNEL_ESCAPE = TAINT_KERNEL_ESCAPE
G30_TAINT_NAMES = TAINT_NAMES
G30InspectableWitness = InspectableWitness
g30_lattice_join = lattice_join


def verify_g30_export_contract() -> Dict[str, Any]:
    """Verify OC-EMI-V591-D0 + G30-D0-HARD-01 dual-alias export contract and fail-closed lattice identity."""
    alias_pairs = (
        ("G30_TAINT_CLEAN", G30_TAINT_CLEAN, TAINT_CLEAN),
        ("G30_TAINT_CONDITIONAL", G30_TAINT_CONDITIONAL, TAINT_CONDITIONAL),
        ("G30_TAINT_JUNK_VALUE", G30_TAINT_JUNK_VALUE, TAINT_JUNK_VALUE),
        ("G30_TAINT_VACUOUS", G30_TAINT_VACUOUS, TAINT_VACUOUS),
        ("G30_TAINT_KERNEL_ESCAPE", G30_TAINT_KERNEL_ESCAPE, TAINT_KERNEL_ESCAPE),
        ("G30_TAINT_NAMES", G30_TAINT_NAMES, TAINT_NAMES),
        ("G30InspectableWitness", G30InspectableWitness, InspectableWitness),
        ("g30_lattice_join", g30_lattice_join, lattice_join),
        ("audit_lean_source", audit_lean_source, check_lean_source),
    )
    mismatches = [name for name, aliased, canonical in alias_pairs if aliased is not canonical]
    missing_all = [sym for sym in __all__ if sym not in globals()]
    return {
        "ok": (len(mismatches) == 0 and len(missing_all) == 0),
        "alias_count": len(alias_pairs),
        "exported_count": len(__all__),
        "mismatches": mismatches,
        "missing_all": missing_all,
    }


__all__ = [
    "G30InspectableWitness",
    "G30_TAINT_CLEAN",
    "G30_TAINT_CONDITIONAL",
    "G30_TAINT_JUNK_VALUE",
    "G30_TAINT_KERNEL_ESCAPE",
    "G30_TAINT_NAMES",
    "G30_TAINT_VACUOUS",
    "G78_LEAN_RULES",
    "HARDENED_LEAN_CLI_FLAGS",
    "InspectableWitness",
    "LeanGateResult",
    "STANDARD_AXIOMS",
    "TAINT_CLEAN",
    "TAINT_CONDITIONAL",
    "TAINT_JUNK_VALUE",
    "TAINT_KERNEL_ESCAPE",
    "TAINT_NAMES",
    "TAINT_VACUOUS",
    "UNINHABITED_DOMAIN_FORMS",
    "audit_compguard_module_graph",
    "audit_lean_cli_flags",
    "audit_lean_declaration_g30",
    "audit_lean_rounding_contract_g78",
    "audit_lean_source",
    "check_lean_source",
    "g30_lattice_join",
    "g78_rule_id_to_violation_code",
    "lattice_join",
    "lex_lean_source",
    "strip_lean_comments_and_strings",
    "verify_g30_export_contract",
]
