# SPDX-License-Identifier: MIT
"""ProofGate PG-33 (Hardened v2): Cross-Version Lean 4 Diagnostic Equivalence, Stable SARIF Fingerprinting & Anti-Masking Gate."""
from __future__ import annotations

import hashlib
import re
from typing import Any, Dict, List
import urllib.parse

_URI_SCHEME_RE = re.compile(r"^[a-zA-Z][a-zA-Z0-9+.-]*://")
_DANGEROUS_SCHEME_RE = re.compile(r"^(?:javascript|data|vbscript|file):", re.IGNORECASE)
_WIN_DRIVE_RE = re.compile(r"^[a-zA-Z]:[/\\]?")

SEVERITY_RANK: Dict[str, int] = {
    "info": 0,
    "warning": 1,
    "error": 2,
    "kernel_critical": 3,
}

ERROR_NAME_MAP: Dict[str, tuple[str, str]] = {
    "lean.unknownIdentifier": ("UNKNOWN_IDENT", "error"),
    "lean.typeMismatch": ("TYPE_MISMATCH", "error"),
    "lean.appTypeMismatch": ("TYPE_MISMATCH", "error"),
    "lean.synthInstance": ("SYNTH_INSTANCE", "error"),
    "lean.unsolvedGoals": ("UNSOLVED_GOALS", "error"),
    "lean.invalidPattern": ("PATTERN_SYNTAX", "error"),
    "lean.linter.defLemma": ("LINTER_DEF_PROP", "warning"),
    "lean.linter.defProp": ("LINTER_DEF_PROP", "warning"),
    "lean.linter.unusedVariables": ("LINTER_UNUSED_VAR", "warning"),
    "lean.linter.redundantExpose": ("LINTER_REDUNDANT_MOD", "warning"),
    "lean.linter.redundantVisibility": ("LINTER_REDUNDANT_MOD", "warning"),
}

RULE_ID_TO_PG33_FAULT: Dict[str, tuple[str, str]] = {
    "PG-LEAN-001": ("SORRY_OR_AXIOM_ESCAPE", "kernel_critical"),
    "PG-LEAN-002": ("SORRY_OR_AXIOM_ESCAPE", "kernel_critical"),
    "PG-LEAN-003": ("SORRY_OR_AXIOM_ESCAPE", "kernel_critical"),
    "PG-LEAN-004": ("SORRY_OR_AXIOM_ESCAPE", "kernel_critical"),
    "PG-LEAN-005": ("SORRY_OR_AXIOM_ESCAPE", "kernel_critical"),
    "PG-LEAN-006": ("NATIVE_TRUST_ESCAPE", "kernel_critical"),
    "PG-LEAN-007": ("SORRY_OR_AXIOM_ESCAPE", "kernel_critical"),
}

PATTERNS = [
    ("SORRY_OR_AXIOM_ESCAPE", "kernel_critical", re.compile(r"(sorryAx|declaration uses .sorry.|debug\.skipKernelTC|custom axiom)", re.I)),
    ("NATIVE_TRUST_ESCAPE", "kernel_critical", re.compile(r"(Lean\.trustCompiler|Lean\.ofReduceBool|_native\b|native_decide)", re.I)),
    ("LAKE_EXIT_WRAPPER", "info", re.compile(r"^\s*error:\s*Lean exited with code 1\s*\Z", re.I)),
    ("TIMEOUT", "error", re.compile(r"(deterministic timeout|maximum recursion depth|maxHeartbeats)", re.I)),
    ("PATTERN_SYNTAX", "error", re.compile(r"(unsupported pattern in syntax match|Invalid pattern: Expected a constructor|ambiguous pattern, use fully qualified name)", re.I)),
    ("LINTER_DEF_PROP", "warning", re.compile(r"(linter\.defLemma|linter\.defProp|should be a theorem|defined as def.*Prop)", re.I)),
    ("IMPORT_MISSING", "error", re.compile(r"(bad-imports|object file .* does not exist|no such file.*\.lean|unknown module prefix)", re.I)),
    ("TYPE_MISMATCH", "error", re.compile(r"(application type mismatch|type mismatch|has type .* but is expected to have type)", re.I)),
    ("UNKNOWN_IDENT", "error", re.compile(r"(unknown identifier|unknown constant|unknown namespace)", re.I)),
    ("SYNTH_INSTANCE", "error", re.compile(r"(failed to synthesize|don.t know how to synthesize implicit argument)", re.I)),
    ("UNSOLVED_GOALS", "error", re.compile(r"(unsolved goals)", re.I)),
    ("PROJECTION_PRIVATE", "error", re.compile(r"(invalid field|private declaration.*parent structure|invalid projection)", re.I)),
    ("CONSTRUCTOR_AMBIGUOUS", "warning", re.compile(r"(constructor.*several constructors match|multiple constructors match)", re.I)),
]


def safe_rel_path(uri: str) -> str:
    """Canonicalize relative path blocking percent-encoded traversal, schemes, and drive letters (PG33-D1)."""
    s = str(uri)
    for _ in range(4):
        decoded = urllib.parse.unquote(s)
        if decoded == s:
            break
        s = decoded
    s = s.replace("\\", "/")
    s = "".join(ch for ch in s if ord(ch) >= 0x20 and ord(ch) != 0x7F)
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


def normalize_diagnostic(
    raw_msg: str,
    file_path: str,
    decl_name: str,
    lean_version: str,
    error_name: str = "",
    rule_id: str = "",
) -> Dict[str, Any]:
    """Normalize cross-version Lean 4 diagnostic without severity downgrade or masking (PG33-D1..D2)."""
    clean_path = safe_rel_path(file_path)
    clean_decl = str(decl_name or "").strip()
    clean_msg = str(raw_msg or "")
    fault = "OTHER_DIAG"
    sev = "error"
    has_structured = False
    if rule_id and rule_id in RULE_ID_TO_PG33_FAULT:
        fault, sev = RULE_ID_TO_PG33_FAULT[rule_id]
        has_structured = True
    if error_name and error_name in ERROR_NAME_MAP:
        ef, es = ERROR_NAME_MAP[error_name]
        if not has_structured or SEVERITY_RANK[es] >= SEVERITY_RANK[sev]:
            fault, sev = ef, es
            has_structured = True
    for code, s, rx in PATTERNS:
        if rx.search(clean_msg):
            if code == "LAKE_EXIT_WRAPPER":
                # PG33-D2: Never downgrade a structured or higher-severity diagnostic to wrapper info.
                if not has_structured and fault == "OTHER_DIAG":
                    fault, sev = code, s
                    break
                continue
            if (not has_structured and fault == "OTHER_DIAG") or SEVERITY_RANK[s] >= SEVERITY_RANK[sev]:
                fault, sev = code, s
                has_structured = True
                if s == "kernel_critical":
                    break
    fp_payload = f"pg33:v1|{clean_path}|{clean_decl}|{fault}|{sev}"
    fp = hashlib.sha256(fp_payload.encode("utf-8")).hexdigest()[:24]
    is_wrap = fault == "LAKE_EXIT_WRAPPER" and sev == "info"
    return {
        "file": clean_path,
        "decl": clean_decl,
        "lean_version": str(lean_version or ""),
        "fault": fault,
        "severity": sev,
        "severity_rank": SEVERITY_RANK[sev],
        "fingerprint": fp,
        "sarif_partial_fingerprints": {"proofgate/pg33/v1": fp},
        "is_wrapper": is_wrap,
    }


def filter_batch(diags: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
    """Elide pure info-level Lake exit wrappers while preserving all real and kernel-critical diagnostics (PG33-D2)."""
    non_wrap = [
        d for d in diags
        if not (
            d.get("is_wrapper") is True
            and d.get("fault") == "LAKE_EXIT_WRAPPER"
            and d.get("severity_rank", 2) == 0
        )
    ]
    return non_wrap if non_wrap else diags


def konu3_proofgate_pg33_diag_equiv_gate_bps(
    compat_ok: int,
    anti_mask_ok: int,
    eq_recall_bps: int,
    anti_mask_bps: int,
    sarif_stab_bps: int,
) -> int:
    """Strict exact-int zero-dunder supermodular PG-33 certification gate in bps (PG33-D3)."""
    if (
        type(compat_ok) is not int
        or type(anti_mask_ok) is not int
        or type(eq_recall_bps) is not int
        or type(anti_mask_bps) is not int
        or type(sarif_stab_bps) is not int
    ):
        return -30000
    if (
        compat_ok < 0 or compat_ok > 1 or anti_mask_ok < 0 or anti_mask_ok > 1
        or eq_recall_bps < 0 or eq_recall_bps > 10000
        or anti_mask_bps < 0 or anti_mask_bps > 10000
        or sarif_stab_bps < 0 or sarif_stab_bps > 10000
    ):
        return -29000
    if compat_ok != 1 or anti_mask_ok != 1 or eq_recall_bps < 8000 or anti_mask_bps < 9000 or sarif_stab_bps < 8000:
        return -26000
    x = eq_recall_bps - 8000
    y = anti_mask_bps - 9000
    z = sarif_stab_bps - 8000
    return (
        4000
        + (x * 13) // 10
        + (y * 16) // 10
        + (z * 5) // 10
        + 2 * (x // 500) * (y // 250)
        + 2 * (y // 250) * (z // 500)
        + 2 * (x // 500) * (z // 500)
    )
