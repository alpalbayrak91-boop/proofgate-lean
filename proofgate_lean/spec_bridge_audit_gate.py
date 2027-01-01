# SPDX-License-Identifier: MIT
"""ProofGate SpecBridgeAudit (PG-SPECBRIDGE-01, v2.1.0 B1-B12 Hardened).

Detects orphan computational proxy theorems (decide / native_decide / bv_decide / rfl /
Eq.refl / simp / dsimp / norm_num / Lean.ofReduceBool) that evaluate local Bool helpers
without soundly bridging to a non-trivial declarative Prop sink theorem.

Hardening (2026-12-13, B1..B6):
- B1: Arrow-typed Bool helpers (Nat -> Nat -> Bool, unicode arrows, pattern-match '|').
- B2: Multi-line parameter lists and return types for local Bool definitions.
- B3: Trivial decoy sinks (True, Unit, PUnit, (), x = x) and dead bindings (have _ := ...).
- B4: Anonymous `example` declarations audited as proxies and excluded as sinks.
- B5: Kernel reduction proxies (`rfl`, `Eq.refl`, `decide_eq_true`, `of_decide_eq_true`).
- B6: Transitive unsoundness propagation (`sorry`, `admit`, `axiom`, `sorryAx`).

Hardening (2026-12-14, B10..B12):
- B10: Parenthesized return types (`: (Bool)`, `Nat -> (Nat -> (Bool))`).
- B11: Reduction/simplification tactics (`simp`, `simp_all`, `dsimp`, `norm_num`, `bv_decide`, `grind`, `aesop`).
- B12: Transitive `def`/`abbrev` Bool type aliases (`abbrev MyBool := Bool`).
"""
from __future__ import annotations

from collections import deque
from dataclasses import asdict, dataclass
import hashlib
import re
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

try:
    from .lean_gate import lex_lean_source
except ImportError:
    from .lean_gate import lex_lean_source  # type: ignore[no-redef]

SPEC_BRIDGE_RULE_ID: str = "PG-SPECBRIDGE-01"
SPEC_BRIDGE_VIOLATION_CODE: str = "REJECT_SPEC_BRIDGE_ORPHAN_PROXY"
SPEC_BRIDGE_STATUS_ORPHAN: str = "YETIM_HESAP_VEKILI"
SPEC_BRIDGE_VERSION: str = "2.1.0-b1b12-hardened"

_DECL_BOUNDARY_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|meta|scoped|local|partial|unsafe)\s+)*"
    r"(?:theorem|lemma|def|abbrev|example|structure|inductive|class|instance|axiom|opaque|namespace|section|end|#print)\b"
)

_DEF_HEADER_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|partial|unsafe|local|scoped)\s+)*"
    r"(?:def|abbrev)\s+(?P<name>[A-Za-z_][A-Za-z0-9_']*)\b"
)

_THM_HEADER_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|public|noncomputable|meta|scoped|local)\s+)*"
    r"(?P<kind>theorem|lemma|example)\b(?:\s+(?P<name>[A-Za-z_][A-Za-z0-9_.']*))?"
)

_DECIDE_OR_RFL_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:decide|native_decide|bv_decide|Lean\.ofReduceBool|rfl|Eq\.refl|decide_eq_true|of_decide_eq_true|simp|simp_all|dsimp|norm_num|grind|aesop)(?![A-Za-z0-9_'])"
)
_UNSOUND_PROOF_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:sorry|admit|axiom|sorryAx)(?![A-Za-z0-9_'])"
)
_TRIVIAL_GOAL_RE = re.compile(
    r"\A(?:True|PUnit|Unit|\(\s*\)|PUnit\.unit|Unit\.unit|(?P<lhs>[A-Za-z0-9_.']+)\s*=\s*(?P=lhs))\Z"
)
_DEAD_WILDCARD_BINDING_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:have|let)\s+_\b[^;\n]*"
)
_NAMED_BINDING_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(?:have|let)\s+(?P<var>[A-Za-z_][A-Za-z0-9_']*)\b(?P<rest>[^;\n]*)"
)

_REDUCE_BOOL_AXIOMS: frozenset[str] = frozenset(
    {"Lean.ofReduceBool", "Lean.trustCompiler", "Lean.ofReduceNat"}
)
_UNSOUND_AXIOMS: frozenset[str] = frozenset({"sorryAx"})


@dataclass(frozen=True)
class SpecBridgeFinding:
    rule_id: str
    code: str
    status: str
    theorem: str
    local_bool_defs: Tuple[str, ...]
    uses_decide_syntax: bool
    uses_of_reduce_bool_axiom: bool
    line: int
    span_sha256: str
    message: str

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def _strip_outer_parens(text: str) -> str:
    s = text.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth = 0
        balanced = True
        for i, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and i < len(s) - 1:
                    balanced = False
                    break
        if balanced and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _find_top_level_colon(sig: str) -> int:
    """Find the ':' separating declaration binders from the return type."""
    depth_p = 0
    depth_b = 0
    depth_c = 0
    for idx, ch in enumerate(sig):
        if ch == "(":
            depth_p += 1
        elif ch == ")":
            depth_p = max(0, depth_p - 1)
        elif ch == "[":
            depth_b += 1
        elif ch == "]":
            depth_b = max(0, depth_b - 1)
        elif ch == "{":
            depth_c += 1
        elif ch == "}":
            depth_c = max(0, depth_c - 1)
        elif ch == ":" and depth_p == 0 and depth_b == 0 and depth_c == 0:
            if idx + 1 < len(sig) and sig[idx + 1] == "=":
                continue
            return idx
    return -1


def _final_return_atom(type_expr: str) -> str:
    """Extract the final return type atom after top-level arrows and outer parentheses (B1, B10)."""
    cur = " ".join(type_expr.split())
    for _ in range(16):
        cur = _strip_outer_parens(cur)
        depth = 0
        arrow_pos = -1
        arrow_len = 0
        i = 0
        while i < len(cur):
            ch = cur[i]
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth = max(0, depth - 1)
            elif depth == 0:
                if cur[i : i + 2] == "->":
                    arrow_pos = i
                    arrow_len = 2
                elif ch == "\u2192":
                    arrow_pos = i
                    arrow_len = 1
            i += 1
        if arrow_pos != -1:
            cur = cur[arrow_pos + arrow_len :].strip()
            continue
        break
    return _strip_outer_parens(cur)


def _extract_local_bool_defs(code_only: str, decl_starts: List[int]) -> List[str]:
    """Extract local def/abbrev names returning Bool or a local Bool alias (B1, B2, B10, B12)."""
    def_records: List[Tuple[str, str, str]] = []
    for m in _DEF_HEADER_RE.finditer(code_only):
        start = m.start()
        next_starts = [s for s in decl_starts if s > start]
        end = next_starts[0] if next_starts else len(code_only)
        slice_text = code_only[start:end]
        cut = len(slice_text)
        idx_assign = slice_text.find(":=")
        body_part = slice_text[idx_assign + 2 :].strip() if idx_assign != -1 else ""
        if idx_assign != -1:
            cut = min(cut, idx_assign)
        pipe_m = re.search(r"(?m)^\s*\|", slice_text)
        if pipe_m:
            cut = min(cut, pipe_m.start())
        where_m = re.search(r"(?<![A-Za-z0-9_'])where(?![A-Za-z0-9_'])", slice_text)
        if where_m:
            cut = min(cut, where_m.start())
        header = " ".join(slice_text[:cut].split())
        def_records.append((m.group("name"), header, " ".join(body_part.split())))

    # B12: Collect transitive Bool aliases such as `abbrev MyBool := Bool`.
    bool_aliases: Set[str] = {"Bool"}
    changed = True
    while changed:
        changed = False
        for name, _header, body in def_records:
            if name in bool_aliases:
                continue
            if _strip_outer_parens(body) in bool_aliases:
                bool_aliases.add(name)
                changed = True

    found: Set[str] = set()
    for name, header, _body in def_records:
        colon_idx = _find_top_level_colon(header)
        if colon_idx == -1:
            continue
        ret_atom = _final_return_atom(header[colon_idx + 1 :])
        if ret_atom in bool_aliases:
            found.add(name)
    return sorted(found)


def _is_trivial_sink_sig(sig: str) -> bool:
    """Return True if theorem signature concludes a vacuous/trivial Prop (B3 hardening)."""
    flat = " ".join(sig.split())
    colon_idx = _find_top_level_colon(flat)
    if colon_idx == -1:
        return True
    goal = flat[colon_idx + 1 :].strip()
    if not goal:
        return True
    for _ in range(16):
        goal = _strip_outer_parens(goal)
        if goal.startswith("\u2200") or re.match(r"\Aforall\b", goal):
            comma_idx = goal.find(",")
            if comma_idx != -1:
                goal = goal[comma_idx + 1 :].strip()
                continue
        depth = 0
        arrow_pos = -1
        arrow_len = 0
        i = 0
        while i < len(goal):
            ch = goal[i]
            if ch in "([{":
                depth += 1
            elif ch in ")]}":
                depth = max(0, depth - 1)
            elif depth == 0:
                if goal[i : i + 2] == "->":
                    arrow_pos = i
                    arrow_len = 2
                elif ch == "\u2192":
                    arrow_pos = i
                    arrow_len = 1
            i += 1
        if arrow_pos != -1:
            goal = goal[arrow_pos + arrow_len :].strip()
            continue
        break
    goal = _strip_outer_parens(goal)
    return bool(_TRIVIAL_GOAL_RE.match(goal))


def _strip_dead_bindings(body: str) -> str:
    """Remove wildcard and unused local bindings so decoy `have _ := proxy` cannot bridge (B3)."""
    cleaned = _DEAD_WILDCARD_BINDING_RE.sub("", body)

    def _drop_unused(match: re.Match[str]) -> str:
        var = match.group("var")
        if var == "_":
            return ""
        occurrences = re.findall(rf"(?<![A-Za-z0-9_']){re.escape(var)}(?![A-Za-z0-9_'])", cleaned)
        if len(occurrences) <= 1:
            return ""
        return match.group(0)

    return _NAMED_BINDING_RE.sub(_drop_unused, cleaned)


def _extract_theorems(code_only: str, decl_starts: List[int]) -> List[Dict[str, Any]]:
    """Extract theorem/lemma/example slices with headers, bodies, and line numbers (B4)."""
    theorems: List[Dict[str, Any]] = []
    anon_idx = 0
    for m in _THM_HEADER_RE.finditer(code_only):
        start = m.start()
        kind = m.group("kind")
        raw_name = m.group("name")
        if kind == "example" or not raw_name:
            anon_idx += 1
            name = f"__example_{anon_idx}"
        else:
            name = raw_name
        short_name = name.rsplit(".", 1)[-1]
        next_starts = [s for s in decl_starts if s > start]
        end = next_starts[0] if next_starts else len(code_only)
        slice_text = code_only[start:end]
        assign_idx = slice_text.find(":=")
        if assign_idx != -1:
            sig = slice_text[:assign_idx]
            body = slice_text[assign_idx + 2 :]
        else:
            pipe_m = re.search(r"(?m)^\s*\|", slice_text)
            if pipe_m:
                sig = slice_text[: pipe_m.start()]
                body = slice_text[pipe_m.start() :]
            else:
                sig = slice_text
                body = ""
        line_no = code_only.count("\n", 0, start) + 1
        theorems.append(
            {
                "name": name,
                "short_name": short_name,
                "kind": kind,
                "sig": sig,
                "body": body,
                "live_body": _strip_dead_bindings(body),
                "line": line_no,
                "slice": slice_text,
                "has_unsound_direct": bool(_UNSOUND_PROOF_RE.search(body)),
                "is_trivial_sink": _is_trivial_sink_sig(sig),
            }
        )
    return theorems


def audit_spec_bridge(
    lean_source: str,
    *,
    theorem_axioms: Optional[Mapping[str, Sequence[str]]] = None,
) -> Dict[str, Any]:
    """Audit Lean 4 source for orphan computational proxies (PG-SPECBRIDGE-01, v2.1.0)."""
    src = lean_source or ""
    code_only = lex_lean_source(src)["code_only"]
    ax_map: Dict[str, Set[str]] = {
        k: {str(a).strip() for a in v if str(a).strip()}
        for k, v in (theorem_axioms or {}).items()
    }

    decl_starts = [m.start() for m in _DECL_BOUNDARY_RE.finditer(code_only)]
    local_bool_defs = _extract_local_bool_defs(code_only, decl_starts)
    bool_patterns = {
        d: re.compile(rf"(?<![A-Za-z0-9_']){re.escape(d)}(?![A-Za-z0-9_'])")
        for d in local_bool_defs
    }

    theorems = _extract_theorems(code_only, decl_starts)

    raw_deps: Dict[str, Set[str]] = {t["name"]: set() for t in theorems}
    live_adj: Dict[str, List[str]] = {t["name"]: [] for t in theorems}
    for t1 in theorems:
        n1 = t1["name"]
        sn1 = t1["short_name"]
        if t1["kind"] == "example":
            continue
        pat1 = re.compile(
            rf"(?<![A-Za-z0-9_'])(?:{re.escape(n1)}|{re.escape(sn1)})(?![A-Za-z0-9_'])"
        )
        for t2 in theorems:
            n2 = t2["name"]
            if n2 == n1:
                continue
            if pat1.search(t2["body"]):
                raw_deps[n2].add(n1)
            if pat1.search(t2["live_body"]):
                live_adj[n1].append(n2)

    unsound_theorems: Set[str] = set()
    for t in theorems:
        name = t["name"]
        t_axioms = ax_map.get(name, set()) | ax_map.get(t["short_name"], set())
        if t["has_unsound_direct"] or bool(t_axioms & _UNSOUND_AXIOMS):
            unsound_theorems.add(name)

    changed = True
    while changed:
        changed = False
        for t in theorems:
            name = t["name"]
            if name in unsound_theorems:
                continue
            if raw_deps[name] & unsound_theorems:
                unsound_theorems.add(name)
                changed = True

    declarative_sinks: Set[str] = set()
    trivial_sinks_excluded: List[str] = []
    sig_bool_refs: Dict[str, Tuple[str, ...]] = {}
    for t in theorems:
        name = t["name"]
        matched = tuple(sorted(d for d, pat in bool_patterns.items() if pat.search(t["sig"])))
        sig_bool_refs[name] = matched
        if matched:
            continue
        if t["kind"] == "example":
            continue
        if t["is_trivial_sink"]:
            trivial_sinks_excluded.append(name)
            continue
        if name in unsound_theorems:
            continue
        declarative_sinks.add(name)

    proxy_theorems: List[str] = []
    orphan_proxies: List[str] = []
    findings: List[Dict[str, Any]] = []

    for t in theorems:
        name = t["name"]
        matched_defs = sig_bool_refs[name]
        if not matched_defs:
            continue
        uses_syntax = bool(_DECIDE_OR_RFL_RE.search(t["body"]))
        t_axioms = ax_map.get(name, set()) | ax_map.get(t["short_name"], set())
        uses_ax = bool(t_axioms & _REDUCE_BOOL_AXIOMS)
        if not (uses_syntax or uses_ax):
            continue

        proxy_theorems.append(name)

        reaches_sink = False
        if name not in unsound_theorems:
            visited: Set[str] = {name}
            queue: deque[str] = deque(live_adj.get(name, []))
            while queue:
                cur = queue.popleft()
                if cur in visited or cur in unsound_theorems:
                    continue
                visited.add(cur)
                if cur in declarative_sinks:
                    reaches_sink = True
                    break
                for nxt in live_adj.get(cur, []):
                    if nxt not in visited and nxt not in unsound_theorems:
                        queue.append(nxt)

        if not reaches_sink:
            orphan_proxies.append(name)
            span_h = hashlib.sha256(t["slice"].encode("utf-8")).hexdigest()[:16]
            f = SpecBridgeFinding(
                rule_id=SPEC_BRIDGE_RULE_ID,
                code=SPEC_BRIDGE_VIOLATION_CODE,
                status=SPEC_BRIDGE_STATUS_ORPHAN,
                theorem=name,
                local_bool_defs=matched_defs,
                uses_decide_syntax=uses_syntax,
                uses_of_reduce_bool_axiom=uses_ax,
                line=int(t["line"]),
                span_sha256=span_h,
                message=(
                    f"[{SPEC_BRIDGE_RULE_ID}] Orphan computational proxy '{name}' "
                    f"closes local Bool helper(s) {list(matched_defs)} via decide/rfl/simp/Lean.ofReduceBool "
                    f"without soundly bridging to a non-trivial declarative Prop sink theorem."
                ),
            )
            findings.append(f.to_dict())

    passed = len(orphan_proxies) == 0
    return {
        "gate": "ProofGate.SpecBridgeAudit",
        "version": SPEC_BRIDGE_VERSION,
        "rule_id": SPEC_BRIDGE_RULE_ID,
        "verdict": "ACCEPT" if passed else "REJECT",
        "passed": passed,
        "exit_code": 0 if passed else 2,
        "primary_code": "SPEC_BRIDGE_PASS" if passed else SPEC_BRIDGE_VIOLATION_CODE,
        "violations": [] if passed else [SPEC_BRIDGE_VIOLATION_CODE],
        "local_bool_defs": local_bool_defs,
        "proxy_theorems": proxy_theorems,
        "declarative_sinks": sorted(declarative_sinks),
        "trivial_sinks_excluded": sorted(trivial_sinks_excluded),
        "unsound_theorems": sorted(unsound_theorems),
        "orphan_proxies": orphan_proxies,
        "findings": findings,
    }


__all__ = [
    "SPEC_BRIDGE_RULE_ID",
    "SPEC_BRIDGE_STATUS_ORPHAN",
    "SPEC_BRIDGE_VERSION",
    "SPEC_BRIDGE_VIOLATION_CODE",
    "SpecBridgeFinding",
    "audit_spec_bridge",
]
