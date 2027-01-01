# SPDX-License-Identifier: MIT
"""Self-contained G6.1 attribute-shadowing and DBM helper guard for standalone proofgate-lean."""

from __future__ import annotations

import re
from typing import Any, Dict, List

from .lean_gate import iter_lean_attribute_entries, strip_lean_comments_and_strings

_FORBIDDEN_G61_ATTRS = frozenset(
    {
        "extern",
        "export",
        "implemented_by",
        "csimp",
        "init",
        "builtin_init",
        "command_elab",
        "builtin_command_elab",
        "term_elab",
        "builtin_term_elab",
        "tactic",
        "builtin_tactic",
        "macro",
        "builtin_macro",
        "simproc",
        "dsimproc",
        "seval",
    }
)


def audit_g61_dbm_source(lean_source: str) -> Dict[str, Any]:
    """Audit Lean 4 source for G6.1 attribute-shadowing escapes."""
    _ws, code_only = strip_lean_comments_and_strings(lean_source or "")
    findings: List[Dict[str, Any]] = []
    for head, s_off, _e_off in iter_lean_attribute_entries(code_only):
        if head in _FORBIDDEN_G61_ATTRS:
            line = (lean_source or "").count("\n", 0, s_off) + 1
            findings.append(
                {
                    "code": "REJECT_G61_DBM",
                    "rule_id": "PG-G61-ATTR-SHADOW",
                    "message": f"Forbidden G6.1 attribute head detected: {head}",
                    "line": line,
                    "decl_name": head,
                }
            )
    if re.search(r"\blocal\s+(?:notation|infix|infixl|infixr|prefix|postfix)\b", code_only):
        findings.append(
            {
                "code": "REJECT_G61_DBM",
                "rule_id": "PG-G61-OPERATOR-SHADOW",
                "message": "Local operator notation/infix shadowing detected",
                "line": 1,
                "decl_name": "local_operator",
            }
        )
    return {
        "verdict": "REJECT" if findings else "ACCEPT",
        "findings": findings,
    }
