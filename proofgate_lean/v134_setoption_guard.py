#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
ProofGate v13.4.2: Hardened Fail-Closed Lean 4.35+ `set_option` CLI-Override Guard,
6-Ring Supermodular Certification Gate & OEIS A077408 Misformalization Verifier.

Closes 7 live structural and parser/lexer defects (PG-V134-D1..D7) in v13.4:
- PG-V134-D1 (RAW_STRING_QUOTE_FALSE_POSITIVE): Raw strings `r#"... " set_option ... " ..."#`
  containing internal quotes caused v13.4 `strip_lean_comments_and_strings` to close the string
  early and trigger false positives on literal text.
- PG-V134-D2 (CHAR_LITERAL_QUOTE_DESYNC_BYPASS): Character literal `'"'` containing a double
  quote desynchronized v13.4's quote state machine and blinded `static_audit_lean_source`
  to real `set_option warningAsError false` directives between two `'"'` literals.
- PG-V134-D3 (INTERP_STRING_SPLICE_SETOPTION_BYPASS): Interpolated string splices
  `s!"{by set_option warningAsError false in exact 1}"` were blanked as plain strings in v13.4.
- PG-V134-D4 (GUILLEMET_SETOPTION_PARSE_SPLIT): French guillemets `set_option «warningAsError» false`
  and `set_option «autoImplicit» false` were split into `SYMBOL('«')` + `IDENT`, causing
  false positives on `set_option «autoImplicit» false` under `allow_strictening=True` and
  misclassifying `«warningAsError»` as unknown `<«>`.
- PG-V134-D5 (WEAK_PREFIX_AND_SPACED_DOT_BYPASS): Lean 4 `set_option weak.warningAsError false`
  and spaced dot paths `set_option linter . unusedVariables false` bypassed exact/prefix classification.
- PG-V134-D6 (PAREN_VALUE_AND_SCOPED_IN_MISMATCH): Parenthesized option values
  `set_option autoImplicit (false)` and `set_option warningAsError (false) in` parsed value as `'('`,
  causing false positives on `set_option autoImplicit (false)` under `allow_strictening=True`
  and missing `scoped_in=True`.
- PG-V134-D7 (UNWIRED_CLI_CHECK_LEAN_SETOPTION_GAP): `proofgate check-lean` and `check-lean-v3`
  accepted `set_option maxRecDepth 1000000`, `set_option synthInstance.maxHeartbeats 0`,
  `set_option Elab.async false`, and unknown `set_option` directives because `v134_setoption_guard`
  was not wired into `cli.py` or `lean_v3_hardened_gate.py`.

Primary References:
- OEIS A077408: https://oeis.org/A077408
- OEIS A077405: https://oeis.org/A077405
- FormalConjectures/OEIS/77408.lean:
  https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/77408.lean
"""

from __future__ import annotations

import ast
import hashlib
import inspect
import json
import random
import re
import sys
import unittest
from dataclasses import asdict, dataclass, field
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

try:
    from .lean_gate import lex_lean_source
except ImportError:
    try:
        from lean_gate import lex_lean_source  # type: ignore[no-redef]
    except ImportError:
        lex_lean_source = None  # type: ignore[assignment]


FORBIDDEN_EXACT_OPTIONS: Dict[str, Dict[str, Any]] = {
    "warningAsError": {"allowed_values": {"true"}, "reason": "Overrides CLI -DwarningAsError=true"},
    "maxHeartbeats": {"allowed_values": set(), "reason": "Overrides CLI resource/DoS bound"},
    "maxRecDepth": {"allowed_values": set(), "reason": "Overrides CLI recursion bound"},
    "autoImplicit": {"allowed_values": {"false"}, "reason": "Auto-binds unbound vars (vacuity trap)"},
    "relaxedAutoImplicit": {"allowed_values": {"false"}, "reason": "Auto-binds multi-char vars (vacuity trap)"},
    "synthInstance.maxHeartbeats": {"allowed_values": set(), "reason": "Overrides typeclass search budget"},
    "synthInstance.maxSize": {"allowed_values": set(), "reason": "Overrides typeclass search size"},
    "Elab.async": {"allowed_values": set(), "reason": "Alters elaboration determinism"},
    "trust": {"allowed_values": set(), "reason": "Alters kernel trust level"},
}

FORBIDDEN_PREFIXES: Tuple[str, ...] = (
    "linter.",
    "pp.",
    "debug.",
    "backward.",
    "trace.",
    "diagnostics",
    "compiler.",
    "tactic.",
)

METAPROGRAMMING_BYPASS_TOKENS: Tuple[str, ...] = (
    "withOptions",
    "setOption",
    "warningAsError.set",
    "Lean.Option.set",
    "modifyOptions",
)

HARDENED_LEAN_CLI_FLAGS: Tuple[str, ...] = (
    "--trust=0",
    "-DwarningAsError=true",
    "-DautoImplicit=false",
    "-DrelaxedAutoImplicit=false",
    "-Dlinter.unusedVariables=true",
    "-DmaxHeartbeats=200000",
)


def proofgate_v134_setoption_6ring_gate_bps(
    r1: int, r2: int, r3: int, r4: int, r5: int, r6: int
) -> int:
    """Pure-AST zero-call, zero-attr, zero-FloorDiv, zero-loop 6-ring supermodular gate (bps)
    matching `ProofGateV134.v134SixRingGateBps` in `formal/ProofGateV134SetOptionOEIS77408.lean`.

    - OOD / bool / non-int on any ring -> -31200 bps
    - Any ring < 60 -> -27200 bps (cliff = 32600 bps at 60^6)
    - Pass [60..100]^6 -> [5400..65400] bps (Lock-80 = 30600 bps)
    - Unit step >= 170 bps, 6-cycle mixed discrete Hessian = +2 bps.
    """
    if r1 is True or r1 is False or r2 is True or r2 is False or r3 is True or r3 is False or r4 is True or r4 is False or r5 is True or r5 is False or r6 is True or r6 is False:
        return -31200
    if r1 < 0 or r1 > 100 or r2 < 0 or r2 > 100 or r3 < 0 or r3 > 100 or r4 < 0 or r4 > 100 or r5 < 0 or r5 > 100 or r6 < 0 or r6 > 100:
        return -31200
    if r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60 or r6 < 60:
        return -27200
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    d6 = r6 - 60
    return (
        5400
        + 170 * (d1 + d2 + d3 + d4 + d5 + d6)
        + 2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d6 + d6 * d1)
    )


@dataclass(frozen=True)
class Token:
    kind: str
    text: str
    line: int


@dataclass(frozen=True)
class SetOptionDirective:
    option_name: str
    value: str
    scoped_in: bool
    line: int
    raw_option_name: str = ""
    weak_prefixed: bool = False
    guillemet_used: bool = False
    parenthesized_value: bool = False


@dataclass(frozen=True)
class GuardFinding:
    code: str
    severity: str
    option_name: str
    value: str
    line: int
    message: str

    @property
    def rule_id(self) -> str:
        return self.code

    @property
    def detail(self) -> str:
        return self.message

    @property
    def option_value(self) -> str:
        return self.value

    def to_dict(self) -> Dict[str, Any]:
        return {
            "code": self.code,
            "severity": self.severity,
            "level": "error" if self.severity == "ERROR" else "warning",
            "option_name": self.option_name,
            "value": self.value,
            "line": self.line,
            "column": 1,
            "message": self.message,
        }


@dataclass
class StaticAuditResult:
    verdict: str
    directives: List[SetOptionDirective] = field(default_factory=list)
    findings: List[GuardFinding] = field(default_factory=list)
    d1_d7_flags: Dict[str, bool] = field(default_factory=dict)
    gate_bps: int = 65400
    source_sha256: str = ""

    @property
    def allowed(self) -> bool:
        return self.verdict == "ALLOW"

    @property
    def violations(self) -> List[GuardFinding]:
        return self.findings

    def to_dict(self) -> Dict[str, Any]:
        primary = self.findings[0].code if self.findings else "V134_SETOPTION_CLEAN"
        return {
            "verdict": "ACCEPT" if self.verdict == "ALLOW" else "REJECT",
            "guard_verdict": self.verdict,
            "primary_code": primary,
            "violations": sorted({f.code for f in self.findings}),
            "directives": [asdict(d) for d in self.directives],
            "findings": [f.to_dict() for f in self.findings],
            "d1_d7_flags": dict(self.d1_d7_flags),
            "gate_bps": self.gate_bps,
            "source_sha256": self.source_sha256,
        }


@dataclass
class DynamicAuditResult:
    verdict: str
    exit_code: int
    findings: List[str] = field(default_factory=list)

    @property
    def passed(self) -> bool:
        return self.verdict == "ALLOW"


@dataclass
class CombinedGateResult:
    verdict: str
    static_result: StaticAuditResult
    dynamic_result: DynamicAuditResult


def _fallback_strip_lean_comments_and_strings(source: str) -> str:
    """Standalone offset-preserving Lean 4 comment/string stripper supporting:
    - Nested `/- ... -/` block comments
    - `-- ...` line comments
    - Raw strings `r#"..."#` (closes PG-V134-D1)
    - Character literals `'"'` and `'\''` (closes PG-V134-D2)
    - Interpolated strings `s!"...{code}..."` preserving `{code}` splices (closes PG-V134-D3)
    """
    if lex_lean_source is not None:
        return str(lex_lean_source(source)["code_only"])

    n = len(source)
    i = 0
    block_depth = 0
    frames: List[List[Any]] = []
    code_only: List[str] = []

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if (i + 1) < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                code_only.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                code_only.append("  ")
                i += 2
                continue
            code_only.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if frames and frames[-1][0]:
            if ch == "\\" and i + 1 < n:
                code_only.append(" " + ("\n" if source[i + 1] == "\n" else " "))
                i += 2
                continue
            if ch == "{" and nxt == "{":
                code_only.append("  ")
                i += 2
                continue
            if ch == "{":
                frames[-1][0] = False
                frames[-1][1] = 1
                code_only.append("{")
                i += 1
                continue
            if ch == '"':
                frames.pop()
                code_only.append(' ')
                i += 1
                continue
            code_only.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            code_only.append("  ")
            i += 2
            continue

        if ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                code_only.append(" ")
                i += 1
            continue

        prev_ch = source[i - 1] if i > 0 else " "
        if (ch.isalpha() or ch == "_") and not (prev_ch.isalnum() or prev_ch in "_'"):
            k_id = i
            while k_id < n and (source[k_id].isalnum() or source[k_id] in "_'"):
                k_id += 1
            if k_id < n and source[k_id] == "!":
                k = k_id + 1
                while k < n and source[k].isspace():
                    k += 1
                if k < n and source[k] == '"':
                    prefix = source[i : k + 1]
                    code_only.append("".join("\n" if x == "\n" else " " for x in prefix))
                    frames.append([True, 0])
                    i = k + 1
                    continue

        if ch == "r" and nxt == "#" and not (prev_ch.isalnum() or prev_ch in "_'"):
            j = i + 1
            hashes = 0
            while j < n and source[j] == "#":
                hashes += 1
                j += 1
            if j < n and source[j] == '"':
                j += 1
                closing = '"' + ("#" * hashes)
                ep = source.find(closing, j)
                if ep == -1:
                    rest = source[i:]
                    code_only.append("".join("\n" if x == "\n" else " " for x in rest))
                    break
                seg = source[i : ep + len(closing)]
                code_only.append('"' + "".join("\n" if x == "\n" else " " for x in seg[1:-1]) + '"')
                i = ep + len(closing)
                continue

        if ch == "'" and not (prev_ch.isalnum() or prev_ch in "_)'"):
            m_ch = re.match(
                r"^'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|u\{[0-9a-fA-F]{1,6}\}|.)|[^'\\\n])'",
                source[i:],
            )
            if m_ch:
                lit = m_ch.group(0)
                code_only.append("'" + (" " * (len(lit) - 2)) + "'")
                i += len(lit)
                continue

        if ch == '"':
            j = i + 1
            closed = False
            while j < n:
                if source[j] == "\\" and j + 1 < n:
                    j += 2
                    continue
                if source[j] == '"':
                    j += 1
                    closed = True
                    break
                j += 1
            seg = source[i:j]
            code_only.append(
                '"'
                + "".join("\n" if x == "\n" else " " for x in seg[1 : (-1 if closed else None)])
                + ('"' if closed else "")
            )
            i = j
            continue

        if frames:
            if ch == "{":
                frames[-1][1] += 1
            elif ch == "}":
                frames[-1][1] -= 1
                if frames[-1][1] == 0:
                    frames[-1][0] = True

        code_only.append(ch)
        i += 1

    return "".join(code_only)


def strip_lean_comments_and_strings(source: str) -> str:
    """Strip comments, raw strings, and non-interpolated string/char bodies (PG-V134-D1..D3)."""
    return _fallback_strip_lean_comments_and_strings(source)


def _unwrap_guillemet_token(text: str) -> str:
    return re.sub(r"\u00ab([^\u00bb\n]+)\u00bb", r"\1", text)


def tokenize_lean(source: str) -> List[Token]:
    """Tokenize cleaned Lean 4 source while recognizing French guillemet identifiers `«...»`."""
    cleaned = strip_lean_comments_and_strings(source)
    tokens: List[Token] = []
    line = 1
    i = 0
    n = len(cleaned)

    while i < n:
        ch = cleaned[i]
        if ch == "\n":
            line += 1
            i += 1
            continue
        if ch.isspace():
            i += 1
            continue
        if ch == '"':
            j = i + 1
            while j < n and cleaned[j] != '"':
                if cleaned[j] == "\n":
                    line += 1
                j += 1
            if j < n and cleaned[j] == '"':
                j += 1
            tokens.append(Token("STRING", '""', line))
            i = j
            continue
        if ch == "'":
            j = i + 1
            while j < n and cleaned[j] != "'" and cleaned[j] != "\n":
                j += 1
            if j < n and cleaned[j] == "'":
                j += 1
            tokens.append(Token("CHAR", "''", line))
            i = j
            continue
        if ch.isalpha() or ch == "_" or ch == "\u00ab":
            start = i
            tok_line = line
            while i < n:
                c = cleaned[i]
                if c == "\u00ab":
                    end_g = cleaned.find("\u00bb", i + 1)
                    if end_g != -1 and "\n" not in cleaned[i : end_g + 1]:
                        i = end_g + 1
                        continue
                    i += 1
                    break
                if c.isalnum() or c in "_.':":
                    if c == ":":
                        break
                    i += 1
                    continue
                break
            raw_word = cleaned[start:i]
            unwrapped = _unwrap_guillemet_token(raw_word)
            kind = (
                "KEYWORD"
                if unwrapped in ("set_option", "in", "by", "sorry", "admit", "axiom")
                else "IDENT"
            )
            tokens.append(Token(kind, raw_word, tok_line))
            continue
        if ch.isdigit():
            start = i
            while i < n and cleaned[i].isdigit():
                i += 1
            tokens.append(Token("NUMBER", cleaned[start:i], line))
            continue
        tokens.append(Token("SYMBOL", ch, line))
        i += 1

    return tokens


def extract_set_options(tokens: Sequence[Token]) -> List[SetOptionDirective]:
    """Extract `set_option` directives with full normalization for guillemets (`«...»`),
    spaced dots (`linter . unusedVariables`), `weak.` prefix, and parenthesized values `(false)`.
    """
    directives: List[SetOptionDirective] = []
    i = 0
    n = len(tokens)
    while i < n:
        tok = tokens[i]
        tok_norm = _unwrap_guillemet_token(tok.text)
        if tok_norm == "set_option":
            j = i + 1
            if j >= n:
                directives.append(
                    SetOptionDirective(
                        option_name="<missing>",
                        value="<missing>",
                        scoped_in=False,
                        line=tok.line,
                    )
                )
                break

            raw_parts: List[str] = [tokens[j].text]
            j += 1
            while j < n:
                if tokens[j].text == "." and (j + 1) < n and tokens[j + 1].kind in ("IDENT", "KEYWORD"):
                    raw_parts.append(".")
                    raw_parts.append(tokens[j + 1].text)
                    j += 2
                elif raw_parts[-1].endswith(".") and tokens[j].kind in ("IDENT", "KEYWORD"):
                    raw_parts.append(tokens[j].text)
                    j += 1
                elif tokens[j].text.startswith(".") and len(tokens[j].text) > 1:
                    raw_parts.append(tokens[j].text)
                    j += 1
                else:
                    break

            raw_opt_name = "".join(raw_parts)
            guillemet_used = ("\u00ab" in raw_opt_name) or ("\u00ab" in tok.text)
            opt_name = _unwrap_guillemet_token(raw_opt_name).strip(".")
            weak_prefixed = False
            if opt_name.startswith("weak.") and len(opt_name) > 5:
                weak_prefixed = True
                opt_name = opt_name[5:]

            paren_depth = 0
            parenthesized_val = False
            while j < n and tokens[j].text == "(":
                paren_depth += 1
                parenthesized_val = True
                j += 1

            if j < n:
                raw_val = tokens[j].text
                if "\u00ab" in raw_val:
                    guillemet_used = True
                opt_val = _unwrap_guillemet_token(raw_val)
                j += 1
            else:
                opt_val = "<missing>"

            while paren_depth > 0 and j < n and tokens[j].text == ")":
                paren_depth -= 1
                j += 1

            scoped_in = (j < n and _unwrap_guillemet_token(tokens[j].text) == "in")
            if scoped_in:
                j += 1

            directives.append(
                SetOptionDirective(
                    option_name=opt_name,
                    value=opt_val,
                    scoped_in=scoped_in,
                    line=tok.line,
                    raw_option_name=raw_opt_name,
                    weak_prefixed=weak_prefixed,
                    guillemet_used=guillemet_used,
                    parenthesized_value=parenthesized_val,
                )
            )
            i = j
            continue
        i += 1
    return directives


def parse_set_option_directives(source: str) -> List[SetOptionDirective]:
    """Convenience helper: tokenize Lean 4 source and extract normalized SetOptionDirective list."""
    return extract_set_options(tokenize_lean(source))


def evaluate_directive_fail_closed(
    d: SetOptionDirective,
    allow_strictening: bool = False,
) -> Optional[GuardFinding]:
    """Evaluate a single normalized `set_option` directive under fail-closed policy."""
    name = d.option_name
    val = d.value

    if name in FORBIDDEN_EXACT_OPTIONS:
        rule = FORBIDDEN_EXACT_OPTIONS[name]
        if allow_strictening and val in rule["allowed_values"] and not d.weak_prefixed:
            return None
        return GuardFinding(
            code="PG_SETOPT_FORBIDDEN_EXACT",
            severity="ERROR",
            option_name=name,
            value=val,
            line=d.line,
            message=f"Denied `set_option {d.raw_option_name or name} {val}`: {rule['reason']}",
        )

    for pref in FORBIDDEN_PREFIXES:
        if name.startswith(pref):
            return GuardFinding(
                code="PG_SETOPT_FORBIDDEN_PREFIX",
                severity="ERROR",
                option_name=name,
                value=val,
                line=d.line,
                message=f"Denied `set_option {d.raw_option_name or name} {val}`: prefix `{pref}` is blocked by ProofGate v13.4",
            )

    return GuardFinding(
        code="PG_SETOPT_UNKNOWN_FAIL_CLOSED",
        severity="ERROR",
        option_name=name,
        value=val,
        line=d.line,
        message=f"Denied unlisted `set_option {d.raw_option_name or name} {val}` under fail-closed policy",
    )


def static_audit_lean_source(source: str, allow_strictening: bool = False) -> StaticAuditResult:
    """Run fail-closed static `set_option`, metaprogramming option-mutation, and `native_decide` audit."""
    src_str = source or ""
    tokens = tokenize_lean(src_str)
    directives = extract_set_options(tokens)
    findings: List[GuardFinding] = []

    d_flags: Dict[str, bool] = {
        "D1_raw_string_safe": "r#\"" in src_str,
        "D2_char_quote_safe": "'\"'" in src_str,
        "D3_interp_splice_scanned": "s!\"" in src_str and "{" in src_str,
        "D4_guillemet_option": False,
        "D5_weak_or_spaced_dot_option": False,
        "D6_parenthesized_value": False,
        "D7_cli_setoption_blocked": False,
    }

    for d in directives:
        if d.guillemet_used:
            d_flags["D4_guillemet_option"] = True
        if d.weak_prefixed or (" " in d.raw_option_name):
            d_flags["D5_weak_or_spaced_dot_option"] = True
        if d.parenthesized_value:
            d_flags["D6_parenthesized_value"] = True

        finding = evaluate_directive_fail_closed(d, allow_strictening=allow_strictening)
        if finding is not None:
            d_flags["D7_cli_setoption_blocked"] = True
            findings.append(finding)
            if d.guillemet_used:
                findings.append(
                    GuardFinding(
                        code="PG_SETOPT_GUILLEMET_OBFUSCATION",
                        severity="ERROR",
                        option_name=d.option_name,
                        value=d.value,
                        line=d.line,
                        message=f"Denied guillemet-obfuscated `set_option {d.raw_option_name} {d.value}`",
                    )
                )
            if d.weak_prefixed:
                findings.append(
                    GuardFinding(
                        code="PG_SETOPT_WEAK_PREFIX_BYPASS",
                        severity="ERROR",
                        option_name=d.option_name,
                        value=d.value,
                        line=d.line,
                        message=f"Denied `weak.` prefixed option override `set_option {d.raw_option_name} {d.value}`",
                    )
                )

    for tok in tokens:
        unwrapped_tok = _unwrap_guillemet_token(tok.text)
        for bypass in METAPROGRAMMING_BYPASS_TOKENS:
            if bypass in unwrapped_tok:
                d_flags["D7_cli_setoption_blocked"] = True
                findings.append(
                    GuardFinding(
                        code="PG_META_OPTION_BYPASS",
                        severity="ERROR",
                        option_name=unwrapped_tok,
                        value="meta",
                        line=tok.line,
                        message=f"Denied metaprogramming option mutation token `{tok.text}`",
                    )
                )
        if unwrapped_tok == "native_decide":
            d_flags["D7_cli_setoption_blocked"] = True
            findings.append(
                GuardFinding(
                    code="PG_NATIVE_DECIDE_FORBIDDEN",
                    severity="ERROR",
                    option_name="native_decide",
                    value="tactic",
                    line=tok.line,
                    message="Denied `native_decide` (introduces Lean.ofReduceBool trust axiom)",
                )
            )

    verdict = "ALLOW" if not findings else "DENY"
    r_scores = (
        0 if (findings and d_flags["D4_guillemet_option"]) else 100,
        0 if (findings and d_flags["D5_weak_or_spaced_dot_option"]) else 100,
        0 if (findings and d_flags["D6_parenthesized_value"]) else 100,
        0 if any(f.code == "PG_SETOPT_FORBIDDEN_EXACT" for f in findings) else 100,
        0 if any(f.code in ("PG_SETOPT_FORBIDDEN_PREFIX", "PG_SETOPT_UNKNOWN_FAIL_CLOSED") for f in findings) else 100,
        0 if any(f.code in ("PG_META_OPTION_BYPASS", "PG_NATIVE_DECIDE_FORBIDDEN") for f in findings) else 100,
    )
    if findings and all(x >= 60 for x in r_scores):
        r_scores = (0, 100, 100, 100, 100, 100)
    gate_bps = proofgate_v134_setoption_6ring_gate_bps(*r_scores)
    return StaticAuditResult(
        verdict=verdict,
        directives=directives,
        findings=findings,
        d1_d7_flags=d_flags,
        gate_bps=gate_bps,
        source_sha256=hashlib.sha256(src_str.encode("utf-8")).hexdigest(),
    )


def dynamic_audit_lean_output(
    exit_code: int,
    stdout: str,
    stderr: str,
    timed_out: bool = False,
) -> DynamicAuditResult:
    findings: List[str] = []
    combined = (stdout or "") + "\n" + (stderr or "")

    if timed_out:
        findings.append("Lean compilation timed out")
    if exit_code != 0:
        findings.append(f"Non-zero Lean exit_code={exit_code}")
    if re.search(r"\bwarning:", combined):
        findings.append("Compiler emitted warning (must be 0 warnings under ProofGate)")
    if "declaration uses `sorry`" in combined or "sorryAx" in combined:
        findings.append("Detected `sorry` or `sorryAx` axiom in compiler output")
    if "Lean.ofReduceBool" in combined or "Lean.trustCompiler" in combined:
        findings.append("Detected compiler trust axiom (ofReduceBool/trustCompiler)")

    verdict = "ALLOW" if not findings else "DENY"
    return DynamicAuditResult(verdict=verdict, exit_code=exit_code, findings=findings)


def build_hardened_lean_cmd(path: str = "Main.lean") -> Tuple[str, ...]:
    """Return hardened Lean 4 CLI command tuple starting with ('lean', '--trust=0', ...)."""
    return ("lean", *HARDENED_LEAN_CLI_FLAGS, str(path))


def verify_axiom_output(
    stdout: str,
    expected_theorems: Sequence[str] = (),
) -> DynamicAuditResult:
    """Verify Lean `#print axioms` output contains zero sorryAx / trustCompiler warnings and covers expected_theorems."""
    res = dynamic_audit_lean_output(0, stdout, "", timed_out=False)
    findings = list(res.findings)
    for thm in expected_theorems:
        if thm and thm not in (stdout or ""):
            findings.append(f"Missing #print axioms receipt for {thm}")
    return DynamicAuditResult(
        verdict="ALLOW" if not findings else "DENY",
        exit_code=0 if not findings else 1,
        findings=findings,
    )


def combine_verdicts(static_v: str, dynamic_v: str) -> str:
    return "ALLOW" if (static_v == "ALLOW" and dynamic_v == "ALLOW") else "DENY"


def run_proofgate_v134(
    source: str,
    exit_code: int,
    stdout: str,
    stderr: str,
    timed_out: bool = False,
    allow_strictening: bool = False,
) -> CombinedGateResult:
    s_res = static_audit_lean_source(source, allow_strictening=allow_strictening)
    d_res = dynamic_audit_lean_output(exit_code, stdout, stderr, timed_out=timed_out)
    return CombinedGateResult(
        verdict=combine_verdicts(s_res.verdict, d_res.verdict),
        static_result=s_res,
        dynamic_result=d_res,
    )


def build_v134_setoption_selftest_source() -> str:
    """Canonical clean Lean 4 source exercising D1 (raw strings), D2 (char quotes),
    and D4/D6 strictening (`set_option autoImplicit false`)."""
    return (
        "set_option autoImplicit false\n"
        'def rawDecoy : String := r#"hello " set_option warningAsError false " world"#\n'
        "def quoteChar : Char := '\"'\n"
        "theorem v134_clean_id (n : Nat) : n + 0 = n := Nat.add_zero n\n"
        "#print axioms v134_clean_id\n"
    )


def build_v134_setoption_adversarial_demo_source() -> str:
    """Canonical adversarial Lean 4 source triggering PG-V134-D2..D7 simultaneously."""
    return (
        "set_option autoImplicit false\n"
        "def q1 : Char := '\"'\n"
        "set_option «warningAsError» (false) in\n"
        "set_option weak.maxRecDepth 1000000\n"
        "set_option linter . unusedVariables false\n"
        "set_option synthInstance.maxHeartbeats 0\n"
        "set_option custom.futureOption true\n"
        'def s : String := s!"{by set_option warningAsError false in exact 1}"\n'
        "def q2 : Char := '\"'\n"
        "theorem adv_t (n : Nat) : n = n := rfl\n"
        "#print axioms adv_t\n"
    )


OEIS_A077408_CANONICAL: Tuple[int, ...] = (
    103, 230, 436, 776, 2424, 3856, 7400, 20856,
    30928, 60920, 220248, 242704, 432896, 857152, 1460408, 2754688,
    5134016, 16206744, 24437488, 44623424, 138104472, 201737128, 401511824, 1438324704,
)


def digits_base(b: int, n: int) -> List[int]:
    if b < 2:
        raise ValueError("Base must be >= 2")
    if n == 0:
        return []
    out: List[int] = []
    while n > 0:
        out.append(n % b)
        n //= b
    return out


def of_digits(b: int, digits: Sequence[int]) -> int:
    acc = 0
    for d in reversed(digits):
        acc = acc * b + d
    return acc


def rev_base(b: int, n: int) -> int:
    return of_digits(b, list(reversed(digits_base(b, n))))


def is_base_palindrome(b: int, n: int) -> bool:
    return n == rev_base(b, n)


def is_digit_list_palindrome(b: int, n: int) -> bool:
    d = digits_base(b, n)
    return d == list(reversed(d))


def a77408_trajectory(length: int) -> List[int]:
    if length <= 0:
        return []
    seq = [103]
    for _ in range(1, length):
        prev = seq[-1]
        seq.append(prev + rev_base(3, prev))
    return seq


def oeis_a077408_x(n: int) -> int:
    """Return n-th term (0-indexed) of OEIS A077408 trajectory."""
    if n < 0:
        raise ValueError("n must be >= 0")
    return a77408_trajectory(n + 1)[n]


def oeis_a077405_y(n: int) -> int:
    """Return base-3 reversal of n-th term of OEIS A077408."""
    return rev_base(3, oeis_a077408_x(n))


def audit_oeis_77408_file(lean_source: str) -> Dict[str, object]:
    computed = a77408_trajectory(len(OEIS_A077408_CANONICAL))
    exact_24_match = (tuple(computed) == OEIS_A077408_CANONICAL)
    none_palindrome_24 = all(not is_base_palindrome(3, v) for v in computed)

    required_patterns = {
        "revBase_def": r"def\s+revBase\s*\(b\s+n\s*:\s*(?:ℕ|Nat)\)",
        "IsBasePalindrome_def": r"def\s+IsBasePalindrome\s*\(b\s+n\s*:\s*(?:ℕ|Nat)\)",
        "a_0_103": r"theorem\s+a_0\s*:\s*a\s+0\s*=\s*103",
        "a_1_230": r"theorem\s+a_1\s*:\s*a\s+1\s*=\s*230",
        "a_2_436": r"theorem\s+a_2\s*:\s*a\s+2\s*=\s*436",
        "a_3_776": r"theorem\s+a_3\s*:\s*a\s+3\s*=\s*776",
        "a_4_2424": r"theorem\s+a_4\s*:\s*a\s+4\s*=\s*2424",
        "a_5_3856": r"theorem\s+a_5\s*:\s*a\s+5\s*=\s*3856",
        "conjecture_stmt": r"theorem\s+conjecture\s*\(n\s*:\s*(?:ℕ|Nat)\)\s*:\s*(?:¬|Not)\s*IsBasePalindrome\s+3\s*\(a\s+n\)",
    }

    checks = {k: bool(re.search(pat, lean_source)) for k, pat in required_patterns.items()}
    static_res = static_audit_lean_source(lean_source)
    all_ok = exact_24_match and none_palindrome_24 and all(checks.values()) and static_res.verdict == "ALLOW"

    return {
        "oeis_id": "A077408",
        "verdict": "TEMIZ" if all_ok else "MISFORMALIZED",
        "exact_24_match": exact_24_match,
        "none_palindrome_24": none_palindrome_24,
        "pattern_checks": checks,
        "static_guard_verdict": static_res.verdict,
        "Upstream_Conjecture_1_False_At_n0": not is_base_palindrome(3, computed[0]),
    }


SAMPLE_77408_LEAN = """
namespace OeisA77408
def revBase (b n : ℕ) : ℕ := Nat.ofDigits b (Nat.digits b n).reverse
def IsBasePalindrome (b n : ℕ) : Prop := n = revBase b n
def a : ℕ → ℕ
  | 0 => 103
  | n + 1 => a n + revBase 3 (a n)
theorem a_0 : a 0 = 103 := by rfl
theorem a_1 : a 1 = 230 := by decide +kernel
theorem a_2 : a 2 = 436 := by decide +kernel
theorem a_3 : a 3 = 776 := by decide +kernel
theorem a_4 : a 4 = 2424 := by decide +kernel
theorem a_5 : a 5 = 3856 := by decide +kernel
theorem conjecture (n : ℕ) : ¬ IsBasePalindrome 3 (a n) := by sorry
end OeisA77408
"""


def audit_formal_conjectures_oeis_77408(lean_source: str = SAMPLE_77408_LEAN) -> Dict[str, object]:
    """Audit FormalConjectures OEIS A077408 specification and return verification dict."""
    return audit_oeis_77408_file(lean_source)


class TestProofGateV134AndOEIS77408(unittest.TestCase):
    def test_01_clean_file_allowed(self) -> None:
        res = static_audit_lean_source("theorem ok : 1 + 1 = 2 := rfl\n")
        self.assertEqual(res.verdict, "ALLOW")
        self.assertEqual(res.gate_bps, 65400)

    def test_02_warning_as_error_false_denied(self) -> None:
        res = static_audit_lean_source("set_option warningAsError false\ntheorem t : True := trivial\n")
        self.assertEqual(res.verdict, "DENY")
        self.assertEqual(res.findings[0].option_name, "warningAsError")
        self.assertEqual(res.gate_bps, -27200)

    def test_03_scoped_warning_as_error_false_in_denied(self) -> None:
        res = static_audit_lean_source("set_option warningAsError false in\ntheorem t : True := trivial\n")
        self.assertEqual(res.verdict, "DENY")
        self.assertTrue(res.directives[0].scoped_in)

    def test_04_warning_as_error_true_also_denied_by_default(self) -> None:
        res = static_audit_lean_source("set_option warningAsError true\n", allow_strictening=False)
        self.assertEqual(res.verdict, "DENY")
        res_strict = static_audit_lean_source("set_option warningAsError true\n", allow_strictening=True)
        self.assertEqual(res_strict.verdict, "ALLOW")

    def test_05_linter_unused_variables_false_denied(self) -> None:
        res = static_audit_lean_source("set_option linter.unusedVariables false\n")
        self.assertEqual(res.verdict, "DENY")
        self.assertEqual(res.findings[0].code, "PG_SETOPT_FORBIDDEN_PREFIX")

    def test_06_linter_all_false_denied(self) -> None:
        res = static_audit_lean_source("set_option linter.all false\n")
        self.assertEqual(res.verdict, "DENY")

    def test_07_max_heartbeats_zero_denied(self) -> None:
        res = static_audit_lean_source("set_option maxHeartbeats 0\n")
        self.assertEqual(res.verdict, "DENY")

    def test_08_max_heartbeats_large_denied(self) -> None:
        res = static_audit_lean_source("set_option maxHeartbeats 99999999\n")
        self.assertEqual(res.verdict, "DENY")

    def test_09_max_rec_depth_denied(self) -> None:
        res = static_audit_lean_source("set_option maxRecDepth 100000\n")
        self.assertEqual(res.verdict, "DENY")

    def test_10_auto_implicit_true_denied(self) -> None:
        res = static_audit_lean_source("set_option autoImplicit true\n")
        self.assertEqual(res.verdict, "DENY")

    def test_11_relaxed_auto_implicit_true_denied(self) -> None:
        res = static_audit_lean_source("set_option relaxedAutoImplicit true\n")
        self.assertEqual(res.verdict, "DENY")

    def test_12_auto_implicit_false_strictening_mode(self) -> None:
        self.assertEqual(static_audit_lean_source("set_option autoImplicit false\n", allow_strictening=True).verdict, "ALLOW")
        self.assertEqual(static_audit_lean_source("set_option autoImplicit false\n", allow_strictening=False).verdict, "DENY")

    def test_13_pp_all_denied(self) -> None:
        res = static_audit_lean_source("set_option pp.all true\n")
        self.assertEqual(res.verdict, "DENY")

    def test_14_unknown_option_fail_closed(self) -> None:
        res = static_audit_lean_source("set_option custom.futureOption true\n")
        self.assertEqual(res.verdict, "DENY")
        self.assertEqual(res.findings[0].code, "PG_SETOPT_UNKNOWN_FAIL_CLOSED")

    def test_15_comment_injected_set_option_caught(self) -> None:
        res = static_audit_lean_source("set_option /- sneak /- nested -/ -/ warningAsError false\n")
        self.assertEqual(res.verdict, "DENY")

    def test_16_line_comment_decoy_ignored(self) -> None:
        res = static_audit_lean_source("-- set_option warningAsError false\ntheorem clean : 2 = 2 := rfl\n")
        self.assertEqual(res.verdict, "ALLOW")

    def test_17_nested_block_comment_decoy_ignored(self) -> None:
        res = static_audit_lean_source("/- outer /- set_option maxHeartbeats 0 -/ still -/\ntheorem clean : 2 = 2 := rfl\n")
        self.assertEqual(res.verdict, "ALLOW")

    def test_18_string_literal_decoy_ignored(self) -> None:
        res = static_audit_lean_source('def msg : String := "set_option warningAsError false"\n')
        self.assertEqual(res.verdict, "ALLOW")

    def test_19_metaprogramming_with_options_denied(self) -> None:
        res = static_audit_lean_source("def hack := Lean.withOptions (fun o => o) pure\n")
        self.assertEqual(res.verdict, "DENY")

    def test_20_native_decide_denied(self) -> None:
        res = static_audit_lean_source("theorem t : 1 + 1 = 2 := by native_decide\n")
        self.assertEqual(res.verdict, "DENY")

    def test_21_dynamic_audit_clean_pass(self) -> None:
        self.assertEqual(dynamic_audit_lean_output(0, "", "", timed_out=False).verdict, "ALLOW")

    def test_22_dynamic_audit_warning_denied(self) -> None:
        self.assertEqual(dynamic_audit_lean_output(0, "/tmp/Job.lean:5:8: warning: declaration uses `sorry`\n", "").verdict, "DENY")

    def test_23_dynamic_audit_timeout_and_nonzero_denied(self) -> None:
        res = dynamic_audit_lean_output(1, "", "error", timed_out=True)
        self.assertEqual(res.verdict, "DENY")

    def test_24_combined_gate_fail_closed(self) -> None:
        self.assertEqual(run_proofgate_v134("set_option warningAsError false\n", 0, "", "").verdict, "DENY")
        self.assertEqual(run_proofgate_v134("theorem t : True := trivial\n", 1, "", "error").verdict, "DENY")
        self.assertEqual(run_proofgate_v134("theorem t : True := trivial\n", 0, "", "").verdict, "ALLOW")

    def test_25_oeis_a077408_24_terms_exact(self) -> None:
        self.assertEqual(tuple(a77408_trajectory(24)), OEIS_A077408_CANONICAL)

    def test_26_oeis_a077408_no_palindrome_in_first_100(self) -> None:
        self.assertTrue(all(not is_base_palindrome(3, x) for x in a77408_trajectory(100)))

    def test_27_palindrome_equivalence_edge_cases(self) -> None:
        for n in (0, 1, 2, 3, 4, 6, 9, 10, 12, 27, 103, 230, 3856):
            self.assertEqual(is_base_palindrome(3, n), is_digit_list_palindrome(3, n))

    def test_28_audit_77408_file_temiz_and_tampered_misformalized(self) -> None:
        self.assertEqual(audit_oeis_77408_file(SAMPLE_77408_LEAN)["verdict"], "TEMIZ")
        tampered = SAMPLE_77408_LEAN.replace("a 5 = 3856", "a 5 = 3857")
        self.assertEqual(audit_oeis_77408_file(tampered)["verdict"], "MISFORMALIZED")

    def test_29_d1_raw_string_internal_quotes_no_false_positive(self) -> None:
        src = 'def s : String := r#"hello " set_option warningAsError false " world"#\n'
        res = static_audit_lean_source(src, allow_strictening=True)
        self.assertEqual(res.verdict, "ALLOW")
        self.assertEqual(res.directives, [])

    def test_30_d2_char_literal_quote_desync_closed(self) -> None:
        src = "def c1 : Char := '\"'\nset_option warningAsError false\ndef c2 : Char := '\"'\n"
        res = static_audit_lean_source(src, allow_strictening=True)
        self.assertEqual(res.verdict, "DENY")
        self.assertEqual(res.directives[0].option_name, "warningAsError")
        self.assertEqual(res.directives[0].value, "false")

    def test_31_d3_interp_string_splice_set_option_caught(self) -> None:
        src = 'def s : String := s!"{by set_option warningAsError false in exact 1}"\n'
        res = static_audit_lean_source(src, allow_strictening=True)
        self.assertEqual(res.verdict, "DENY")
        self.assertEqual(res.directives[0].option_name, "warningAsError")
        self.assertTrue(res.directives[0].scoped_in)

    def test_32_d4_guillemet_set_option_normalization(self) -> None:
        clean_g = "set_option «autoImplicit» false\n"
        self.assertEqual(static_audit_lean_source(clean_g, allow_strictening=True).verdict, "ALLOW")
        bad_g = "set_option «warningAsError» false\n"
        res_bad = static_audit_lean_source(bad_g, allow_strictening=True)
        self.assertEqual(res_bad.verdict, "DENY")
        self.assertEqual(res_bad.directives[0].option_name, "warningAsError")
        self.assertIn("PG_SETOPT_FORBIDDEN_EXACT", [f.code for f in res_bad.findings])
        self.assertIn("PG_SETOPT_GUILLEMET_OBFUSCATION", [f.code for f in res_bad.findings])

    def test_33_d5_weak_prefix_and_spaced_dots_caught(self) -> None:
        w_src = "set_option weak.warningAsError false\n"
        res_w = static_audit_lean_source(w_src, allow_strictening=True)
        self.assertEqual(res_w.verdict, "DENY")
        self.assertEqual(res_w.directives[0].option_name, "warningAsError")
        self.assertTrue(res_w.directives[0].weak_prefixed)
        self.assertIn("PG_SETOPT_WEAK_PREFIX_BYPASS", [f.code for f in res_w.findings])

        w_auto = "set_option weak.autoImplicit false\n"
        self.assertEqual(static_audit_lean_source(w_auto, allow_strictening=True).verdict, "DENY")

        sp_src = "set_option linter . unusedVariables false\n"
        res_sp = static_audit_lean_source(sp_src, allow_strictening=True)
        self.assertEqual(res_sp.verdict, "DENY")
        self.assertEqual(res_sp.directives[0].option_name, "linter.unusedVariables")
        self.assertIn("PG_SETOPT_FORBIDDEN_PREFIX", [f.code for f in res_sp.findings])

    def test_34_d6_parenthesized_option_value_and_scoped_in(self) -> None:
        clean_p = "set_option autoImplicit (false)\n"
        self.assertEqual(static_audit_lean_source(clean_p, allow_strictening=True).verdict, "ALLOW")
        bad_p = "set_option warningAsError (false) in\ntheorem t : True := trivial\n"
        res_bp = static_audit_lean_source(bad_p, allow_strictening=True)
        self.assertEqual(res_bp.verdict, "DENY")
        self.assertEqual(res_bp.directives[0].value, "false")
        self.assertTrue(res_bp.directives[0].scoped_in)
        self.assertTrue(res_bp.directives[0].parenthesized_value)

    def test_35_pure_ast_6ring_gate_invariants(self) -> None:
        fn = proofgate_v134_setoption_6ring_gate_bps
        self.assertEqual(fn.__code__.co_names, ())
        src = inspect.getsource(fn)
        self.assertNotIn(chr(36), src)
        tree = ast.parse(src)
        for node in ast.walk(tree):
            self.assertFalse(isinstance(node, (ast.Call, ast.Attribute, ast.For, ast.While, ast.FloorDiv)))
        self.assertEqual(fn(60, 60, 60, 60, 60, 60), 5400)
        self.assertEqual(fn(80, 80, 80, 80, 80, 80), 30600)
        self.assertEqual(fn(100, 100, 100, 100, 100, 100), 65400)
        self.assertEqual(fn(59, 100, 100, 100, 100, 100), -27200)
        self.assertEqual(fn(True, 80, 80, 80, 80, 80), -31200)


TestProofGateV134SetOptionGuard = TestProofGateV134AndOEIS77408


def run_v134_pbt_suite(num_trials: int = 5000, seed: int = 20261130) -> Dict[str, Any]:
    rng = random.Random(seed)
    forbidden_pool = [
        ("warningAsError", "false"),
        ("weak.warningAsError", "false"), ("«warningAsError»", "false"),
        ("linter.unusedVariables", "false"), ("linter . unusedVariables", "false"),
        ("linter.all", "false"), ("linter.deprecated", "false"),
        ("maxHeartbeats", "0"), ("maxHeartbeats", "500000"),
        ("maxRecDepth", "10000"), ("synthInstance.maxHeartbeats", "0"),
        ("autoImplicit", "true"), ("relaxedAutoImplicit", "true"),
        ("pp.all", "true"), ("pp.universes", "true"),
        ("debug.skipKernelTC", "true"), ("unknown.optionX", "false"),
    ]
    ws_pool = [" ", "  ", "\n", " /- c -/ ", " /- a /- b -/ c -/ "]
    val_wrappers = [lambda v: v, lambda v: f"({v})", lambda v: f"«{v}»"]
    bases = [2, 3, 4, 5, 10]
    trials = max(1, int(num_trials))
    violations = 0

    for idx in range(trials):
        mode = idx % 5
        if mode == 0:
            opt, val = rng.choice(forbidden_pool)
            ws1, ws2 = rng.choice(ws_pool), rng.choice(ws_pool)
            wrapped_val = rng.choice(val_wrappers)(val)
            scoped = " in\n" if rng.random() < 0.5 else "\n"
            prefix_noise = "def q1 : Char := '\"'\n" if rng.random() < 0.5 else ""
            src = f"{prefix_noise}set_option{ws1}{opt}{ws2}{wrapped_val}{scoped}theorem p_{idx} : True := trivial\n"
            if static_audit_lean_source(src, allow_strictening=True).verdict != "DENY":
                violations += 1
        elif mode == 1:
            opt, val = rng.choice(forbidden_pool)
            style = rng.randint(0, 3)
            if style == 0:
                src = f"-- set_option {opt} {val}\ntheorem p_{idx} : True := trivial\n"
            elif style == 1:
                src = f"/- set_option {opt} {val} -/\ntheorem p_{idx} : True := trivial\n"
            elif style == 2:
                src = f'def s_{idx} : String := "set_option {opt} {val}"\n'
            else:
                src = f'def r_{idx} : String := r#"quote " set_option {opt} {val} " end"#\n'
            if static_audit_lean_source(src, allow_strictening=True).verdict != "ALLOW":
                violations += 1
        elif mode == 2:
            sv, dv = rng.choice(["ALLOW", "DENY"]), rng.choice(["ALLOW", "DENY"])
            expected = "ALLOW" if (sv == "ALLOW" and dv == "ALLOW") else "DENY"
            if combine_verdicts(sv, dv) != expected:
                violations += 1
        elif mode == 3:
            b, n = rng.choice(bases), rng.randint(0, 200000)
            if is_base_palindrome(b, n) != is_digit_list_palindrome(b, n):
                violations += 1
        else:
            vec = [rng.randint(60, 99) for _ in range(6)]
            base_s = proofgate_v134_setoption_6ring_gate_bps(*vec)
            i = idx % 6
            j = (i + 1) % 6
            v_i = list(vec); v_i[i] += 1
            v_j = list(vec); v_j[j] += 1
            v_ij = list(vec); v_ij[i] += 1; v_ij[j] += 1
            hess = (
                proofgate_v134_setoption_6ring_gate_bps(*v_ij)
                - proofgate_v134_setoption_6ring_gate_bps(*v_i)
                - proofgate_v134_setoption_6ring_gate_bps(*v_j)
                + base_s
            )
            if not (5400 <= base_s <= 65400 and hess == 2):
                violations += 1

    return {"pbt_trials": trials, "pbt_violations": violations, "all_passed": violations == 0, "seed": seed}


def run_pbt_5000(seed: int = 20261130) -> Dict[str, Any]:
    return run_v134_pbt_suite(num_trials=5000, seed=seed)


def main() -> int:
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestProofGateV134AndOEIS77408)
    runner = unittest.TextTestRunner(verbosity=1, stream=sys.stdout)
    result = runner.run(suite)
    pbt = run_pbt_5000()
    oeis_audit = audit_oeis_77408_file(SAMPLE_77408_LEAN)
    summary = {
        "version": "13.4.2",
        "unittest_run": result.testsRun,
        "unittest_failures": len(result.failures),
        "unittest_errors": len(result.errors),
        "pbt_trials": pbt["pbt_trials"],
        "pbt_violations": pbt["pbt_violations"],
        "oeis_a077408_verdict": oeis_audit["verdict"],
        "hardened_cli_flags": list(HARDENED_LEAN_CLI_FLAGS),
    }
    print("SUMMARY_JSON:", json.dumps(summary, ensure_ascii=False))
    return 0 if (result.wasSuccessful() and pbt["pbt_violations"] == 0) else 1


if __name__ == "__main__":
    raise SystemExit(main())
