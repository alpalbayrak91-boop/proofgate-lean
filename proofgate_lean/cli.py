# SPDX-License-Identifier: MIT
"""CLI for proofgate-lean: Lean 4 pre-build policy gate, transitive import scanner, and SARIF 2.1.0 exporter."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence

from . import __version__
from .lean_gate import HARDENED_LEAN_CLI_FLAGS, check_lean_source
from .lean_import_scanner import scan_lean_transitive_imports
from .sarif_export import export_sarif, findings_from_gate_result


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="proofgate-lean",
        description="Lean 4 pre-build static policy gate with transitive local import scanning and SARIF 2.1.0 output.",
    )
    parser.add_argument("--version", action="version", version=f"proofgate-lean {__version__}")
    sub = parser.add_subparsers(dest="cmd")

    p_check = sub.add_parser(
        "check",
        help="Audit a Lean 4 source file (and its local transitive imports by default).",
    )
    p_check.add_argument("path", type=Path, help="Path to the Lean 4 (.lean) file to check.")
    p_check.add_argument(
        "--strict",
        action="store_true",
        help="Enforce strict policy (autoImplicit false, vacuity, metaprogramming/elaborator rejection).",
    )
    p_check.add_argument(
        "--no-print-axioms",
        action="store_true",
        help="Do not require #print axioms lines in the target file (keeps all other strict checks active).",
    )
    p_check.add_argument(
        "--auto-implicit-false",
        action="store_true",
        help="Require explicit 'set_option autoImplicit false' in the source file.",
    )
    p_check.add_argument(
        "--no-vacuity",
        action="store_true",
        help="Disable vacuous hypothesis detection.",
    )
    p_check.add_argument(
        "--no-v134-setoption",
        action="store_true",
        help="Disable Lean set_option downgrade guard.",
    )
    p_check.add_argument(
        "--no-g30-polarity-junk",
        action="store_true",
        help="Disable G30 polarity/junk guard checks.",
    )
    p_check.add_argument(
        "--check-spec-bridge",
        action="store_true",
        help="Enable SpecBridge orphan Bool-proxy audit (requires declarative non-Bool Prop sink).",
    )
    p_check.add_argument(
        "--no-scan-imports",
        action="store_true",
        help="Disable transitive local import scanning (scans local imports by default).",
    )
    p_check.add_argument(
        "--project-root",
        type=Path,
        default=None,
        help="Explicit Lean project root for resolving local imports (defaults to lakefile ancestor or file dir).",
    )
    p_check.add_argument(
        "--max-import-depth",
        type=int,
        default=16,
        help="Maximum transitive import depth (default: 16).",
    )
    p_check.add_argument(
        "--max-import-files",
        type=int,
        default=256,
        help="Maximum local imported Lean files to scan (default: 256).",
    )
    p_check.add_argument(
        "--require-all-imports-resolved",
        action="store_true",
        help="Fail closed if any non-stdlib/non-Mathlib import cannot be resolved locally.",
    )
    p_check.add_argument(
        "--format",
        choices=("text", "json", "sarif"),
        default="json",
        help="Output format on stdout (default: json).",
    )
    p_check.add_argument(
        "--sarif-out",
        type=Path,
        default=None,
        help="Optional path to also write a SARIF 2.1.0 report file.",
    )
    return parser


def _format_text(payload: Dict[str, Any], path: Path) -> str:
    verdict = str(payload.get("verdict", "REJECT"))
    primary = str(payload.get("primary_code", ""))
    lines = [f"{path}: {verdict} ({primary})"]
    for finding in payload.get("findings") or []:
        code = finding.get("code", "UNKNOWN")
        line = finding.get("line", 1)
        msg = finding.get("message", "")
        uri = finding.get("artifact_uri") or str(path)
        lines.append(f"  {uri}:{line}: [{code}] {msg}")
    return "\n".join(lines)


def _emit_output(
    out_payload: Dict[str, Any],
    target: Path,
    args: argparse.Namespace,
    *,
    source: str = "",
    source_by_uri: Optional[Dict[str, str]] = None,
) -> int:
    sarif_obj: Optional[Dict[str, Any]] = None
    if args.format == "sarif" or args.sarif_out is not None:
        sarif_findings = findings_from_gate_result(
            out_payload,
            artifact_uri=str(target),
            source=source,
            source_by_uri=source_by_uri,
        )
        sarif_obj = export_sarif(
            sarif_findings,
            tool_version=__version__,
        )
        if args.sarif_out is not None:
            args.sarif_out.parent.mkdir(parents=True, exist_ok=True)
            args.sarif_out.write_text(json.dumps(sarif_obj, indent=2) + chr(10), encoding="utf-8")

    if args.format == "sarif" and sarif_obj is not None:
        print(json.dumps(sarif_obj, indent=2))
    elif args.format == "text":
        print(_format_text(out_payload, target))
    else:
        print(json.dumps(out_payload, indent=2))

    return 0 if out_payload.get("verdict") == "ACCEPT" else 1


def _run_check(args: argparse.Namespace) -> int:
    target: Path = args.path
    try:
        src = target.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        err_payload: Dict[str, Any] = {
            "verdict": "REJECT",
            "primary_code": "REJECT_FILE_READ_ERROR",
            "violations": ["REJECT_FILE_READ_ERROR"],
            "findings": [{"code": "REJECT_FILE_READ_ERROR", "message": str(exc), "line": 1}],
        }
        return _emit_output(err_payload, target, args)

    check_kwargs: Dict[str, Any] = {
        "require_auto_implicit_false": bool(args.auto_implicit_false) or bool(args.strict),
        "check_vacuity": not bool(args.no_vacuity),
        "check_g30_polarity_junk": not bool(args.no_g30_polarity_junk),
        "check_v134_setoption": not bool(args.no_v134_setoption),
        "check_spec_bridge": bool(args.check_spec_bridge),
        "lean_cli_flags": HARDENED_LEAN_CLI_FLAGS,
        "auto_implicit_enforced_by_cli": False,
        "strict": bool(args.strict),
    }
    res = check_lean_source(
        src,
        require_print_axioms=not bool(args.no_print_axioms),
        **check_kwargs,
    )
    out_payload: Dict[str, Any] = res.to_dict()
    source_by_uri: Optional[Dict[str, str]] = None

    if not bool(args.no_scan_imports):
        imp_rep = scan_lean_transitive_imports(
            target,
            entry_source=src,
            project_root=args.project_root,
            max_depth=int(args.max_import_depth),
            max_files=int(args.max_import_files),
            require_all_imports_resolved=bool(args.require_all_imports_resolved),
            check_kwargs=check_kwargs,
        )
        source_by_uri = dict(imp_rep.pop("source_by_uri", {}) or {})
        out_payload["import_scan"] = imp_rep
        if imp_rep.get("verdict") != "ACCEPT":
            out_payload["verdict"] = "REJECT"
            imp_violations = [str(v) for v in (imp_rep.get("violations") or [])]
            out_payload["violations"] = sorted(set([*(out_payload.get("violations") or []), *imp_violations]))
            if res.verdict == "ACCEPT" and imp_rep.get("primary_code"):
                out_payload["primary_code"] = str(imp_rep["primary_code"])
            out_payload["findings"] = [*(out_payload.get("findings") or []), *(imp_rep.get("findings") or [])]

    return _emit_output(out_payload, target, args, source=src, source_by_uri=source_by_uri)


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_parser()
    args = parser.parse_args(list(argv) if argv is not None else None)
    if args.cmd == "check":
        return _run_check(args)
    parser.print_help()
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
