# SPDX-License-Identifier: MIT
"""proofgate-lean: Standalone Lean 4 pre-build static policy gate with transitive import scanning and SARIF 2.1.0."""

from __future__ import annotations

from .lean_gate import (
    HARDENED_LEAN_CLI_FLAGS,
    LeanGateResult,
    check_lean_source,
    iter_lean_attribute_entries,
)
from .lean_import_scanner import scan_lean_transitive_imports
from .sarif_export import export_sarif, findings_from_gate_result

__version__ = "0.1.1"

__all__ = [
    "__version__",
    "HARDENED_LEAN_CLI_FLAGS",
    "LeanGateResult",
    "check_lean_source",
    "export_sarif",
    "findings_from_gate_result",
    "iter_lean_attribute_entries",
    "scan_lean_transitive_imports",
]
