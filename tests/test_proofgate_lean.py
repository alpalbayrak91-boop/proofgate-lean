# SPDX-License-Identifier: MIT
"""End-to-end unit and CLI/SARIF tests for standalone proofgate-lean."""

from __future__ import annotations

import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from proofgate_lean import (
    __version__,
    check_lean_source,
    iter_lean_attribute_entries,
    scan_lean_transitive_imports,
)
from proofgate_lean.cli import main


class TestProofgateLean(unittest.TestCase):
    def test_version(self) -> None:
        self.assertEqual(__version__, "0.1.0")

    def test_compound_and_multiline_command_elab_rejected(self) -> None:
        for snippet in (
            "@[inline, command_elab myCmd]\ndef s : Nat := 1\n",
            "@[\n  inline,\n  command_elab myCmd\n]\ndef s : Nat := 1\n",
            "@[simp [Nat.add_comm], command_elab myCmd]\ndef s : Nat := 1\n",
            "local attribute [\n  inline,\n  term_elab myTerm\n] helper\n",
            "@[inline, \u00abcommand_elab\u00bb myCmd]\ndef s : Nat := 1\n",
            "@[inline, local tactic myTac]\ndef s : Nat := 1\n",
        ):
            src = "set_option autoImplicit false\ndef helper : Nat := 0\n" + snippet + "theorem ok (n : Nat) : n = n := rfl\n"
            res = check_lean_source(src, require_print_axioms=False, strict=True)
            self.assertEqual(res.verdict, "REJECT", msg=snippet)
            self.assertIn("REJECT_METAPROG_KERNEL_EXPANSION", res.violations, msg=snippet)

    def test_nested_bracket_extern_rejected(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "@[simp [Nat.add_comm],\n"
            "  extern \"c_evil\"]\n"
            "def sneak (n : Nat) : Nat := n\n"
            "theorem ok (n : Nat) : n = n := rfl\n"
        )
        res = check_lean_source(src, require_print_axioms=False, strict=True)
        self.assertEqual(res.verdict, "REJECT")
        self.assertIn("REJECT_UNSAFE_LEAN_ATTRIBUTE", res.violations)

    def test_benign_compound_and_multiline_attributes_accepted(self) -> None:
        src = (
            "set_option autoImplicit false\n"
            "@[inline, simp]\n"
            "def command_elab_helper (n : Nat) : Nat := n\n"
            "@[\n"
            "  inline,\n"
            "  simp [Nat.add_comm, command_elab_helper]\n"
            "]\n"
            "theorem ok (n : Nat) : command_elab_helper n = n := rfl\n"
            "attribute [-simp] command_elab_helper\n"
        )
        res = check_lean_source(src, require_print_axioms=False, strict=True)
        self.assertEqual(res.verdict, "ACCEPT", msg=str(res.violations))
        heads = [h for h, _s, _e in iter_lean_attribute_entries(src)]
        self.assertEqual(heads, ["inline", "simp", "inline", "simp"])

    def test_strict_no_print_axioms_semantics(self) -> None:
        good = "set_option autoImplicit false\ntheorem ok (n : Nat) : n = n := rfl\n"
        self.assertEqual(check_lean_source(good, require_print_axioms=False, strict=True).verdict, "ACCEPT")
        bad_auto = "set_option autoImplicit true\ntheorem ok (n : Nat) : n = n := rfl\n"
        res_auto = check_lean_source(bad_auto, require_print_axioms=False, strict=True)
        self.assertEqual(res_auto.verdict, "REJECT")
        self.assertIn("REJECT_MISSING_AUTO_IMPLICIT_FALSE", res_auto.violations)

    def test_cli_transitive_import_and_sarif_output(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "GoodHelper.lean").write_text(
                "set_option autoImplicit false\n@[inline, simp]\ndef h (n : Nat) : Nat := n\n",
                encoding="utf-8",
            )
            good_main = root / "GoodMain.lean"
            good_main.write_text(
                "import GoodHelper\nset_option autoImplicit false\ntheorem ok (n : Nat) : h n = n := rfl\n",
                encoding="utf-8",
            )
            sarif_ok = root / "ok.sarif"
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = main(["check", str(good_main), "--strict", "--no-print-axioms", "--sarif-out", str(sarif_ok)])
            self.assertEqual(rc, 0, msg=buf.getvalue())
            doc_ok = json.loads(sarif_ok.read_text(encoding="utf-8"))
            self.assertEqual(doc_ok["version"], "2.1.0")
            self.assertEqual(doc_ok["runs"][0]["results"], [])

            (root / "BadHelper.lean").write_text(
                "set_option autoImplicit false\n@[inline, command_elab sneaky]\ndef s : Nat := 1\n",
                encoding="utf-8",
            )
            bad_main = root / "BadMain.lean"
            bad_main.write_text(
                "import BadHelper\nset_option autoImplicit false\ntheorem ok (n : Nat) : n = n := rfl\n",
                encoding="utf-8",
            )
            buf2 = io.StringIO()
            with redirect_stdout(buf2):
                rc2 = main(["check", str(bad_main), "--strict", "--no-print-axioms", "--format", "sarif"])
            self.assertEqual(rc2, 1)
            doc_bad = json.loads(buf2.getvalue())
            self.assertEqual(doc_bad["version"], "2.1.0")
            self.assertGreaterEqual(len(doc_bad["runs"][0]["results"]), 1)
            # Verify direct scanner API also rejects
            rep = scan_lean_transitive_imports(bad_main, entry_source=bad_main.read_text(encoding="utf-8"), project_root=root, check_kwargs={"strict": True})
            self.assertEqual(rep["verdict"], "REJECT")


if __name__ == "__main__":
    unittest.main()
