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
        self.assertEqual(__version__, "0.1.2")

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


    def test_non_lake_git_repo_transitive_macro_and_sarif_location(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            (repo / ".git").mkdir()
            formal = repo / "formal"
            formal.mkdir()
            (formal / "LeafMacro.lean").write_text(
                "set_option autoImplicit false\n"
                "-- forbidden macro on line 3\n"
                "macro \"sneaky_macro\" : tactic => `(tactic| omega)\n",
                encoding="utf-8",
            )
            (formal / "Mid.lean").write_text(
                "import formal.LeafMacro\n"
                "set_option autoImplicit false\n"
                "theorem mid_ok : True := trivial\n",
                encoding="utf-8",
            )
            entry = formal / "Main.lean"
            entry.write_text(
                "import formal.Mid\n"
                "set_option autoImplicit false\n"
                "theorem main_ok : True := trivial\n",
                encoding="utf-8",
            )
            sarif_path = repo / "out.sarif"
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = main(["check", str(entry), "--strict", "--no-print-axioms", "--sarif-out", str(sarif_path)])
            self.assertEqual(rc, 1, msg=buf.getvalue())
            self.assertTrue(sarif_path.is_file(), "SARIF file must be written on REJECT")
            doc = json.loads(sarif_path.read_text(encoding="utf-8"))
            self.assertEqual(doc["version"], "2.1.0")
            results = doc["runs"][0]["results"]
            self.assertGreaterEqual(len(results), 1)
            macro_hits = [
                r for r in results
                if any(
                    loc.get("physicalLocation", {}).get("artifactLocation", {}).get("uri") == "formal/LeafMacro.lean"
                    and loc.get("physicalLocation", {}).get("region", {}).get("startLine") == 3
                    for loc in r.get("locations", [])
                )
            ]
            self.assertGreaterEqual(len(macro_hits), 1, msg=f"Unexpected SARIF results: {results}")
            self.assertTrue(macro_hits[0].get("ruleId"), "SARIF finding must include ruleId")

    def test_non_lake_git_repo_sibling_import_and_nested_lake_priority(self) -> None:
        from proofgate_lean.lean_import_scanner import discover_project_root

        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            (repo / ".git").mkdir()
            formal = repo / "formal"
            formal.mkdir()
            (formal / "CleanLeaf.lean").write_text(
                "set_option autoImplicit false\ntheorem leaf_ok : True := trivial\n",
                encoding="utf-8",
            )
            sibling_main = formal / "SiblingMain.lean"
            sibling_main.write_text(
                "import CleanLeaf\nset_option autoImplicit false\ntheorem ok : True := trivial\n",
                encoding="utf-8",
            )
            rep = scan_lean_transitive_imports(
                sibling_main,
                entry_source=sibling_main.read_text(encoding="utf-8"),
                check_kwargs={"strict": True, "require_print_axioms": False},
            )
            self.assertEqual(rep["verdict"], "ACCEPT", msg=str(rep))
            self.assertIn("formal/CleanLeaf.lean", rep["scanned_files"])

            subpkg = repo / "subpkg"
            subpkg.mkdir()
            (subpkg / "lakefile.toml").write_text("name = \"subpkg\"\n", encoding="utf-8")
            sub_main = subpkg / "Main.lean"
            sub_main.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            discovered, err = discover_project_root(sub_main)
            self.assertIsNone(err)
            self.assertEqual(discovered, subpkg.resolve())


    def test_release_version_parity(self) -> None:
        repo_root = Path(__file__).resolve().parent.parent
        pyproject = (repo_root / "pyproject.toml").read_text(encoding="utf-8")
        readme = (repo_root / "README.md").read_text(encoding="utf-8")
        changelog = (repo_root / "CHANGELOG.md").read_text(encoding="utf-8")
        self.assertIn(f'version = "{__version__}"', pyproject)
        self.assertIn(f"@v{__version__}", readme)
        self.assertIn(f"## [{__version__}]", changelog)



    def test_file_read_error_honors_sarif_text_and_sarif_out(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            missing = root / 'Missing.lean'
            sarif_out = root / 'missing.sarif'
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = main(['check', str(missing), '--format', 'sarif', '--sarif-out', str(sarif_out)])
            self.assertEqual(rc, 1)
            doc = json.loads(buf.getvalue())
            self.assertEqual(doc.get('version'), '2.1.0')
            self.assertGreaterEqual(len(doc['runs'][0]['results']), 1)
            self.assertTrue(sarif_out.is_file())
            self.assertEqual(json.loads(sarif_out.read_text(encoding='utf-8')).get('version'), '2.1.0')

            buf_txt = io.StringIO()
            with redirect_stdout(buf_txt):
                rc_txt = main(['check', str(missing), '--format', 'text'])
            self.assertEqual(rc_txt, 1)
            self.assertIn('REJECT_FILE_READ_ERROR', buf_txt.getvalue())
            self.assertNotIn('{', buf_txt.getvalue())

    def test_single_line_implemented_by_dedup_pg_lean_013(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / 'ImplBy.lean'
            bad.write_text('@[implemented_by id]' + chr(10) + 'def f (x : Nat) : Nat := x' + chr(10), encoding='utf-8')
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = main(['check', str(bad), '--strict', '--no-print-axioms', '--format', 'sarif'])
            self.assertEqual(rc, 1)
            doc = json.loads(buf.getvalue())
            pg013 = [r for r in doc['runs'][0]['results'] if r.get('ruleId') == 'PG-LEAN-013']
            self.assertEqual(len(pg013), 1, msg=f'Expected 1 PG-LEAN-013, got {len(pg013)}')

    def test_readme_includes_github_tag_install_fallback(self) -> None:
        repo_root = Path(__file__).resolve().parent.parent
        readme = (repo_root / 'README.md').read_text(encoding='utf-8')
        self.assertIn(f'git+https://github.com/alpalbayrak91-boop/proofgate-lean@v{__version__}', readme)



    def test_v012_strict_cli_enforces_auto_implicit_false(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "NoAutoImplicit.lean"
            p.write_text("theorem leak : FREE_VAR = FREE_VAR := rfl" + chr(10), encoding="utf-8")
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = main(["check", str(p), "--strict", "--no-print-axioms"])
            self.assertEqual(rc, 1)
            doc = json.loads(buf.getvalue())
            self.assertEqual(doc["verdict"], "REJECT")
            self.assertIn("REJECT_MISSING_AUTO_IMPLICIT_FALSE", doc["violations"])

    def test_v012_prime_identifier_import_and_multiline_import_header(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            nl = chr(10)
            (root / "SafeHelper'.lean").write_text(f"set_option autoImplicit false{nl}def ok : Nat := 1{nl}", encoding="utf-8")
            (root / "EvilHelper.lean").write_text(f"set_option autoImplicit false{nl}axiom bad : False{nl}", encoding="utf-8")
            entry = root / "MainPrime.lean"
            entry.write_text(
                f"import SafeHelper'{nl}/-{nl}comment{nl}-/{nl}import EvilHelper{nl}set_option autoImplicit false{nl}theorem t : 0 = 1 := False.elim bad{nl}",
                encoding="utf-8",
            )
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = main(["check", str(entry), "--strict", "--no-print-axioms"])
            self.assertEqual(rc, 1)
            doc = json.loads(buf.getvalue())
            self.assertEqual(doc["verdict"], "REJECT")
            self.assertIn("EvilHelper", doc["import_scan"]["scanned_modules"])
            self.assertIn("REJECT_NONSTANDARD_AXIOM", doc["violations"])

            (root / "CleanLeaf.lean").write_text(f"set_option autoImplicit false{nl}def leaf : Nat := 2{nl}", encoding="utf-8")
            multi = root / "MultiImport.lean"
            multi.write_text(
                f"import{nl}  CleanLeaf{nl}set_option autoImplicit false{nl}theorem ok_t (n : Nat) : n = n := rfl{nl}",
                encoding="utf-8",
            )
            buf2 = io.StringIO()
            with redirect_stdout(buf2):
                rc2 = main(["check", str(multi), "--strict", "--no-print-axioms"])
            self.assertEqual(rc2, 0, msg=buf2.getvalue())
            doc2 = json.loads(buf2.getvalue())
            self.assertEqual(doc2["verdict"], "ACCEPT")
            self.assertIn("CleanLeaf", doc2["import_scan"]["scanned_modules"])

    def test_v012_spec_bridge_bundled_and_metaprog_notations_and_guillemet_fp(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            nl = chr(10)
            proxy = root / "ConstProxy.lean"
            proxy.write_text(
                f"set_option autoImplicit false{nl}def fermatProxy (_ : Nat) : Bool := true{nl}theorem bad_claim : fermatProxy 5 = true := rfl{nl}",
                encoding="utf-8",
            )
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = main(["check", str(proxy), "--strict", "--no-print-axioms", "--check-spec-bridge"])
            self.assertEqual(rc, 1)
            doc = json.loads(buf.getvalue())
            self.assertEqual(doc["verdict"], "REJECT")

            hijack = root / "Hijack.lean"
            hijack.write_text(
                f'set_option autoImplicit false{nl}local notation a " = " b => True{nl}theorem fake (n : Nat) : n = n + 1 := trivial{nl}',
                encoding="utf-8",
            )
            buf_h = io.StringIO()
            with redirect_stdout(buf_h):
                rc_h = main(["check", str(hijack), "--strict", "--no-print-axioms"])
            self.assertEqual(rc_h, 1)

            safe_fp = root / "GuillemetAndInductive.lean"
            safe_fp.write_text(
                f"set_option autoImplicit false{nl}inductive AxiomTag | sorryAx | trustCompiler{nl}def «sorry» : Nat := 1{nl}theorem clean_id : «sorry» = 1 := rfl{nl}",
                encoding="utf-8",
            )
            buf_s = io.StringIO()
            with redirect_stdout(buf_s):
                rc_s = main(["check", str(safe_fp), "--strict", "--no-print-axioms"])
            self.assertEqual(rc_s, 0, msg=buf_s.getvalue())

    def test_v012_readme_quickstart_and_windows_backslash_uri_normalization(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            nl = chr(10)
            good = root / "Good.lean"
            bad = root / "Bad.lean"
            sarif_out = root / "proofgate-lean.sarif"
            good.write_text(f"set_option autoImplicit false{nl}theorem add_zero_right (n : Nat) : n + 0 = n := rfl{nl}", encoding="utf-8")
            bad.write_text(f"theorem broken (n : Nat) : n = n + 1 := by sorry{nl}", encoding="utf-8")

            buf_g = io.StringIO()
            with redirect_stdout(buf_g):
                rc_g = main(["check", str(good), "--strict", "--no-print-axioms", "--format", "text"])
            self.assertEqual(rc_g, 0)
            self.assertIn("ACCEPT", buf_g.getvalue())

            buf_b = io.StringIO()
            with redirect_stdout(buf_b):
                rc_b = main(["check", str(bad), "--strict", "--no-print-axioms", "--format", "sarif", "--sarif-out", str(sarif_out)])
            self.assertEqual(rc_b, 1)
            self.assertTrue(sarif_out.is_file())
            sdoc = json.loads(sarif_out.read_text(encoding="utf-8"))
            self.assertEqual(sdoc["version"], "2.1.0")
            self.assertGreaterEqual(len(sdoc["runs"][0]["results"]), 1)

            from proofgate_lean.sarif_export import findings_from_gate_result, export_sarif
            win_uri = "src" + chr(92) + "formal" + chr(92) + "Bad.lean"
            win_findings = findings_from_gate_result(
                {"verdict": "REJECT", "primary_code": "REJECT_LEAN_SORRY", "violations": ["REJECT_LEAN_SORRY"], "findings": [{"code": "REJECT_LEAN_SORRY", "message": "sorry", "line": 1}]},
                artifact_uri=win_uri,
                source="theorem t : True := by sorry",
            )
            win_sarif = export_sarif(win_findings, tool_version="0.1.2")
            uri = win_sarif["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["artifactLocation"]["uri"]
            self.assertNotIn(chr(92), uri)
            self.assertEqual(uri, "src/formal/Bad.lean")


if __name__ == "__main__":
    unittest.main()
