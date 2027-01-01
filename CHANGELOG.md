# Changelog

All notable changes to `proofgate-lean` are documented in this file.

## [0.1.2] - 2027-01-01

### Fixed
- **Transitive import prime-identifier & multi-line header parsing (`proofgate_lean/lean_import_scanner.py`):** Fixed `strip_lean_comments_preserve_newlines` treating trailing identifier primes (`import SafeHelper'`) as unclosed character literals (which previously left subsequent block comments unstripped and skipped downstream `import` lines), and supported valid multi-line `import` headers without false `REJECT_IMPORT_PATH_TRAVERSAL` rejections.
- **Strict CLI `autoImplicit false` & `SpecBridge` enforcement (`proofgate_lean/cli.py`, `proofgate_lean/lean_gate.py`):** `--strict` on the CLI now enforces `set_option autoImplicit false` consistently with `check_lean_source(..., strict=True)`, bundles `spec_bridge_audit_gate` and `g61_dbm_hardening` inside `proofgate_lean`, adds `--check-spec-bridge`, and flags constant-`Bool` orphan proxy definitions.
- **Expanded strict metaprogramming/FFI coverage & false-positive elimination (`proofgate_lean/lean_gate.py`):** Closed bypasses via qualified `Lean.setEnv`, `run_meta`, `realizeConst`, `addDecl (.thmDecl ...)`, `local notation` / `local infix`, `initialize` + `#eval`, interpolated `by_elab`, `run_cmd`, `@[export ...]`, `@ [attr]` whitespace, and wrapped 1-step modular vacuity, while eliminating false positives on inductive constructor names (`| sorryAx`) and guillemet identifiers.
- **File-read error SARIF/text formatting, `PG-LEAN-013` dedup & 30-second quickstart (`proofgate_lean/cli.py`, `README.md`, `CITATION.cff`, `.github/workflows/publish.yml`):** Preserved PR #1 `--format sarif`/`--sarif-out` error formatting and `PG-LEAN-013` span deduplication, added zero-install `uvx` and tarball commands plus a self-contained `Good.lean` / `Bad.lean` quickstart, added `CITATION.cff`, and guarded `publish.yml` behind opt-in Trusted Publisher configuration.

## [0.1.1] - 2026-12-25

### Fixed
- **Non-Lake `.git` repository root discovery (`proofgate_lean/lean_import_scanner.py`):** `discover_project_root` now falls back to the nearest `.git` ancestor when no Lake markers (`lakefile.toml`, `lakefile.lean`, `lean-toolchain`) exist (preserving Lake marker priority for nested packages), and `scan_lean_transitive_imports` includes the entry file's relative parent directory in `src_dirs` so both repo-root-relative (`import formal.Helper`) and sibling-relative (`import Helper`) local imports resolve inside `project_root` with repo-relative SARIF 2.1.0 URIs.
- **Failure-path SARIF upload docs (`README.md`):** Updated the GitHub Action snippet with `security-events: write` and `if: always() && hashFiles('proofgate-lean.sarif') != ''` for `github/codeql-action/upload-sarif@v3` so findings still upload when `proofgate-lean` exits with status `1`.
- **Regression & parity tests (`tests/test_proofgate_lean.py`):** Added tests for 2-hop transitive `macro` rejection and SARIF 2.1.0 locations in non-Lake `.git` repositories, sibling-relative imports, nested Lake root priority, and version parity.

## [0.1.0] - 2026-12-25

### Added
- Initial standalone zero-dependency Lean 4 pre-build static policy gate (`proofgate-lean` CLI + composite GitHub Action) with transitive local import scanning, compound/multi-line `@[...]` / `attribute [...]` metaprogramming guards, `--strict --no-print-axioms` separation, and SARIF 2.1.0 output.
