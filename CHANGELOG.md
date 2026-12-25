# Changelog

All notable changes to `proofgate-lean` are documented in this file.

## [0.1.1] - 2026-12-25

### Fixed
- **Non-Lake `.git` repository root discovery (`proofgate_lean/lean_import_scanner.py`):** `discover_project_root` now falls back to the nearest `.git` ancestor when no Lake markers (`lakefile.toml`, `lakefile.lean`, `lean-toolchain`) exist (preserving Lake marker priority for nested packages), and `scan_lean_transitive_imports` includes the entry file's relative parent directory in `src_dirs` so both repo-root-relative (`import formal.Helper`) and sibling-relative (`import Helper`) local imports resolve inside `project_root` with repo-relative SARIF 2.1.0 URIs.
- **Failure-path SARIF upload docs (`README.md`):** Updated the GitHub Action snippet with `security-events: write` and `if: always() && hashFiles('proofgate-lean.sarif') != ''` for `github/codeql-action/upload-sarif@v3` so findings still upload when `proofgate-lean` exits with status `1`.
- **Regression & parity tests (`tests/test_proofgate_lean.py`):** Added tests for 2-hop transitive `macro` rejection and SARIF 2.1.0 locations in non-Lake `.git` repositories, sibling-relative imports, nested Lake root priority, and version parity.

## [0.1.0] - 2026-12-25

### Added
- Initial standalone zero-dependency Lean 4 pre-build static policy gate (`proofgate-lean` CLI + composite GitHub Action) with transitive local import scanning, compound/multi-line `@[...]` / `attribute [...]` metaprogramming guards, `--strict --no-print-axioms` separation, and SARIF 2.1.0 output.
