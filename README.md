# proofgate-lean

Fast, zero-dependency Lean 4 pre-build static policy gate with fail-closed transitive local import scanning and SARIF 2.1.0 output for GitHub Code Scanning.

## What it checks

`proofgate-lean` runs in pure Python (standard library only, no Lean toolchain required on the CI runner) to catch common proof-audit and policy violations before a full `lake build`:

- Incomplete proofs (`sorry`, `admit`, `stop`, `sorryAx`) and custom `axiom` declarations.
- Unsafe/FFI and compiler bypass vectors (`@[extern]`, `@[implemented_by]`, `@[csimp]`, `@[export]`, `unsafe`, `native_decide`, `bv_decide`, `lcProof`, `unsafeCast`).
- `set_option` downgrades (`debug.skipKernelTC`, `warningAsError false`, `autoImplicit true`, `relaxedAutoImplicit true`, `linter.* false`), missing `set_option autoImplicit false` under `--strict`, and guillemet-obfuscated options.
- Metaprogramming, notation hijacking, and elaborator escapes under `--strict` (`macro`, `elab`, `by_elab`, `run_meta`, `run_cmd`, `syntax`, `local notation`, `local infix`, `initialize`, `#eval`, `addDecl`, `addAndCompile`, `modifyEnv`, `Lean.setEnv`, `realizeConst`, plus compound/multi-line `@[...]` and `attribute [...]` blocks).
- Vacuous hypotheses (including 1-step modular parity contradictions) and constant-`Bool` proxy specifications (`--check-spec-bridge`).
- Local transitive `import` chains (enabled by default; opt out with `--no-scan-imports`), including prime-suffixed module names and multi-line `import` headers, reporting violations in imported local files with SARIF 2.1.0 locations.

## Scope and boundaries

`proofgate-lean` is a **pre-build source policy gate**, not a Lean kernel checker. A static `ACCEPT` (`STATIC_ACCEPT_NOT_COMPILED`) does not replace `lake build`, `lean --trust=0`, `leanchecker`, `SafeVerify`, or `Comparator` for kernel type-checking and `.olean` replay.

## Install or run in one command

> **PyPI package name note:** The standalone PyPI distribution name for this tool is **`proofgate-lean`** (pending initial PyPI Trusted Publisher upload; install directly from the tagged GitHub archive below today). Do **not** run `pip install proofgate` — the bare `proofgate` package on PyPI belongs to an unrelated third-party blockchain project.

```bash
# Zero-install one-liner with uvx (works without git installed):
uvx --from "https://github.com/alpalbayrak91-boop/proofgate-lean/archive/refs/tags/v0.1.2.tar.gz" proofgate-lean --version

# Install into any Python >= 3.10 environment without git (e.g. minimal python:3.11-slim containers):
pip install "https://github.com/alpalbayrak91-boop/proofgate-lean/archive/refs/tags/v0.1.2.tar.gz"

# Or install via git from the release tag:
pip install "git+https://github.com/alpalbayrak91-boop/proofgate-lean@v0.1.2"

# Or track latest main without git:
pip install "https://github.com/alpalbayrak91-boop/proofgate-lean/archive/refs/heads/main.tar.gz"
```

*(Note: in hardened containers where `/tmp` is mounted `noexec`, prefix `uvx` with `UV_CACHE_DIR=./.uv-cache TMPDIR=./.uv-tmp`.)*

## 30-second quickstart

Run these commands in any empty directory to verify both `ACCEPT` (`exit 0`) and `REJECT` (`exit 1`) with SARIF 2.1.0 output:

```bash
# 1. Clean Lean 4 file -> ACCEPT (exit code 0)
python3 -c 'import pathlib; pathlib.Path("Good.lean").write_text("set_option autoImplicit false\ntheorem add_zero_right (n : Nat) : n + 0 = n := rfl\n")'
proofgate-lean check Good.lean --strict --no-print-axioms --format text

# 2. Policy-violating Lean 4 file (sorry + missing autoImplicit false) -> REJECT (exit code 1) + SARIF 2.1.0
python3 -c 'import pathlib; pathlib.Path("Bad.lean").write_text("theorem broken (n : Nat) : n = n + 1 := by sorry\n")'
proofgate-lean check Bad.lean --strict --no-print-axioms --format sarif --sarif-out proofgate-lean.sarif
```

Exit code is `0` on `ACCEPT`, `1` on `REJECT`, and `2` on invalid CLI usage.

## GitHub Action

Include `if: always()` on the SARIF upload step so violations are still published to GitHub Code Scanning when `proofgate-lean` fails the job (exit code `1`):

```yaml
permissions:
  contents: read
  security-events: write

steps:
  - uses: actions/checkout@v4
  - uses: alpalbayrak91-boop/proofgate-lean@v0.1.2
    with:
      file: Good.lean
      strict: "true"
      no-print-axioms: "true"
      sarif-out: proofgate-lean.sarif
  - name: Upload SARIF to GitHub Code Scanning
    if: always() && hashFiles('proofgate-lean.sarif') != ''
    uses: github/codeql-action/upload-sarif@v3
    with:
      sarif_file: proofgate-lean.sarif
```

## License

MIT
