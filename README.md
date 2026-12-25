# proofgate-lean

Fast, zero-dependency Lean 4 pre-build static policy gate with fail-closed transitive local import scanning and SARIF 2.1.0 output for GitHub Code Scanning.

## What it checks

`proofgate-lean` runs in pure Python (standard library only, no Lean toolchain required on the CI runner) to catch common proof-audit and policy violations before a full `lake build`:

- Incomplete proofs (`sorry`, `admit`, `stop`, `sorryAx`) and custom `axiom` declarations.
- Unsafe/FFI and compiler bypass vectors (`@[extern]`, `@[implemented_by]`, `@[csimp]`, `unsafe`, `native_decide`, `bv_decide`, `lcProof`, `unsafeCast`).
- `set_option` downgrades (`debug.skipKernelTC`, `warningAsError false`, `autoImplicit true`, `relaxedAutoImplicit true`, `linter.* false`), including guillemet-obfuscated options.
- Metaprogramming and elaborator escapes under `--strict` (`macro`, `elab`, `syntax`, `addAndCompile`, `modifyEnv`, plus compound and multi-line attribute blocks such as `@[inline, command_elab ...]`, `@[simp [a, b], command_elab ...]`, and `attribute [...]`).
- Local transitive `import` chains (enabled by default; opt out with `--no-scan-imports`), reporting violations in imported local files with SARIF 2.1.0 locations.

## Scope and boundaries

`proofgate-lean` is a **pre-build source policy gate**, not a Lean kernel checker. It does not replace `lake build`, `leanchecker`, `SafeVerify`, or `Comparator` for kernel soundness or `.olean` replay.

## Install

```bash
# Install directly from the v0.1.1 GitHub release tag (works today while PyPI publishing is pending):
pip install "git+https://github.com/alpalbayrak91-boop/proofgate-lean@v0.1.1"

# Or without git (e.g. minimal python:3.11-slim containers):
pip install "https://github.com/alpalbayrak91-boop/proofgate-lean/archive/refs/tags/v0.1.1.tar.gz"

# PyPI (once published):
pip install proofgate-lean
```

## Usage

```bash
# Strict pre-build policy scan with transitive local imports and SARIF 2.1.0 output
proofgate-lean check Main.lean --strict --no-print-axioms --format sarif --sarif-out proofgate-lean.sarif

# Human-readable summary
proofgate-lean check Main.lean --strict --no-print-axioms --format text
```

Exit code is `0` on `ACCEPT` and `1` on `REJECT`.

## GitHub Action

Include `if: always()` on the SARIF upload step so violations are still published to GitHub Code Scanning when `proofgate-lean` fails the job (exit code `1`):

```yaml
permissions:
  contents: read
  security-events: write

steps:
  - uses: actions/checkout@v4
  - uses: alpalbayrak91-boop/proofgate-lean@v0.1.1
    with:
      file: Main.lean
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
