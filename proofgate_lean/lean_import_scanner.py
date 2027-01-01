# SPDX-License-Identifier: MIT
"""Fail-closed transitive local `import` workspace scanner for ProofGate `check-lean`.

Closes the single-file blind spot documented in `docs/LEAN_437_BENCHMARK.md`: when an
adversarial Lean 4 submission places `@[implemented_by]`, `@[extern]`, `unsafe`,
`set_option` downgrades, `sorry`, or vacuous hypotheses inside a locally imported helper
module (`import Foo.EvilHelper`), single-file `check-lean` and `lake comparator --paranoid`
both miss the helper's runtime/source-policy violations.

Scope boundary (explicit):
- Walks local workspace `.lean` modules under `project_root` (bounded BFS with symlink
  confinement, cycle tracking, depth cap, and file-count cap).
- Precompiled `.olean`-only external dependencies (e.g. `Init`, `Std`, `Lean`, `Mathlib`)
  are recorded in `external_imports` and are NOT source-scanned.
"""
from __future__ import annotations

import collections
import os
import pathlib
import re
import stat
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

from .lean_gate import check_lean_source

DEFAULT_MAX_IMPORT_DEPTH = 16
MAX_ALLOWED_IMPORT_DEPTH = 64
DEFAULT_MAX_IMPORT_FILES = 256
MAX_ALLOWED_IMPORT_FILES = 2048
DEFAULT_MAX_IMPORT_FILE_BYTES = 10 * 1024 * 1024

KNOWN_EXTERNAL_ROOTS: frozenset[str] = frozenset(
    {
        "Init",
        "Std",
        "Lean",
        "Lake",
        "Mathlib",
        "Batteries",
        "Aesop",
        "ProofWidgets",
        "Qq",
        "ImportGraph",
        "Plausible",
        "Cli",
    }
)

_ROOT_MARKERS: Tuple[str, ...] = ("lakefile.toml", "lakefile.lean", "lean-toolchain")
_IMPORT_PREFIX_KEYWORDS: frozenset[str] = frozenset({"public", "private", "meta"})
_HEADER_SKIP_KEYWORDS: frozenset[str] = frozenset({"module", "prelude"})
_VALID_SEG_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
_TOML_SRCDIR_RE = re.compile(r'^\s*srcDir\s*=\s*"([^"]+)"', re.MULTILINE)
_LEAN_SRCDIR_RE = re.compile(r'srcDir\s*:=\s*"([^"]+)"')


_CHAR_LIT_AT_RE = re.compile(
    r"^'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|u\{[0-9a-fA-F]{1,6}\}|.)|[^'\\\n])'"
)
_NON_IMPORT_DECL_STARTERS: frozenset[str] = frozenset(
    {
        "set_option",
        "open",
        "namespace",
        "section",
        "end",
        "variable",
        "variables",
        "universe",
        "universes",
        "export",
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "opaque",
        "axiom",
        "constant",
        "example",
        "inductive",
        "structure",
        "class",
        "instance",
        "deriving",
        "attribute",
        "local",
        "scoped",
        "noncomputable",
        "protected",
        "unsafe",
        "partial",
        "mutual",
        "initialize",
        "builtin_initialize",
        "elab",
        "elab_rules",
        "macro",
        "macro_rules",
        "syntax",
        "declare_syntax_cat",
        "notation",
        "infix",
        "infixl",
        "infixr",
        "prefix",
        "postfix",
        "run_meta",
        "run_cmd",
        "simproc",
        "dsimproc",
        "simproc_decl",
        "dsimproc_decl",
    }
)


def strip_lean_comments_preserve_newlines(source: str) -> str:
    """Strip Lean 4 `--` line comments and nested `/- ... -/` block comments.

    Preserves newlines so 1-indexed line numbers stay exact for import diagnostics.
    Distinguishes trailing identifier primes (`SafeHelper'`) and guillemet identifiers
    (`«...»`) from closed single-line character literals (`'a'`) so primes can never
    swallow subsequent comments or import directives.
    """
    out: List[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(source[i + 1])
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        if ch == "\u00ab":
            j = i + 1
            while j < n and source[j] != "\u00bb" and source[j] != "\n":
                j += 1
            if j < n and source[j] == "\u00bb":
                out.append(source[i : j + 1])
                i = j + 1
                continue

        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue

        prev_ch = source[i - 1] if i > 0 else " "
        if ch == "'" and not (prev_ch.isalnum() or prev_ch in "_)'\u00bb"):
            m_ch = _CHAR_LIT_AT_RE.match(source[i:])
            if m_ch:
                lit = m_ch.group(0)
                out.append(lit)
                i += len(lit)
                continue

        out.append(ch)
        i += 1

    return "".join(out)


def _validate_module_name(raw_name: str) -> Tuple[Optional[Tuple[str, ...]], Optional[str]]:
    """Validate a Lean 4 module name and return path segments or a fail-closed error."""
    cleaned = raw_name.strip()
    if not cleaned:
        return None, "Empty module name in import directive"
    if "\x00" in cleaned or "/" in cleaned or "\\" in cleaned:
        return None, f"Forbidden path separator or null byte in Lean import: {cleaned!r}"
    if cleaned.startswith(".") or cleaned.endswith(".") or ".." in cleaned:
        return None, f"Path-traversal or empty segment in Lean import: {cleaned!r}"

    segments: List[str] = []
    for part in cleaned.split("."):
        seg = part
        if seg.startswith("\u00ab") and seg.endswith("\u00bb") and len(seg) >= 2:
            seg = seg[1:-1]
        if not seg or seg in (".", "..") or "/" in seg or "\\" in seg or "\x00" in seg:
            return None, f"Unsafe guillemet or traversal segment in Lean import: {cleaned!r}"
        if _VALID_SEG_RE.fullmatch(seg) is None:
            return None, f"Invalid Lean module identifier segment {seg!r} in import {cleaned!r}"
        segments.append(seg)
    return tuple(segments), None


def extract_lean_imports(source: str) -> Tuple[List[Tuple[str, int]], List[Dict[str, Any]]]:
    """Extract `(module_name, line_no)` pairs from a Lean 4 file header.

    Supports single-line and multi-line Lean 4.x / 4.22+ / 4.37 header syntax:
    - Optional `module` (including `public module`) and `prelude` header directives
    - `[public|private|meta]* import [all] Mod1 [Mod2 ...]` across single or multiple lines
    - Stops cleanly at the first non-import declaration/command token.
    """
    stripped = strip_lean_comments_preserve_newlines(source)
    toks: List[Tuple[str, int]] = []
    for line_no, raw_line in enumerate(stripped.splitlines(), start=1):
        for tok in raw_line.split():
            toks.append((tok, line_no))

    imports: List[Tuple[str, int]] = []
    malformed: List[Dict[str, Any]] = []
    n = len(toks)
    pos = 0

    while pos < n:
        tok, line_no = toks[pos]
        if tok in _HEADER_SKIP_KEYWORDS:
            pos += 1
            continue
        if tok == "public" and pos + 1 < n and toks[pos + 1][0] == "module":
            pos += 2
            continue

        p = pos
        while p < n and toks[p][0] in _IMPORT_PREFIX_KEYWORDS:
            p += 1

        if p >= n or toks[p][0] != "import":
            break

        imp_line = toks[p][1]
        p += 1
        if p < n and toks[p][0] == "all":
            p += 1

        # Collect module tokens belonging to this `import` directive.
        # Same-line tokens belong to this `import` unless a new `import` keyword starts;
        # if no module appeared on the `import` line, allow newline continuation to the
        # module token(s) on the next non-empty header line (valid Lean 4 grammar).
        mod_entries: List[Tuple[str, int]] = []
        target_line: Optional[int] = None
        while p < n:
            cand, cand_line = toks[p]
            # Check if a new `[public|private|meta]* import` or header/body keyword starts
            q = p
            while q < n and toks[q][0] in _IMPORT_PREFIX_KEYWORDS:
                q += 1
            if q < n and toks[q][0] == "import":
                break
            if (
                cand in _NON_IMPORT_DECL_STARTERS
                or cand in _HEADER_SKIP_KEYWORDS
                or cand.startswith("#")
                or cand.startswith("@")
            ):
                break
            if target_line is None:
                target_line = cand_line
            elif cand_line != target_line:
                break
            mod_entries.append((cand, cand_line))
            p += 1

        pos = p
        if not mod_entries:
            malformed.append(
                {
                    "code": "REJECT_IMPORT_PATH_TRAVERSAL",
                    "message": f"Malformed empty import directive at line {imp_line}",
                    "line": imp_line,
                    "column": 1,
                    "level": "error",
                }
            )
            continue

        for mod_tok, mod_line in mod_entries:
            segs, err = _validate_module_name(mod_tok)
            if err is not None or segs is None:
                malformed.append(
                    {
                        "code": "REJECT_IMPORT_PATH_TRAVERSAL",
                        "message": err or f"Invalid import module name {mod_tok!r}",
                        "line": mod_line,
                        "column": 1,
                        "level": "error",
                    }
                )
            else:
                imports.append((".".join(segs), mod_line))

    return imports, malformed


def _discover_lake_src_dirs(project_root: pathlib.Path) -> Tuple[str, ...]:
    """Discover safe relative source subdirectories from lakefile.toml / lakefile.lean."""
    dirs: List[str] = [""]
    for fname, pattern in (("lakefile.toml", _TOML_SRCDIR_RE), ("lakefile.lean", _LEAN_SRCDIR_RE)):
        cfg = project_root / fname
        try:
            if cfg.is_file() and not cfg.is_symlink():
                text = cfg.read_text(encoding="utf-8", errors="replace")
                for m in pattern.finditer(text):
                    raw_dir = m.group(1).strip().strip("/")
                    if not raw_dir or raw_dir == ".":
                        continue
                    if ".." in raw_dir.split("/") or "\\" in raw_dir or raw_dir.startswith("/"):
                        continue
                    if raw_dir not in dirs:
                        dirs.append(raw_dir)
        except OSError:
            continue
    if "src" not in dirs:
        dirs.append("src")
    return tuple(dirs)


def discover_project_root(
    entry_path: pathlib.Path,
    explicit_root: Optional[pathlib.Path] = None,
) -> Tuple[Optional[pathlib.Path], Optional[str]]:
    """Resolve project root directory and verify entry_path confinement."""
    try:
        entry_resolved = entry_path.resolve(strict=True)
    except OSError as exc:
        return None, f"Cannot resolve entry Lean file {entry_path}: {exc}"

    if explicit_root is not None:
        try:
            root_resolved = explicit_root.resolve(strict=True)
        except OSError as exc:
            return None, f"Cannot resolve --project-root {explicit_root}: {exc}"
        if not root_resolved.is_dir():
            return None, f"--project-root is not a directory: {explicit_root}"
        if not entry_resolved.is_relative_to(root_resolved):
            return (
                None,
                "Entry Lean file lies outside --project-root; refusing cross-root import scan",
            )
        return root_resolved, None

    cur = entry_resolved.parent
    for candidate in (cur, *cur.parents):
        for marker in _ROOT_MARKERS:
            marker_path = candidate / marker
            if marker_path.exists():
                return candidate.resolve(), None
    for candidate in (cur, *cur.parents):
        if (candidate / ".git").exists():
            return candidate.resolve(), None
    return cur, None


def _check_no_symlink_components(
    project_root: pathlib.Path,
    rel_parts: Sequence[str],
) -> Tuple[Optional[pathlib.Path], Optional[str]]:
    """Walk component-by-component inside project_root, rejecting any symlink."""
    cur = project_root
    for part in rel_parts:
        cur = cur / part
        try:
            if cur.is_symlink():
                return None, f"Symlink component rejected during transitive import scan: {cur.name}"
        except OSError:
            return None, f"Cannot stat path component during transitive import scan: {cur.name}"
    return cur, None


def _read_confined_regular_file(
    file_path: pathlib.Path,
    project_root: pathlib.Path,
    max_file_bytes: int,
) -> Tuple[Optional[str], Optional[str], Optional[str]]:
    """Fail-closed O_NOFOLLOW + S_ISREG + size-capped UTF-8 file read."""
    try:
        resolved = file_path.resolve(strict=True)
    except OSError as exc:
        return None, "REJECT_IMPORT_READ_ERROR", f"Cannot resolve imported Lean file: {exc}"

    if not resolved.is_relative_to(project_root):
        return None, "REJECT_IMPORT_PATH_TRAVERSAL", "Imported Lean file escapes project_root"

    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0)
    fd: Optional[int] = None
    try:
        fd = os.open(str(file_path), flags)
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            return None, "REJECT_IMPORT_SYMLINK_ESCAPE", "Imported Lean target is not a regular file"
        if st.st_size > max_file_bytes:
            return (
                None,
                "REJECT_IMPORT_READ_ERROR",
                f"Imported Lean file exceeds {max_file_bytes} byte limit ({st.st_size} bytes)",
            )
        chunks: List[bytes] = []
        remaining = max_file_bytes + 1
        while remaining > 0:
            chunk = os.read(fd, min(65536, remaining))
            if not chunk:
                break
            chunks.append(chunk)
            remaining -= len(chunk)
        raw = b"".join(chunks)
        if len(raw) > max_file_bytes:
            return (
                None,
                "REJECT_IMPORT_READ_ERROR",
                f"Imported Lean file exceeded {max_file_bytes} byte limit during read",
            )
        return raw.decode("utf-8"), None, None
    except OSError as exc:
        if exc.errno == getattr(os, "ELOOP", 40):
            return None, "REJECT_IMPORT_SYMLINK_ESCAPE", f"Symlink rejected via O_NOFOLLOW: {file_path.name}"
        return None, "REJECT_IMPORT_READ_ERROR", f"Failed reading imported Lean file {file_path.name}: {exc}"
    except UnicodeDecodeError as exc:
        return None, "REJECT_IMPORT_READ_ERROR", f"Non-UTF-8 imported Lean file {file_path.name}: {exc}"
    finally:
        if fd is not None:
            try:
                os.close(fd)
            except OSError:
                pass


def _resolve_local_module(
    module_name: str,
    project_root: pathlib.Path,
    src_dirs: Sequence[str],
) -> Tuple[Optional[pathlib.Path], Optional[str], Optional[str]]:
    """Locate a local `.lean` file for `module_name` inside `project_root`.

    Returns `(path, error_code, error_message)`:
    - `(Path, None, None)` when a safe local file is found.
    - `(None, error_code, error_message)` when a security violation (symlink/traversal) is hit.
    - `(None, None, None)` when no local file exists (external or unresolved import).
    """
    segs, err = _validate_module_name(module_name)
    if err is not None or segs is None:
        return None, "REJECT_IMPORT_PATH_TRAVERSAL", err or "Invalid module name"

    rel_file_parts = (*segs[:-1], f"{segs[-1]}.lean")
    for base in src_dirs:
        prefix_parts = tuple(p for p in base.split("/") if p) if base else ()
        full_parts = (*prefix_parts, *rel_file_parts)
        candidate, sym_err = _check_no_symlink_components(project_root, full_parts)
        if sym_err is not None:
            return None, "REJECT_IMPORT_SYMLINK_ESCAPE", sym_err
        if candidate is None:
            continue
        if candidate.exists():
            if candidate.is_symlink():
                return None, "REJECT_IMPORT_SYMLINK_ESCAPE", f"Symlink Lean module rejected: {module_name}"
            if not candidate.is_file():
                return None, "REJECT_IMPORT_READ_ERROR", f"Non-file Lean module target rejected: {module_name}"
            return candidate, None, None
    return None, None, None


def _safe_rel_uri(file_path: pathlib.Path, project_root: pathlib.Path) -> str:
    try:
        rel = file_path.resolve().relative_to(project_root).as_posix()
        return rel or file_path.name
    except ValueError:
        return file_path.name


def scan_lean_transitive_imports(
    entry_path: pathlib.Path,
    *,
    entry_source: str,
    project_root: Optional[pathlib.Path] = None,
    max_depth: int = DEFAULT_MAX_IMPORT_DEPTH,
    max_files: int = DEFAULT_MAX_IMPORT_FILES,
    max_file_bytes: int = DEFAULT_MAX_IMPORT_FILE_BYTES,
    require_all_imports_resolved: bool = False,
    check_kwargs: Optional[Mapping[str, Any]] = None,
) -> Dict[str, Any]:
    """Audit local transitive Lean 4 imports reachable from `entry_path`."""
    if isinstance(max_depth, bool) or not isinstance(max_depth, int) or max_depth < 1 or max_depth > MAX_ALLOWED_IMPORT_DEPTH:
        return {
            "enabled": True,
            "verdict": "REJECT",
            "primary_code": "REJECT_INVALID_IMPORT_BUDGET",
            "violations": ["REJECT_INVALID_IMPORT_BUDGET"],
            "findings": [
                {
                    "code": "REJECT_INVALID_IMPORT_BUDGET",
                    "message": f"--max-import-depth must be an integer between 1 and {MAX_ALLOWED_IMPORT_DEPTH}, got {max_depth!r}",
                    "line": 1,
                    "column": 1,
                    "level": "error",
                }
            ],
            "scanned_modules": [],
            "scanned_files": [],
            "external_imports": [],
            "unresolved_imports": [],
            "import_cycles": [],
            "source_by_uri": {},
            "scope_note": "Transitive import scan aborted due to invalid budget.",
        }

    if isinstance(max_files, bool) or not isinstance(max_files, int) or max_files < 1 or max_files > MAX_ALLOWED_IMPORT_FILES:
        return {
            "enabled": True,
            "verdict": "REJECT",
            "primary_code": "REJECT_INVALID_IMPORT_BUDGET",
            "violations": ["REJECT_INVALID_IMPORT_BUDGET"],
            "findings": [
                {
                    "code": "REJECT_INVALID_IMPORT_BUDGET",
                    "message": f"--max-import-files must be an integer between 1 and {MAX_ALLOWED_IMPORT_FILES}, got {max_files!r}",
                    "line": 1,
                    "column": 1,
                    "level": "error",
                }
            ],
            "scanned_modules": [],
            "scanned_files": [],
            "external_imports": [],
            "unresolved_imports": [],
            "import_cycles": [],
            "source_by_uri": {},
            "scope_note": "Transitive import scan aborted due to invalid budget.",
        }

    root, root_err = discover_project_root(entry_path, explicit_root=project_root)
    if root_err is not None or root is None:
        return {
            "enabled": True,
            "verdict": "REJECT",
            "primary_code": "REJECT_INVALID_IMPORT_BUDGET",
            "violations": ["REJECT_INVALID_IMPORT_BUDGET"],
            "findings": [
                {
                    "code": "REJECT_INVALID_IMPORT_BUDGET",
                    "message": root_err or "Cannot determine safe project root",
                    "line": 1,
                    "column": 1,
                    "level": "error",
                }
            ],
            "scanned_modules": [],
            "scanned_files": [],
            "external_imports": [],
            "unresolved_imports": [],
            "import_cycles": [],
            "source_by_uri": {},
            "scope_note": "Transitive import scan aborted due to invalid project root.",
        }

    src_dirs_list = list(_discover_lake_src_dirs(root))
    entry_resolved = entry_path.resolve()
    try:
        entry_parent_rel = entry_resolved.parent.relative_to(root).as_posix()
        if entry_parent_rel and entry_parent_rel != "." and entry_parent_rel not in src_dirs_list:
            src_dirs_list.append(entry_parent_rel)
    except ValueError:
        pass
    src_dirs = tuple(src_dirs_list)
    entry_uri = _safe_rel_uri(entry_resolved, root)

    helper_kwargs = dict(check_kwargs or {})
    # Imported library/helper modules are not expected to embed `#print axioms`.
    helper_kwargs["require_print_axioms"] = False
    helper_kwargs["check_spec_bridge"] = False

    violations: Set[str] = set()
    findings: List[Dict[str, Any]] = []
    scanned_modules: List[str] = []
    scanned_files: List[str] = []
    external_imports: Set[str] = set()
    unresolved_imports: Set[str] = set()
    import_cycles: List[List[str]] = []
    source_by_uri: Dict[str, str] = {entry_uri: entry_source}

    queue: collections.deque[Tuple[pathlib.Path, str, str, int, Tuple[str, ...]]] = collections.deque()
    queue.append((entry_resolved, entry_source, entry_uri, 0, (entry_uri,)))
    visited_paths: Set[pathlib.Path] = {entry_resolved}
    imported_files_scanned = 0

    while queue:
        cur_path, cur_src, cur_label, depth, chain = queue.popleft()
        cur_uri = _safe_rel_uri(cur_path, root)
        mod_imports, malformed = extract_lean_imports(cur_src)

        for bad in malformed:
            code = str(bad.get("code") or "REJECT_IMPORT_PATH_TRAVERSAL")
            violations.add(code)
            findings.append(
                {
                    **bad,
                    "artifact_uri": cur_uri,
                    "module": cur_label,
                    "import_depth": depth,
                    "import_chain": list(chain),
                }
            )

        for mod_name, line_no in mod_imports:
            target_path, err_code, err_msg = _resolve_local_module(mod_name, root, src_dirs)
            if err_code is not None:
                violations.add(err_code)
                findings.append(
                    {
                        "code": err_code,
                        "message": f"Import '{mod_name}' failed security check: {err_msg}",
                        "line": line_no,
                        "column": 1,
                        "level": "error",
                        "artifact_uri": cur_uri,
                        "module": mod_name,
                        "import_depth": depth + 1,
                        "import_chain": [*chain, mod_name],
                    }
                )
                continue

            if target_path is None:
                top_root = mod_name.split(".", 1)[0]
                if top_root in KNOWN_EXTERNAL_ROOTS:
                    external_imports.add(mod_name)
                else:
                    unresolved_imports.add(mod_name)
                    if require_all_imports_resolved:
                        violations.add("REJECT_UNRESOLVED_IMPORT")
                        findings.append(
                            {
                                "code": "REJECT_UNRESOLVED_IMPORT",
                                "message": f"Unresolved local import '{mod_name}' referenced from {cur_uri}:{line_no}",
                                "line": line_no,
                                "column": 1,
                                "level": "error",
                                "artifact_uri": cur_uri,
                                "module": mod_name,
                                "import_depth": depth + 1,
                                "import_chain": [*chain, mod_name],
                            }
                        )
                continue

            target_resolved = target_path.resolve()
            if target_resolved in visited_paths:
                if mod_name in chain or _safe_rel_uri(target_resolved, root) in chain:
                    import_cycles.append([*chain, mod_name])
                continue

            next_depth = depth + 1
            if next_depth > max_depth:
                violations.add("REJECT_IMPORT_DEPTH_EXCEEDED")
                findings.append(
                    {
                        "code": "REJECT_IMPORT_DEPTH_EXCEEDED",
                        "message": (
                            f"Transitive import '{mod_name}' at depth {next_depth} exceeds "
                            f"--max-import-depth={max_depth}"
                        ),
                        "line": line_no,
                        "column": 1,
                        "level": "error",
                        "artifact_uri": cur_uri,
                        "module": mod_name,
                        "import_depth": next_depth,
                        "import_chain": [*chain, mod_name],
                    }
                )
                continue

            if imported_files_scanned >= max_files:
                violations.add("REJECT_IMPORT_FILE_LIMIT_EXCEEDED")
                findings.append(
                    {
                        "code": "REJECT_IMPORT_FILE_LIMIT_EXCEEDED",
                        "message": (
                            f"Transitive import '{mod_name}' exceeds --max-import-files={max_files}"
                        ),
                        "line": line_no,
                        "column": 1,
                        "level": "error",
                        "artifact_uri": cur_uri,
                        "module": mod_name,
                        "import_depth": next_depth,
                        "import_chain": [*chain, mod_name],
                    }
                )
                continue

            mod_src, read_code, read_err = _read_confined_regular_file(
                target_path, root, max_file_bytes=max_file_bytes
            )
            if read_code is not None or mod_src is None:
                code = read_code or "REJECT_IMPORT_READ_ERROR"
                violations.add(code)
                findings.append(
                    {
                        "code": code,
                        "message": read_err or f"Failed reading imported module {mod_name}",
                        "line": line_no,
                        "column": 1,
                        "level": "error",
                        "artifact_uri": cur_uri,
                        "module": mod_name,
                        "import_depth": next_depth,
                        "import_chain": [*chain, mod_name],
                    }
                )
                continue

            visited_paths.add(target_resolved)
            imported_files_scanned += 1
            mod_uri = _safe_rel_uri(target_resolved, root)
            scanned_modules.append(mod_name)
            scanned_files.append(mod_uri)
            source_by_uri[mod_uri] = mod_src

            mod_res = check_lean_source(mod_src, **helper_kwargs)
            mod_dict = mod_res.to_dict()
            if mod_dict.get("verdict") != "ACCEPT":
                for v in mod_dict.get("violations") or []:
                    violations.add(str(v))
                mod_findings = mod_dict.get("findings") or []
                if mod_findings:
                    for item in mod_findings:
                        item_dict = dict(item) if isinstance(item, Mapping) else {"message": str(item)}
                        item_dict["artifact_uri"] = mod_uri
                        item_dict["module"] = mod_name
                        item_dict["import_depth"] = next_depth
                        item_dict["import_chain"] = [*chain, mod_name]
                        findings.append(item_dict)
                else:
                    pcode = str(mod_dict.get("primary_code") or "REJECT_UNKNOWN")
                    violations.add(pcode)
                    findings.append(
                        {
                            "code": pcode,
                            "message": f"Imported module '{mod_name}' rejected with {pcode}",
                            "line": 1,
                            "column": 1,
                            "level": "error",
                            "artifact_uri": mod_uri,
                            "module": mod_name,
                            "import_depth": next_depth,
                            "import_chain": [*chain, mod_name],
                        }
                    )

            queue.append((target_resolved, mod_src, mod_name, next_depth, (*chain, mod_name)))

    sorted_violations = sorted(violations)
    verdict = "REJECT" if sorted_violations else "ACCEPT"
    primary_code = sorted_violations[0] if sorted_violations else "QED_ACCEPT"
    return {
        "enabled": True,
        "verdict": verdict,
        "primary_code": primary_code,
        "max_depth": max_depth,
        "max_files": max_files,
        "scanned_modules": scanned_modules,
        "scanned_files": scanned_files,
        "external_imports": sorted(external_imports),
        "unresolved_imports": sorted(unresolved_imports),
        "import_cycles": import_cycles,
        "violations": sorted_violations,
        "findings": findings,
        "source_by_uri": source_by_uri,
        "scope_note": (
            "Scanned local workspace .lean imports under project_root; "
            "precompiled .olean-only external dependencies are not source-scanned."
        ),
    }
