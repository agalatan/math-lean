#!/usr/bin/env python3
"""Refuse Lean sources that could hide an unproved or unchecked statement.

    python3 scripts/check_sources.py <project> [<project> ...]

Reads every `.lean` file of the project (outside `.lake/`), removes comments and string literals, and reports:

- `sorry`, `admit`, a declared `axiom`, `implemented_by`, `extern`, `unsafe`, `debug.skipKernelTC`, `Task.spawn`,
  and the options that weaken checking;
- `native_decide` and `ofReduceBool`, unless the project opts in: `<project>/axioms/native.txt` exists and names at
  least one fact (then `scripts/check_axioms.py` checks that the report contains exactly those facts);
- `set_option` of an option outside ALLOWED_OPTIONS (performance limits and linters only).

Comment and string removal is lexical (nested block comments, line comments, plain string literals): enough for an
audit that errs on the side of reporting. Exit status 0 iff nothing is reported. Standard library only.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]

FORBIDDEN = [
    (re.compile(r"(?<![\w.'])sorry(?![\w'])"), "sorry"),
    (re.compile(r"(?<![\w.'])admit(?![\w'])"), "admit"),
    (re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|scoped|local)\s+)*axiom\s", re.M),
     "axiom"),
    (re.compile(r"implemented_by"), "implemented_by"),
    (re.compile(r"@\[[^\]]*\bextern\b"), "extern"),
    (re.compile(r"(?<![\w.'])unsafe(?![\w'])"), "unsafe"),
    (re.compile(r"debug\.skipKernelTC"), "debug.skipKernelTC"),
    (re.compile(r"Task\.spawn"), "Task.spawn"),
]
NATIVE = [
    (re.compile(r"native_decide"), "native_decide"),
    (re.compile(r"ofReduceBool"), "ofReduceBool"),
]
SET_OPTION = re.compile(r"(?<![\w.'])set_option\s+([\w.']+)")
ALLOWED_OPTIONS = re.compile(
    r"^(maxHeartbeats|maxRecDepth|synthInstance\.maxHeartbeats|synthInstance\.maxSize|linter\.[\w.]+"
    r"|autoImplicit|relaxedAutoImplicit|warningAsError)$"
)


def strip(text):
    """Replace comments and string literals by spaces, keeping every newline (so line numbers survive)."""
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        two = text[i:i + 2]
        if depth:
            if two == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif two == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif two == "/-":
            depth = 1
            out.append("  ")
            i += 2
        elif two == "--":
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            j = min(j + 1, n)
            out.append("".join("\n" if c == "\n" else " " for c in text[i:j]))
            i = j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def native_allowed(project_dir):
    listing = project_dir / "axioms" / "native.txt"
    return listing.is_file() and any(
        line.strip() and not line.lstrip().startswith("#") for line in listing.read_text().splitlines()
    )


def findings(text, allow_native):
    """(line number, what) for every forbidden construct of one source text."""
    code = strip(text)
    found = []
    patterns = FORBIDDEN + ([] if allow_native else NATIVE)
    for pattern, what in patterns:
        for match in pattern.finditer(code):
            start = match.start() + (len(match.group(0)) - len(match.group(0).lstrip()))
            found.append((code.count("\n", 0, start) + 1, what))
    for match in SET_OPTION.finditer(code):
        if not ALLOWED_OPTIONS.match(match.group(1)):
            found.append((code.count("\n", 0, match.start()) + 1, f"set_option {match.group(1)}"))
    return sorted(set(found))


def check(project, root=ROOT):
    project_dir = root / project
    if not (project_dir / "lakefile.toml").is_file():
        return [f"{project}: not a project (no lakefile.toml)"]
    allow_native = native_allowed(project_dir)
    errors = []
    for path in sorted(project_dir.rglob("*.lean")):
        rel = path.relative_to(root)
        if ".lake" in rel.parts:
            continue
        lines = path.read_text().splitlines()
        for line, what in findings(path.read_text(), allow_native):
            errors.append(f"{rel}:{line}: {what}: {lines[line - 1].strip()[:120]}")
    return errors


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    errors = [e for project in sys.argv[1:] for e in check(project.rstrip("/"))]
    if errors:
        print("\n".join(errors), file=sys.stderr)
        sys.exit(1)
    print(f"OK: no forbidden construct in {', '.join(p.rstrip('/') for p in sys.argv[1:])}")


if __name__ == "__main__":
    main()
