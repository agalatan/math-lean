#!/usr/bin/env python3
"""Check the layout of every project (seconds; CI runs it on every push).

    python3 scripts/check_projects.py

For each project `<name>/` (a top-level directory with a `lakefile.toml`, scripts/projects.py):

- `<name>` is lower-case words joined by hyphens, and `lakefile.toml` has `name = "<name>"` and exactly one
  `[[lean_lib]]`, called `<Lib>`;
- these files exist: `README.md`, `lean-toolchain`, `lake-manifest.json`, `<Lib>.lean`, `Axioms.lean`,
  `axioms/required.txt` (naming at least one theorem) and `research/STATUS.md`; and `main.pdf` if there is a
  `main.tex` (the author builds it with scripts/build_pdf.sh and commits it; CI checks that it is current);
- every Lean file is `<Lib>.lean`, `Axioms.lean` or lies under `<Lib>/`, and every module under `<Lib>/` is imported
  by some Lean file of the project (a module that nothing imports is dangling: the proof does not use it);
- every `#print axioms` line of `Axioms.lean` is unique, and `Axioms.lean` imports `<Lib>`;
- the top-level `README.md` links to `<name>/README.md`.

Exit status 0 iff every project passes. Standard library only.
"""
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_axioms  # noqa: E402
import projects  # noqa: E402

ROOT = projects.ROOT
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)", re.M)


def check(name, root=ROOT):
    errors = []
    directory = root / name

    def err(message):
        errors.append(f"{name}: {message}")

    if not projects.NAME.match(name):
        err("the folder name must be lower-case words joined by hyphens")
    try:
        lib = projects.library(name, root)
    except SystemExit as e:
        return [str(e)]
    config = projects.tomllib.loads((directory / "lakefile.toml").read_text())
    if config.get("name") != name:
        err(f'lakefile.toml has name = "{config.get("name")}", expected "{name}"')
    for rel in ("README.md", "lean-toolchain", "lake-manifest.json", f"{lib}.lean", "Axioms.lean",
                "axioms/required.txt", "research/STATUS.md"):
        if not (directory / rel).is_file():
            err(f"missing {rel}")
    if (directory / "main.tex").is_file() and not (directory / "main.pdf").is_file():
        err(f"main.tex has no main.pdf: run scripts/build_pdf.sh {name} and commit the result")
    sources = [p for p in directory.rglob("*.lean") if ".lake" not in p.relative_to(directory).parts]
    imported = set()
    for path in sources:
        imported.update(IMPORT.findall(path.read_text()))
    for path in sorted(sources):
        rel = path.relative_to(directory)
        if rel.as_posix() in (f"{lib}.lean", "Axioms.lean"):
            continue
        if rel.parts[0] != lib:
            err(f"{rel}: Lean files belong under {lib}/")
            continue
        module = ".".join(rel.with_suffix("").parts)
        if module not in imported:
            err(f"{rel}: no Lean file of the project imports {module}")
    axioms = directory / "Axioms.lean"
    if axioms.is_file():
        text = axioms.read_text()
        if lib not in IMPORT.findall(text):
            err(f"Axioms.lean must import {lib}")
        requested = re.findall(r"^#print axioms (\S+)", text, re.M)
        for theorem in sorted({t for t in requested if requested.count(t) > 1}):
            err(f"Axioms.lean requests {theorem} more than once")
        required = check_axioms.names(directory / "axioms" / "required.txt")
        if (directory / "axioms" / "required.txt").is_file() and not required:
            err("axioms/required.txt names no theorem")
        for theorem in sorted(set(required) - set(requested)):
            err(f"Axioms.lean omits the required theorem {theorem}")
    readme = root / "README.md"
    if readme.is_file() and f"({name}/README.md)" not in readme.read_text():
        err("the top-level README.md does not link to its README.md")
    return errors


def main():
    names = projects.projects()
    errors = [e for name in names for e in check(name)]
    if errors:
        print("\n".join(errors), file=sys.stderr)
        sys.exit(1)
    print(f"OK: {len(names)} project(s): {', '.join(names) or 'none'}")


if __name__ == "__main__":
    main()
