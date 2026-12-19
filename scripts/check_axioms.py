#!/usr/bin/env python3
"""Check the axiom report of a project.

    cd <project> && lake env lean Axioms.lean | python3 ../scripts/check_axioms.py <project>
    python3 scripts/check_axioms.py <project> <file with the report>

`<project>/Axioms.lean` imports the project's root module and has one `#print axioms <theorem>` line for every
theorem that the project claims. This script reads Lean's output and fails unless

- every theorem named in `<project>/axioms/required.txt` (the main results) has a `#print axioms` line;
- there is a report for every `#print axioms` line, and no other report;
- every reported theorem depends only on Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`,
  plus, if the project opts in, the `native_decide` facts named in `<project>/axioms/native.txt` (one axiom name
  per line, as Lean prints it; a line `prefix.*` accepts every axiom below that prefix);
- no theorem depends on `sorryAx`, whatever the lists say.

The lists hold one name per line; blank lines and lines starting with `#` are ignored; their order and repeated
lines do not matter (git union-merges them). Standard library only.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def names(path):
    if not path.is_file():
        return []
    return [line.strip() for line in path.read_text().splitlines() if line.strip() and not line.lstrip().startswith("#")]


def parse(text):
    """Map each reported theorem to the set of its axioms."""
    flat = " ".join(text.split())
    reports = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", flat):
        reports[name] = {a.strip() for a in body.split(",") if a.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", flat):
        reports[name] = set()
    return reports


def accepted(axiom, native):
    if axiom in STANDARD:
        return True
    if axiom == "sorryAx":
        return False
    return any(axiom == n or (n.endswith(".*") and axiom.startswith(n[:-1])) for n in native)


def check(axioms_lean, required, native, report):
    """Return (lines to print, errors)."""
    requested = re.findall(r"^#print axioms (\S+)", axioms_lean, re.M)
    reports = parse(report)
    errors = []
    if not requested:
        errors.append("Axioms.lean has no `#print axioms` line")
    if not required:
        errors.append("axioms/required.txt names no theorem: list the main results of the project")
    for name in sorted(set(required) - set(requested)):
        errors.append(f"Axioms.lean omits the required theorem {name}")
    for name in requested:
        if name not in reports:
            errors.append(f"no axiom report for {name}")
    for name in reports:
        if name not in requested:
            errors.append(f"report for {name}, which Axioms.lean does not request")
    used_native = set()
    for name, axioms in sorted(reports.items()):
        extra = sorted(a for a in axioms if not accepted(a, native))
        used_native.update(a for a in axioms if a not in STANDARD and accepted(a, native))
        if extra:
            errors.append(f"{name} depends on axioms that are not accepted: {', '.join(extra)}")
    for n in native:
        if not n.endswith(".*") and n not in used_native:
            errors.append(f"axioms/native.txt names {n}, which no reported theorem uses")
    lines = [f"{name}: {', '.join(sorted(reports[name])) or 'no axioms'}" for name in requested if name in reports]
    return lines, errors


def main():
    if len(sys.argv) not in (2, 3):
        sys.exit(__doc__)
    project = ROOT / sys.argv[1].rstrip("/")
    if not (project / "Axioms.lean").is_file():
        sys.exit(f"{project}: no Axioms.lean")
    report = pathlib.Path(sys.argv[2]).read_text() if len(sys.argv) == 3 else sys.stdin.read()
    native = names(project / "axioms" / "native.txt")
    lines, errors = check(
        (project / "Axioms.lean").read_text(), names(project / "axioms" / "required.txt"), native, report
    )
    print("\n".join(lines))
    if errors:
        print("\n".join(errors), file=sys.stderr)
        sys.exit(1)
    extra = f" and {len(native)} listed native fact(s)" if native else ""
    print(f"OK: {len(lines)} theorems of {project.name}, standard axioms{extra} only")


if __name__ == "__main__":
    main()
