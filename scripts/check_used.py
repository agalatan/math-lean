#!/usr/bin/env python3
"""Refuse dangling declarations: everything a project declares is used by a theorem of its axiom report.

    python3 scripts/check_used.py <project>        after `lake build` of the project (CI: the lean job)

The roots are the theorems of `<project>/Axioms.lean` (one `#print axioms` line each): what the project claims.
Lean is asked which constants those theorems depend on, through their statements and their proofs, transitively
(`ConstantInfo.getUsedConstantsAsSet`, so instances, `simp` lemmas and definitions unfolded by a tactic all
count: they occur in the proof terms). Every declaration that is written in the project's sources (`theorem`,
`lemma`, `def`, `abbrev`, `structure`, `class`, `inductive`, `opaque`, a named `instance`) and that is not among
them is reported with its file and line, and the check fails.

A declaration is kept in one of two ways: a reported theorem uses it, or it has its own line in `Axioms.lean`
(an agreement lemma for a definition, a secondary result that the article states). Anything else is not part of
what the project proves: delete it, or deposit it in the top-level `research/`.

The layout check (scripts/check_projects.py) does the same for whole modules without a build; this check needs
the compiled project. Constants that Lean generates (recursors, projections, equation lemmas, auxiliary proofs)
are never reported: only names that the source declares. Standard library and the project's `lake env lean`.
"""
import pathlib
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_projects  # noqa: E402
import projects  # noqa: E402

ROOT = projects.ROOT
MAX_SHOWN = 60
NAME = re.compile(r"^[A-Za-z_][\w'!?]*(\.[A-Za-z_][\w'!?]*)*$")

LEAN = """import {lib}
import Lean
open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let roots : Array Name := #[{roots}]
  for r in roots do
    unless env.contains r do throwError "Axioms.lean names {{r}}, which the project does not declare"
  let mut seen : NameSet := {{}}
  let mut todo : Array Name := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for m in ci.getUsedConstantsAsSet do
        unless seen.contains m do todo := todo.push m
  let names := env.header.moduleNames
  let unused := env.constants.fold (init := (#[] : Array Name)) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some idx => if (`{lib}).isPrefixOf names[idx.toNat]! && !seen.contains n then acc.push n else acc
    | none => acc
  for n in unused do
    IO.println s!"UNUSED {{(privateToUserName? n).getD n}}"
  IO.println s!"REACHED {{seen.size}}"
"""


def roots(project, root=ROOT):
    """The theorems of the axiom report."""
    text = (root / project / "Axioms.lean").read_text()
    return sorted(set(re.findall(r"^#print axioms (\S+)", text, re.M)))


def lean_source(lib, names):
    bad = [n for n in names if not NAME.match(n)]
    if bad:
        raise SystemExit(f"Axioms.lean: cannot read the theorem name {bad[0]}")
    return LEAN.format(lib=lib, roots=", ".join("`" + n for n in names))


def declared(project, root=ROOT):
    """full name -> (file relative to the project, line) for every declaration written under <Lib>/."""
    directory = root / project
    lib = projects.library(project, root)
    out = {}
    for path in sorted((directory / lib).rglob("*.lean")):
        for line, full, _ in check_projects.declarations(path.read_text()):
            out.setdefault(full, (path.relative_to(directory).as_posix(), line))
    return out


def dangling(declared_names, output):
    """The declared names that Lean reports as unused, as sorted (file, line, name); and whether Lean finished."""
    unused = {line.split(" ", 1)[1].strip() for line in output.splitlines() if line.startswith("UNUSED ")}
    finished = any(line.startswith("REACHED ") for line in output.splitlines())
    found = sorted((*declared_names[name], name) for name in unused if name in declared_names)
    return found, finished


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    project = sys.argv[1].rstrip("/")
    directory = ROOT / project
    lib = projects.library(project)
    names = roots(project)
    if not names:
        sys.exit(f"{project}: Axioms.lean names no theorem")
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as script:
        script.write(lean_source(lib, names))
    try:
        run = subprocess.run(["lake", "env", "lean", script.name], cwd=directory, capture_output=True, text=True)
    finally:
        pathlib.Path(script.name).unlink()
    found, finished = dangling(declared(project), run.stdout)
    if run.returncode != 0 or not finished:
        sys.exit(f"{project}: Lean could not compute what the reported theorems use (is the project built?)\n"
                 f"{run.stdout[-2000:]}{run.stderr[-2000:]}")
    if found:
        for rel, line, name in found[:MAX_SHOWN]:
            print(f"{project}/{rel}:{line}: {name} is used by no theorem of Axioms.lean", file=sys.stderr)
        if len(found) > MAX_SHOWN:
            print(f"... and {len(found) - MAX_SHOWN} more ({len(found)} in all)", file=sys.stderr)
        sys.exit(f"{project}: {len(found)} dangling declaration(s): delete them, deposit them in research/, or, for a"
                 " result that the project claims, give it a `#print axioms` line in Axioms.lean")
    print(f"OK: every declaration of {project} is used by one of the {len(names)} theorem(s) of Axioms.lean")


if __name__ == "__main__":
    main()
