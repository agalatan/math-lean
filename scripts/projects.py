#!/usr/bin/env python3
"""The projects of this repository, and which of them a change touches.

A project is a top-level directory that holds a `lakefile.toml`: a self-contained Lake package with its own
`lean-toolchain` and `lake-manifest.json`. Nothing else is a project, and there is no root Lean package.

    python3 scripts/projects.py list                 one project per line
    python3 scripts/projects.py lib <project>        the name of its Lean library (its root module)
    python3 scripts/projects.py route [--base REV] [--head REV] [--all]

`route` prints two lines for GitHub Actions, `lean=<JSON list>` and `tex=<JSON list>`: the projects whose Lean
check must run and the projects whose article must be compiled, for the change from REV to the head (default
HEAD). Without a usable base, or with --all, every project is listed.

Rules, per changed path:
- a path in SHARED (the check workflow and the scripts that it runs) concerns every project;
- `<project>/**.tex`, `.bib`, `.sty`, `.cls`, `.bst`, files under `<project>/figures/` and `<project>/main.pdf`
  concern the article of that project only (the committed PDF is checked against its sources);
- `<project>/research/**`, `<project>/**.md` and `<project>/project.toml` concern nothing (notes are not built);
- any other path under `<project>/` concerns the Lean check of that project.
A change outside every project and outside SHARED starts no project check.

Standard library only (Python 3.11 or later, for tomllib).
"""
import argparse
import json
import pathlib
import re
import subprocess
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parents[1]
NAME = re.compile(r"^[a-z][a-z0-9]*(-[a-z0-9]+)*$")
SHARED_LEAN = (
    ".github/workflows/check.yml",
    "scripts/projects.py",
    "scripts/check_sources.py",
    "scripts/check_axioms.py",
    "scripts/ci_merge.sh",
)
SHARED_TEX = (".github/workflows/check.yml", "scripts/build_pdf.sh")
NOT_PROJECTS = ("research",)   # work in progress, never built: a lakefile there does not make a project
TEX_SUFFIXES = (".tex", ".bib", ".sty", ".cls", ".bst")


def projects(root=ROOT):
    """Top-level directories with a lakefile.toml, sorted."""
    return sorted(p.parent.name for p in root.glob("*/lakefile.toml")
                  if not p.parent.name.startswith(".") and p.parent.name not in NOT_PROJECTS)


def library(project, root=ROOT):
    """The single Lean library of the project (the name of its root module)."""
    config = tomllib.loads((root / project / "lakefile.toml").read_text())
    libs = [lib["name"] for lib in config.get("lean_lib", [])]
    if len(libs) != 1:
        raise SystemExit(f"{project}/lakefile.toml: expected exactly one [[lean_lib]], found {len(libs)}")
    return libs[0]


def classify(path, names):
    """Return (kind, project): kind is 'lean', 'tex' or None; project is a name or '*' (every project)."""
    out = []
    if path in SHARED_LEAN:
        out.append(("lean", "*"))
    if path in SHARED_TEX:
        out.append(("tex", "*"))
    head, _, rest = path.partition("/")
    if head in names and rest:
        if rest.startswith("research/"):
            pass
        elif rest.endswith(TEX_SUFFIXES) or rest.startswith("figures/") or rest == "main.pdf":
            out.append(("tex", head))
        elif rest.endswith(".md") or rest == "project.toml":
            pass
        else:
            out.append(("lean", head))
    return out


def route(paths, names, has_tex):
    """Sorted lists of the projects to check, from the changed paths."""
    lean, tex = set(), set()
    for path in paths:
        for kind, project in classify(path, names):
            target = lean if kind == "lean" else tex
            target.update(names if project == "*" else [project])
    return sorted(lean), sorted(p for p in tex if has_tex(p))


def changed_paths(base, head, root=ROOT):
    """Paths that differ between two commits, including the old names of deleted and renamed files."""
    out = subprocess.run(
        ["git", "-C", str(root), "diff", "--name-only", "--no-renames", "-z", base, head],
        check=True, capture_output=True,
    ).stdout.decode()
    return [p for p in out.split("\0") if p]


def is_commit(rev, root=ROOT):
    if not rev or set(rev) == {"0"}:
        return False
    return subprocess.run(
        ["git", "-C", str(root), "cat-file", "-e", f"{rev}^{{commit}}"], capture_output=True
    ).returncode == 0


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("list")
    lib = sub.add_parser("lib")
    lib.add_argument("project")
    r = sub.add_parser("route")
    r.add_argument("--base", default="")
    r.add_argument("--head", default="HEAD")
    r.add_argument("--all", action="store_true")
    args = parser.parse_args()

    names = projects()
    if args.command == "list":
        print("\n".join(names))
        return
    if args.command == "lib":
        if args.project not in names:
            sys.exit(f"no project {args.project!r} (projects: {', '.join(names) or 'none'})")
        print(library(args.project))
        return

    def has_tex(project):
        return (ROOT / project / "main.tex").is_file()

    if args.all or not is_commit(args.base):
        lean, tex = names, [p for p in names if has_tex(p)]
        why = "every project (requested)" if args.all else f"every project (no usable base {args.base!r})"
    else:
        lean, tex = route(changed_paths(args.base, args.head), names, has_tex)
        why = f"changes since {args.base[:12]}"
    print(f"lean={json.dumps(lean)}")
    print(f"tex={json.dumps(tex)}")
    print(f"routing by {why}: Lean {lean or 'nothing'}, articles {tex or 'nothing'}", file=sys.stderr)


if __name__ == "__main__":
    main()
