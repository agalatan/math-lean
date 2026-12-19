#!/usr/bin/env python3
"""The top-level research/ folder: its index, and the only check that CI makes there.

    python3 scripts/check_research.py            check every sub-folder and the index
    python3 scripts/check_research.py --write    rewrite the index in research/README.md

Each body of work is a sub-folder `research/<name>/` (lower-case words joined by hyphens) whose `README.md` starts
with a title and three lines that this script reads (scripts/new_research.py writes them):

    - **What:** one line saying what the work is
    - **Deposited by:** claude-b21e, 19 December 2026
    - **State:** active

The state is `active`, `parked`, `absorbed into <project>` (its useful part became that project) or
`record of <project>` (the ledger and notes of a project, in `research/<project>/`).

Checked, on tracked files only: every sub-folder has such a README; nothing directly under research/ but
README.md and sub-folders; no build product (`.lake/`, `.tex-build/`), no binary file, no file above 300 KB; and
the index between the two `research:` marker lines of research/README.md is the one this script generates.
Nothing is built and no mathematics is read: what is deposited here claims nothing (research/README.md).
Standard library and git only.
"""
import pathlib
import re
import subprocess
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import projects  # noqa: E402

ROOT = projects.ROOT
BEGIN, END = "<!-- research:begin -->", "<!-- research:end -->"
FIELD = re.compile(r"^- \*\*(What|Deposited by|State):\*\*[ \t]*(.*?)[ \t]*$", re.M)
STATE = re.compile(r"^(active|parked|absorbed into `?[a-z0-9-]+`?|record of `?[a-z0-9-]+`?)$")
MAX_BYTES = 300_000
BUILD = re.compile(r"(^|/)(\.lake|\.tex-build)/")


def tracked(root=ROOT):
    out = subprocess.run(["git", "-C", str(root), "ls-files", "-z", "--", "research"], check=True,
                         capture_output=True, text=True).stdout
    return sorted(name[len("research/"):] for name in out.split("\0") if name)


def fields(text):
    """The What, Deposited by and State lines of a README (the first of each)."""
    out = {}
    for key, value in FIELD.findall(text):
        out.setdefault(key, value)
    return out


def check(root=ROOT, files=None):
    """(errors, {sub-folder: fields}) for the tracked content of research/."""
    files = tracked(root) if files is None else files
    errors, folders = [], {}
    names = sorted({f.split("/", 1)[0] for f in files if "/" in f})
    for f in files:
        path = root / "research" / f
        if "/" not in f and f != "README.md":
            errors.append(f"research/{f}: only README.md and sub-folders belong directly under research/")
        if BUILD.search(f):
            errors.append(f"research/{f}: a build product is tracked")
            continue
        size = path.stat().st_size
        if size > MAX_BYTES:
            errors.append(f"research/{f}: {size} bytes, above {MAX_BYTES}: keep large files outside the repository"
                          " and give their place and SHA-256 in the README")
        with path.open("rb") as handle:
            if b"\0" in handle.read(8192):
                errors.append(f"research/{f}: a binary file (text only here)")
    for name in names:
        if not projects.NAME.match(name):
            errors.append(f"research/{name}/: the name must be lower-case words joined by hyphens")
        if f"{name}/README.md" not in files:
            errors.append(f"research/{name}/: no README.md (python3 scripts/new_research.py writes one)")
            continue
        found = fields((root / "research" / name / "README.md").read_text())
        for key in ("What", "Deposited by", "State"):
            if not found.get(key):
                errors.append(f"research/{name}/README.md: no `- **{key}:** …` line")
        if found.get("What") and "|" in found["What"]:
            errors.append(f"research/{name}/README.md: the What line may not contain `|`")
        if found.get("State") and not STATE.match(found["State"]):
            errors.append(f"research/{name}/README.md: the state is `active`, `parked`, `absorbed into <project>`"
                          f" or `record of <project>`, not `{found['State']}`")
        folders[name] = found
    return errors, folders


def table(folders):
    lines = ["| folder | what | state | deposited by |", "|---|---|---|---|"]
    for name in sorted(folders):
        f = folders[name]
        lines.append(f"| [`{name}/`]({name}/README.md) | {f.get('What', '')} | {f.get('State', '')} |"
                     f" {f.get('Deposited by', '')} |")
    return "\n".join(lines) + "\n"


def rendered(text, folders):
    if text.count(BEGIN) != 1 or text.count(END) != 1 or text.index(BEGIN) > text.index(END):
        return None
    head, rest = text.split(BEGIN, 1)
    return head + BEGIN + "\n" + table(folders) + END + rest.split(END, 1)[1]


def problems(root=ROOT, files=None):
    errors, folders = check(root, files)
    readme = root / "research" / "README.md"
    new = rendered(readme.read_text(), folders) if readme.is_file() else None
    if new is None:
        errors.append(f"research/README.md needs the lines {BEGIN} and {END} around its index")
    elif new != readme.read_text():
        errors.append("the index in research/README.md is not current: run python3 scripts/check_research.py --write")
    return errors


def write(root=ROOT, files=None):
    _, folders = check(root, files)
    readme = root / "research" / "README.md"
    new = rendered(readme.read_text(), folders)
    if new is None:
        sys.exit(f"research/README.md needs the lines {BEGIN} and {END} around its index")
    readme.write_text(new)
    return len(folders)


def main():
    if sys.argv[1:] == ["--write"]:
        print(f"research/README.md: {write()} sub-folder(s) in the index")
        return
    if sys.argv[1:]:
        sys.exit(__doc__)
    errors = problems()
    if errors:
        print("\n".join(errors), file=sys.stderr)
        sys.exit(1)
    print("OK: research/")


if __name__ == "__main__":
    main()
