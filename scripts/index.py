#!/usr/bin/env python3
"""The index of projects: read every `<project>/project.toml` and write the table of the top-level README.md.

    python3 scripts/index.py            rewrite the table between the two `projects:` marker lines of README.md
    python3 scripts/index.py --check    write nothing; fail if the table is not current

`<project>/project.toml` is the project's entry in the index:

    title   = "Groups of exponent two are commutative"       the title of the article
    subject = "One line: the problem, and what is proved"     the row of the index
    stage   = "statement" | "proving" | "proved" | "published"
    arxiv   = "2612.01234"                                    with stage "published" only

The stages: `statement`, the project states its problem and proves nothing yet (there is no `MainResult.lean`);
`proving`, proofs are landing and the main results are not all proved; `proved`, the main results of the article
are theorems of `MainResult.lean`; `published`, the article is on arXiv under the identifier given.

The table is generated, never edited by hand: after a change of a `project.toml`, and to resolve a merge conflict
on the table, run this script. The layout check (scripts/check_projects.py) validates every `project.toml` and
refuses a table that is not current. Standard library only.
"""
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import projects  # noqa: E402

ROOT = projects.ROOT
BEGIN, END = "<!-- projects:begin -->", "<!-- projects:end -->"
STAGES = {"statement": "statement only", "proving": "proofs in progress", "proved": "proved in Lean",
          "published": "published"}
ARXIV = re.compile(r"^\d{4}\.\d{4,5}(v\d+)?$")
KEYS = {"title", "subject", "stage", "arxiv"}


def metadata(name, root=ROOT):
    """(the parsed project.toml or None, its errors)."""
    path = root / name / "project.toml"
    if not path.is_file():
        return None, ["missing project.toml (title, subject, stage): see scripts/index.py"]
    try:
        data = projects.tomllib.loads(path.read_text())
    except projects.tomllib.TOMLDecodeError as e:
        return None, [f"project.toml is not valid TOML: {e}"]
    errors = [f"project.toml: unknown key {key}" for key in sorted(set(data) - KEYS)]
    for key in ("title", "subject"):
        value = data.get(key)
        if not isinstance(value, str) or not value.strip() or "\n" in value or "|" in value:
            errors.append(f"project.toml: {key} must be one non-empty line without `|`")
    stage = data.get("stage")
    if stage not in STAGES:
        errors.append(f"project.toml: stage must be one of {', '.join(STAGES)}")
    else:
        has_main = (root / name / projects.library(name, root) / "MainResult.lean").is_file()
        if stage == "statement" and has_main:
            errors.append('project.toml: stage is "statement" and MainResult.lean exists: the stage is "proving"'
                          ' or "proved"')
        if stage != "statement" and not has_main:
            errors.append(f'project.toml: stage is "{stage}" and there is no MainResult.lean')
        if stage == "published" and not (isinstance(data.get("arxiv"), str) and ARXIV.match(data["arxiv"])):
            errors.append('project.toml: stage "published" needs arxiv = "<identifier>", e.g. "2612.01234"')
        if stage != "published" and "arxiv" in data:
            errors.append('project.toml: arxiv is given, so the stage is "published"')
    return (None if errors else data), errors


def table(root=ROOT):
    lines = ["| folder | subject | stage |", "|---|---|---|"]
    for name in projects.projects(root):
        data, _ = metadata(name, root)
        if data is None:
            lines.append(f"| [`{name}/`]({name}/README.md) | (no valid project.toml) | |")
            continue
        stage = STAGES[data["stage"]]
        if data["stage"] == "published":
            stage = f"[arXiv:{data['arxiv']}](https://arxiv.org/abs/{data['arxiv']})"
        lines.append(f"| [`{name}/`]({name}/README.md) | {data['subject'].strip()} | {stage} |")
    return "\n".join(lines) + "\n"


def rendered(text, root=ROOT):
    """The README text with its table replaced; None if the markers are missing."""
    if text.count(BEGIN) != 1 or text.count(END) != 1 or text.index(BEGIN) > text.index(END):
        return None
    head, rest = text.split(BEGIN, 1)
    return head + BEGIN + "\n" + table(root) + END + rest.split(END, 1)[1]


def stale(root=ROOT):
    """The reason why the README's table is not current, or None."""
    text = (root / "README.md").read_text()
    new = rendered(text, root)
    if new is None:
        return f"README.md needs the lines {BEGIN} and {END} around its table of projects"
    return None if new == text else "the table of projects in README.md is not current: run python3 scripts/index.py"


def main():
    if sys.argv[1:] not in ([], ["--check"]):
        sys.exit(__doc__)
    if sys.argv[1:] == ["--check"]:
        reason = stale()
        if reason:
            sys.exit(reason)
        print("OK: the table of projects is current")
        return
    readme = ROOT / "README.md"
    new = rendered(readme.read_text())
    if new is None:
        sys.exit(f"README.md needs the lines {BEGIN} and {END} around its table of projects")
    readme.write_text(new)
    print(f"README.md: {len(projects.projects())} project(s) in the table")


if __name__ == "__main__":
    main()
