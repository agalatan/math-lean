#!/usr/bin/env python3
"""Start a sub-folder of research/ for a body of work that is not a project.

    python3 scripts/new_research.py <name> "<what it is, in one line>" <agent-id>

`<name>` is lower-case words joined by hyphens. Writes `research/<name>/README.md` with the lines that the index
reads (what, deposited by, state `active`) and the headings to fill in, then prints what to do next. The record
of a project (`research/<project>/`) is created by scripts/new_project.py instead. Rules: research/README.md.
Standard library only.
"""
import datetime
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import research_readme  # noqa: E402
import projects  # noqa: E402

ROOT = projects.ROOT


def main():
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    name, what, agent = sys.argv[1], sys.argv[2].strip(), sys.argv[3]
    if not projects.NAME.match(name):
        sys.exit("the name must be lower-case words joined by hyphens, e.g. girth-of-random-tuples")
    if not what or "|" in what or "\n" in what:
        sys.exit("say what it is in one line, without `|`")
    folder = ROOT / "research" / name
    if folder.exists() or (ROOT / name).exists():
        sys.exit(f"research/{name}/ or the project {name}/ exists already")
    folder.mkdir(parents=True)
    (folder / "README.md").write_text(research_readme.readme(name.replace("-", " ").capitalize(), what, agent,
                                                          datetime.date.today(), "active"))
    print(f"created research/{name}/README.md\n\nNext:\n"
          "  fill in its sections; put the work beside it (any layout)\n"
          f"  git add research/{name} && python3 scripts/check_research.py --write   # the index lists tracked files\n"
          "  open a pull request with a task issue labelled `area: research`")


if __name__ == "__main__":
    main()
