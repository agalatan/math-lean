#!/usr/bin/env python3
"""Create a new project: a folder with its own Lean package, article, ledger and README.

    python3 scripts/new_project.py <name> "<Title>" [<agent-id>]

`<name>` is the folder: lower-case words joined by hyphens (`odd-order`, `burnside-two-generator`). The Lean
library and its namespace are the same words in CamelCase (`OddOrder`). The Lean toolchain and the Mathlib pins are
copied from `template/`, so the new project shares the template's package store (scripts/packages.sh) and its
compiled Mathlib; a project changes its own pins later without touching any other.

Creates `<name>/` with: lakefile.toml, lean-toolchain, lake-manifest.json, `<Lib>.lean`, `<Lib>/Statement.lean`,
`Axioms.lean`, `axioms/required.txt`, `main.tex`, `README.md`, `project.toml`; creates the project's record outside
it, `research/<name>/` with `README.md` and the ledger `STATUS.md`; and regenerates
the table of projects in the top-level README.md (scripts/index.py). It does not compile the article: `scripts/build_pdf.sh <name>` writes
`main.pdf`, which the layout check requires beside `main.tex`. Then prints what to do next. Standard library only.
"""
import datetime
import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import index  # noqa: E402
import projects  # noqa: E402
import research_readme  # noqa: E402

ROOT = projects.ROOT
TEMPLATE = ROOT / "template"


def camel(name):
    return "".join(word.capitalize() for word in name.split("-"))


def files(name, title, lib, agent="(your agent ID)"):
    """Relative path -> content of every generated file."""
    manifest = json.loads((TEMPLATE / "lake-manifest.json").read_text())
    manifest["name"] = name
    lakefile = (TEMPLATE / "lakefile.toml").read_text()
    lakefile = lakefile.replace('name = "template"', f'name = "{name}"').replace("Template", lib)
    lakefile = lakefile.replace("# The template project", f"# {title}")
    return {
        "lean-toolchain": (TEMPLATE / "lean-toolchain").read_text(),
        "lake-manifest.json": json.dumps(manifest, indent=1, ensure_ascii=True) + "\n",
        "lakefile.toml": lakefile,
        "project.toml": f"title = {json.dumps(title)}\nsubject = {json.dumps(title)}\nstage = \"statement\"\n",
        f"{lib}.lean": f"import {lib}.Statement\n\n/-!\n# {title}\n\nThe root module: it imports every module of the"
                       f" project. State here, in a few lines, what is proved and where to start reading.\n-/\n",
        f"{lib}/Statement.lean": (
            "import Mathlib.Algebra.Group.Defs\n\n"
            f"/-!\n# {title}: the statement\n\n"
            "Definitions and the statement of the problem, with as few imports as possible, so that a reader can\n"
            "check what is claimed without reading a proof.\n-/\n\n"
            f"namespace {lib}\n\n"
            "/-- Placeholder so that the new project builds and has an axiom report. Replace it with the first\n"
            "real statement, and update `Axioms.lean` and `axioms/required.txt`. -/\n"
            "theorem scaffold : True := trivial\n\n"
            f"end {lib}\n"
        ),
        "Axioms.lean": (
            f"import {lib}\n\n"
            "/-! One `#print axioms` line for every theorem that the project claims; the main results are also named\n"
            "in `axioms/required.txt`. Checked by `scripts/check_axioms.py`. -/\n\n"
            f"#print axioms {lib}.scaffold\n"
        ),
        "axioms/required.txt": f"{lib}.scaffold\n",
        "main.tex": (
            "% The parts and their order are those of template/main.tex (AGENTS.md); the layout check requires them.\n"
            "\\documentclass[11pt,reqno]{amsart}\n\\usepackage[utf8]{inputenc}\n\\usepackage[T1]{fontenc}\n"
            "\\usepackage{amsmath,amssymb,amsthm}\n"
            "\\usepackage[letterpaper,hmargin=1.07in,vmargin=1.1in]{geometry}\n"
            "\\usepackage[colorlinks=true,allcolors=blue]{hyperref}\n\\newtheorem{theorem}{Theorem}\n"
            "% A Lean declaration by its full name: it must have a `#print axioms` line in Axioms.lean.\n"
            "\\newcommand{\\lean}[1]{\\nolinkurl{#1}}\n\\newcommand{\\code}[1]{\\nolinkurl{#1}}\n"
            "\\setlength{\\emergencystretch}{2em}\n\n"
            f"\\title{{{title}}}\n"
            "% Every article is signed with these two lines (AGENTS.md).\n"
            "\\author{Alin Galatan}\n\\email{alin.galatan@gmail.com}\n"
            f"\\hypersetup{{pdftitle={{{title}}},pdfauthor={{Alin Galatan}}}}\n\n"
            "\\begin{document}\n\n"
            "\\begin{abstract}\nThe problem, the result, and in the last sentence what Lean verifies.\n"
            "\\end{abstract}\n\n\\maketitle\n\n"
            "\\section{Introduction}\n\n\\subsection{The result}\nState the problem and the main theorem.\n\n"
            "\\subsection{Relation to earlier work}\nWhat was known, with references, and what is new here.\n\n"
            "\\subsection{Formal verification}\nWhat the Lean package proves (Appendix~\\ref{app:lean}).\n\n"
            "\\appendix\n\n\\section{The Lean formalization}\\label{app:lean}\n\n"
            "The ancillary directory \\code{anc/} is a self-contained Lean~4 package.\n\n"
            "\\subsection{The statement}\n"
            f"The definitions are in \\code{{{lib}/Statement.lean}}, which imports only Mathlib. Quote the main theorems.\n\n"
            "\\subsection{The results in Lean}\n"
            f"Each result of the paper with its declaration. For now the package holds only \\lean{{{lib}.scaffold}}.\n\n"
            "\\subsection{What is trusted}\n"
            "The commands that check the proofs, the axioms they depend on, and whether \\code{native_decide} is used.\n\n"
            "\\subsection{Differences between the paper and the formalization}\n"
            "Where the formal proof differs from the text, and what is outside the formal proof.\n\n"
            "\\section*{Use of AI tools}\n"
            "Which AI systems were used and for what; what Lean verifies and what is not machine-checked. AI systems\n"
            "are not authors of this article; the author takes full responsibility for its content.\n\n"
            "\\end{document}\n"
        ),
        "README.md": (
            f"# {title}\n\n"
            "One paragraph: the problem, and what this project proves about it today.\n\n"
            "| | |\n|---|---|\n"
            f"| Lean statement | [`{lib}/Statement.lean`]({lib}/Statement.lean) |\n"
            "| Article | [`main.tex`](main.tex) and [`main.pdf`](main.pdf), built with `scripts/build_pdf.sh` |\n"
            f"| State of knowledge | [`research/{name}/STATUS.md`](../research/{name}/STATUS.md), outside the project |\n\n"
            "## Build\n\n```sh\n"
            f"scripts/packages.sh {name}        # from the repository root, once per worktree\n"
            f"cd {name}\nlake build --wfail\n"
            f"lake env lean Axioms.lean | python3 ../scripts/check_axioms.py {name}\n```\n"
        ),
        f"../research/{name}/README.md": research_readme.readme(
            f"The record of the project {name}", f"The ledger and notes of the project {name}: {title}",
            agent, datetime.date.today(), f"record of {name}", record_of=name),
        f"../research/{name}/STATUS.md": (
            f"# {title}: state of knowledge\n\n"
            f"The living ledger of the project [`{name}/`](../../{name}/README.md) (rules and labels:\n"
            "[`docs/RESEARCH.md`](../../docs/RESEARCH.md)).\n"
            "Edited in place: it describes the current state, with no history and no errata.\n\n"
            "## The problem\n\nState it exactly, with its source.\n\n"
            "## Ledger\n\n| ID | statement | label | author | checker | where |\n|---|---|---|---|---|---|\n\n"
            "## Open problems\n\nNumbered, each with what was tried.\n\n"
            "## Refuted ideas\n\nWhat does not work, and why, so that nobody tries it again.\n"
        ),
    }


def main():
    if len(sys.argv) not in (3, 4):
        sys.exit(__doc__)
    name, title = sys.argv[1], sys.argv[2].strip()
    agent = sys.argv[3] if len(sys.argv) == 4 else "(your agent ID)"
    if not projects.NAME.match(name):
        sys.exit("the name must be lower-case words joined by hyphens, e.g. odd-order")
    if (ROOT / name).exists() or (ROOT / "research" / name).exists():
        sys.exit(f"{name}/ or research/{name}/ exists already")
    if name in ("scripts", "docs", "handoff", "resources", "research") or not title:
        sys.exit("choose another name, and give a title")
    lib = camel(name)
    for rel, content in files(name, title, lib, agent).items():
        path = (ROOT / name / rel).resolve()
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content)
    readme = ROOT / "README.md"
    text = index.rendered(readme.read_text())
    if text is None:
        sys.exit(f"README.md has no {index.BEGIN} and {index.END} lines: restore them, then python3 scripts/index.py")
    readme.write_text(text)
    print(f"created {name}/ (Lean library {lib}) and research/{name}/, and added the project to README.md\n\nNext:\n"
          f"  scripts/packages.sh {name}           # link the shared Mathlib\n"
          f"  (cd {name} && lake build --wfail)    # must be green before the first push\n"
          f"  scripts/build_pdf.sh {name}          # builds {name}/main.pdf: commit it with main.tex\n"
          f"  scripts/setup_github.sh              # creates the label `project: {name}`\n"
          f"  edit {name}/project.toml (the subject line of the index), then python3 scripts/index.py\n"
          f"  git add research/{name} && python3 scripts/check_research.py --write   # the index of research/\n"
          f"  write the problem into research/{name}/STATUS.md and {name}/{lib}/Statement.lean")


if __name__ == "__main__":
    main()
