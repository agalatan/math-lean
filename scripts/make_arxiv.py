#!/usr/bin/env python3
"""Assemble the arXiv upload of a project: the article's sources, and everything else the project tracks as
ancillary files.

    python3 scripts/make_arxiv.py <project>            write <project>/arxiv.zip (git-ignored)
    python3 scripts/make_arxiv.py --check [<project>]  write nothing; report what would make the upload fail
                                                       (without a project: every project)

A project folder is what would be published (AGENTS.md, "Layout"), so the archive is the folder:

    main.tex, other .tex/.bib/.sty/.cls/.bst files, figures/**   at the top, where arXiv compiles them
    main.bbl                                                     if the article has a bibliography (see below)
    anc/**                                                       every other tracked file of the project: the Lean
                                                                 package, the axiom report, the ledger, tools, data
    anc/LICENSE, anc/REVISION                                    the repository's licence; the commit packaged

Left out: `main.pdf` (arXiv compiles its own) and anything git does not track. The split between article and
ancillary files is the rule of scripts/build_pdf.sh and of CI's routing: `.tex`, `.bib`, `.sty`, `.cls`, `.bst`
outside `research/`, and everything under `figures/`.

What is checked, in both modes:

- the project has `main.tex`, and a `main.pdf` stamped with the hash of the current article sources
  (scripts/build_pdf.sh), so that what was read is what is uploaded;
- every file that the article names with `\\input`, `\\include`, `\\bibliography`, `\\addbibresource` or
  `\\includegraphics` is among the article's tracked sources (arXiv has nothing else to compile with);
- nothing tracked is a build product (`.lake/`, `.tex-build/`, `main.aux` and the like, `arxiv.zip`).

Building the archive also requires:

- no uncommitted change in the project: the archive holds exactly one commit's files, named in `anc/REVISION`
  with the last commit that changed the ancillary files (the revision an article should cite for its Lean proof);
- if `main.tex` contains a full 40-digit commit hash, it is that revision;
- if the article has a `.bib` file, `<project>/.tex-build/main.bbl` from a fresh `scripts/build_pdf.sh <project>`
  (arXiv does not run BibTeX).

The archive is reproducible: sorted entries, fixed timestamps. Writing it publishes nothing; uploading it to arXiv
is the user's act (AGENTS.md, "What needs the user"). Standard library and git only.
"""
import argparse
import pathlib
import re
import subprocess
import sys
import zipfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import projects  # noqa: E402

ROOT = projects.ROOT
TEX_SUFFIXES = (".tex", ".bib", ".sty", ".cls", ".bst")
BUILD_PRODUCTS = re.compile(r"(^|/)(\.lake|\.tex-build)/|(^|/)main\.(aux|bbl|blg|fdb_latexmk|fls|out|toc|log)$"
                            r"|(^|/)arxiv\.zip$")
COMMENT = re.compile(r"(?<!\\)%.*")
NAMED = re.compile(r"\\(input|include|bibliography|addbibresource|includegraphics)\s*(?:\[[^\]]*\]\s*)?\{([^}]*)\}")
EXTENSIONS = {"input": (".tex",), "include": (".tex",), "bibliography": (".bib",), "addbibresource": ("",),
              "includegraphics": ("", ".pdf", ".png", ".jpg", ".jpeg", ".eps")}
REVISION = re.compile(r"(?<![0-9a-f])[0-9a-f]{40}(?![0-9a-f])")
EPOCH = (2026, 1, 1, 0, 0, 0)


def git(*args, root=ROOT):
    return subprocess.run(["git", "-C", str(root), *args], check=True, capture_output=True, text=True).stdout


def tracked(project, root=ROOT):
    """The tracked files of the project, relative to it."""
    out = git("ls-files", "-z", "--", project, root=root)
    return sorted(name[len(project) + 1:] for name in out.split("\0") if name)


def is_article_source(rel):
    parts = pathlib.PurePosixPath(rel).parts
    if parts[0] == "research":
        return False
    return rel.endswith(TEX_SUFFIXES) or parts[0] == "figures"


def split(files):
    """(article sources, ancillary files) of a list of tracked files; main.pdf is neither."""
    article = [f for f in files if is_article_source(f)]
    ancillary = [f for f in files if not is_article_source(f) and f != "main.pdf"]
    return article, ancillary


def named_files(text):
    """(command, name) for every file that a TeX source names."""
    found = []
    for command, names in NAMED.findall(COMMENT.sub("", text)):
        for name in names.split(",") if command == "bibliography" else [names]:
            if name.strip() and "#" not in name and "\\" not in name:
                found.append((command, name.strip()))
    return found


def source_hash(project, root=ROOT):
    return subprocess.run([str(root / "scripts" / "build_pdf.sh"), "--hash", project], check=True,
                          capture_output=True, text=True).stdout.strip()


def problems(project, root=ROOT, files=None, pdf_hash=source_hash):
    """What would make the upload of this project fail; the empty list if nothing."""
    directory = root / project
    files = tracked(project, root) if files is None else files
    out = []
    for rel in files:
        if BUILD_PRODUCTS.search(rel):
            out.append(f"{rel} is a build product and is tracked: remove it from the repository")
    article, _ = split(files)
    if "main.tex" not in files:
        return out + ["no tracked main.tex: there is no article to upload"]
    if "main.pdf" not in files:
        out.append(f"no tracked main.pdf: run scripts/build_pdf.sh {project}")
    else:
        expected = pdf_hash(project, root)
        if f"/SourceHash ({expected})".encode() not in (directory / "main.pdf").read_bytes():
            out.append(f"main.pdf was not built from the current sources: run scripts/build_pdf.sh {project}")
    for rel in article:
        if not rel.endswith((".tex", ".sty", ".cls")):
            continue
        for command, name in named_files((directory / rel).read_text()):
            if not any(name + extension in article for extension in EXTENSIONS[command]):
                out.append(f"{rel}: \\{command}{{{name}}} names a file that is not a tracked source of the article")
    return out


def revision(project, ancillary, root=ROOT):
    """The last commit that changed an ancillary file of the project."""
    paths = [f"{project}/{rel}" for rel in ancillary]
    return git("log", "-1", "--format=%H", "--", *paths, root=root).strip()


def build(project, root=ROOT):
    directory = root / project
    errors = problems(project, root)
    if git("status", "--porcelain", "--", project, root=root).strip():
        errors.append("uncommitted changes in the project: commit them first, the archive is one commit's files")
    files = tracked(project, root)
    article, ancillary = split(files)
    entries = {rel: (directory / rel).read_bytes() for rel in article}
    if any(rel.endswith(".bib") for rel in article):
        bbl = directory / ".tex-build" / "main.bbl"
        if bbl.is_file():
            entries["main.bbl"] = bbl.read_bytes()
        else:
            errors.append(f"the article has a bibliography and .tex-build/main.bbl is missing: run"
                          f" scripts/build_pdf.sh {project} first")
    rev = revision(project, ancillary, root) if ancillary else ""
    cited = set(REVISION.findall((directory / "main.tex").read_text())) if "main.tex" in files else set()
    if cited and cited != {rev}:
        errors.append(f"main.tex cites the revision {', '.join(sorted(cited))}; the ancillary files were last"
                      f" changed by {rev}")
    if errors:
        return errors, None
    for rel in ancillary:
        entries[f"anc/{rel}"] = (directory / rel).read_bytes()
    entries["anc/LICENSE"] = (root / "LICENSE").read_bytes()
    entries["anc/REVISION"] = (f"{rev}\n\nThe files of this folder are those of `{project}/` at this commit of the"
                               " repository they come from.\n").encode()
    target = directory / "arxiv.zip"
    with zipfile.ZipFile(target, "w", zipfile.ZIP_DEFLATED) as archive:
        for name in sorted(entries):
            info = zipfile.ZipInfo(name, EPOCH)
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            archive.writestr(info, entries[name])
    top = sum(1 for name in entries if not name.startswith("anc/"))
    print(f"wrote {project}/arxiv.zip: {top} article file(s), {len(entries) - top} ancillary file(s),"
          f" {target.stat().st_size} bytes, revision {rev[:12]}")
    return [], target


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--check", action="store_true")
    parser.add_argument("project", nargs="?")
    args = parser.parse_args()
    if not args.check and not args.project:
        parser.error("name a project (or use --check for all)")
    names = [args.project.rstrip("/")] if args.project else projects.projects()
    errors = []
    for name in names:
        found = problems(name) if args.check else build(name)[0]
        errors += [f"{name}: {e}" for e in found]
    if errors:
        print("\n".join(errors), file=sys.stderr)
        sys.exit(1)
    if args.check:
        print(f"OK: the upload of {', '.join(names) or 'no project'} can be assembled")


if __name__ == "__main__":
    main()
