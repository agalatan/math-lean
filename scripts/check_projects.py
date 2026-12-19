#!/usr/bin/env python3
"""Check the layout of every project (seconds; CI runs it on every push).

    python3 scripts/check_projects.py

For each project `<name>/` (a top-level directory with a `lakefile.toml`, scripts/projects.py):

- `<name>` is lower-case words joined by hyphens, and `lakefile.toml` has `name = "<name>"` and exactly one
  `[[lean_lib]]`, called `<Lib>`;
- these files exist: `README.md`, `lean-toolchain`, `lake-manifest.json`, `<Lib>.lean`, `Axioms.lean`,
  `axioms/required.txt` (naming at least one theorem); and `main.pdf` if there is a
  `main.tex` (the author builds it with scripts/build_pdf.sh and commits it; CI checks that it is current);
- there is no `<name>/research/`: a project is a finished product, and its ledger and notes live in the top-level
  `research/<name>/` (docs/RESEARCH.md);
- every Lean file is `<Lib>.lean`, `Axioms.lean` or lies under `<Lib>/`;
- **the statement stands alone:** `<Lib>/Statement.lean` exists, and it and the modules under `<Lib>/Statement/`
  import only Mathlib and each other;
- **nothing dangles:** once `<Lib>/MainResult.lean` exists, every module under `<Lib>/` is `<Lib>.MainResult` or
  one of the modules it imports, directly or through others (a module outside that closure is not used by the
  main results: it belongs in the top-level `research/`). Before that, in a project that is still only its
  statement, every module is imported by some Lean file of the project;
- **one namespace:** every declaration is in the namespace `<Lib>` (inside `namespace <Lib>` or
  `namespace <Lib>.…`, or with a name that starts with `<Lib>.`). Files under `<Lib>/ForMathlib/` are exempt:
  they extend Mathlib's own namespaces;
- **one axiom report:** `#print axioms` appears only in `Axioms.lean`, where every line is unique, and
  `Axioms.lean` imports `<Lib>`;
- **the main results are where a reader looks:** every theorem of `axioms/required.txt` is in `Axioms.lean` and is
  declared in `<Lib>/MainResult.lean` (in `<Lib>/Statement.lean` while there is no `MainResult.lean`);
- **the article has the common structure** (the model is `template/main.tex`): an abstract, an author, an appendix
  labelled `app:lean` with the subsections "The statement", "The results in Lean", "What is trusted" and
  "Differences between the paper and the formalization", and after it the section "Use of AI tools". Lean
  declarations are cited as `\\lean{Full.Name}`: every name cited has a line in `Axioms.lean`, and, once
  `MainResult.lean` exists, every theorem of `axioms/required.txt` is cited;
- `project.toml` gives the title, the subject and the stage of the project, and the stage agrees with the presence
  of `MainResult.lean` (scripts/index.py);
- the top-level `README.md` links to `<name>/README.md`, and its table of projects is the one that
  scripts/index.py generates.

It also prints notes, which do not fail the check: modules above 500 lines, and declarations named after a paper's
numbering (`theorem2`, `paper_lemma_3`), which say nothing to a reader of the Lean.

Exit status 0 iff every project passes. Standard library only.
"""
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_axioms  # noqa: E402
import check_sources  # noqa: E402
import index  # noqa: E402
import projects  # noqa: E402

ROOT = projects.ROOT
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)", re.M)


MODIFIERS = r"(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|public|nonrec|partial|meta)\s+)*"
OPEN = re.compile(rf"^\s*{MODIFIERS}(namespace|section|mutual)\b[ \t]*([\w.«»']*)")
CLOSE = re.compile(r"^\s*end\b")
DECL = re.compile(rf"^\s*{MODIFIERS}(theorem|lemma|def|abbrev|structure|class|inductive|opaque|instance)\s+"
                  r"([^\s:({\[⦃]+)")
PRINT_AXIOMS = re.compile(r"^\s*#print\s+axioms\b", re.M)
NUMBERED = re.compile(r"(?i)(^|[._])(paper_|(theorem|lemma|prop|proposition|cor|corollary|claim)_?\d+$)")
LONG_MODULE = 500
MAX_SHOWN = 60


def declarations(text):
    """(line, full name, inside) for every named declaration of a Lean source: `full name` includes the enclosing
    namespaces, and `inside` is the dotted path of those namespaces ("" at the top level)."""
    stack, found = [], []
    for number, line in enumerate(check_sources.strip(text).splitlines(), 1):
        opened = OPEN.match(line)
        if opened:
            stack.append(opened.group(2) if opened.group(1) == "namespace" else None)
            continue
        if CLOSE.match(line):
            if stack:
                stack.pop()
            continue
        declared = DECL.match(line)
        if declared:
            short = declared.group(2)
            if declared.group(1) == "instance" and short in ("priority", ":"):
                continue
            inside = ".".join(part for part in stack if part)
            if short.startswith("_root_."):
                found.append((number, short[len("_root_."):], ""))
            else:
                found.append((number, f"{inside}.{short}" if inside else short, inside))
    return found


def closure(start, graph):
    """The modules reachable from `start` in the import graph (module -> imported modules)."""
    seen, todo = set(), [start]
    while todo:
        module = todo.pop()
        if module in seen or module not in graph:
            continue
        seen.add(module)
        todo.extend(graph[module])
    return seen


def notes(name, root=ROOT):
    """Remarks that do not fail the check."""
    directory, out = root / name, []
    for path in sorted(directory.rglob("*.lean")):
        rel = path.relative_to(directory)
        if ".lake" in rel.parts:
            continue
        text = path.read_text()
        lines = text.count("\n")
        if lines > LONG_MODULE:
            out.append(f"{name}: note: {rel} has {lines} lines (above {LONG_MODULE}): split it by topic")
        for number, full, _ in declarations(text):
            if NUMBERED.search(full):
                out.append(f"{name}: note: {rel}:{number}: {full} is named after a numbering, not after what it says")
    article = directory / "main.tex"
    if article.is_file():
        tex = TEX_COMMENT.sub("", article.read_text())
        if not re.search(r"\\author\{\s*[^\s}]", tex) or "\\email{" not in tex:
            out.append(f"{name}: note: main.tex is not signed (\\author and \\email, as in template/main.tex)")
    return out


TEX_COMMENT = re.compile(r"(?<!\\)%.*")
LEAN_SUBSECTIONS = ("The statement", "The results in Lean", "What is trusted",
                    "Differences between the paper and the formalization")
AI_SECTION = "\\section*{Use of AI tools}"
CITED = re.compile(r"\\lean\{([^}]*)\}")


def article_errors(text, requested, required, proved):
    """What the article lacks of the common structure, and Lean names that it cites wrongly.

    `requested` are the theorems of Axioms.lean, `required` the main results; `proved` says whether the project
    has its main results (then the article must cite each of them)."""
    tex = TEX_COMMENT.sub("", text)
    out = []
    for needle, what in (("\\begin{abstract}", "an abstract"), ("\\author{", "an \\author line"),
                         ("\\appendix", "\\appendix"), ("\\label{app:lean}", "the appendix on Lean, labelled app:lean"),
                         (AI_SECTION, "the section " + AI_SECTION)):
        if needle not in tex:
            out.append(f"main.tex: missing {what}")
    start = tex.find("\\label{app:lean}")
    if start >= 0:
        end = tex.find(AI_SECTION)
        if end < start:
            if end >= 0:
                out.append(f"main.tex: {AI_SECTION} comes after the appendix on Lean")
            end = len(tex)
        appendix, position = tex[start:end], 0
        for title in LEAN_SUBSECTIONS:
            found = appendix.find("\\subsection{" + title + "}", position)
            if found < 0:
                out.append(f"main.tex: the appendix on Lean needs \\subsection{{{title}}}, in the order of"
                           " template/main.tex")
            else:
                position = found
    cited = set(CITED.findall(tex)) - {"#1"}
    for theorem in sorted(cited - set(requested)):
        out.append(f"main.tex: \\lean{{{theorem}}} has no `#print axioms` line in Axioms.lean")
    if proved:
        for theorem in sorted(set(required) - cited):
            out.append(f"main.tex: the main result {theorem} is not cited (\\lean{{{theorem}}})")
    return out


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
    for rel in ("README.md", "lean-toolchain", "lake-manifest.json", f"{lib}.lean", f"{lib}/Statement.lean",
                "Axioms.lean", "axioms/required.txt"):
        if not (directory / rel).is_file():
            err(f"missing {rel}")
    if (directory / "research").exists():
        err(f"a project has no research/ folder: move it to the top-level research/{name}/")
    if (directory / "main.tex").is_file() and not (directory / "main.pdf").is_file():
        err(f"main.tex has no main.pdf: run scripts/build_pdf.sh {name} and commit the result")
    sources = [p for p in directory.rglob("*.lean") if ".lake" not in p.relative_to(directory).parts]
    texts = {path: path.read_text() for path in sources}
    imported, graph, declared = set(), {}, {}
    for path, text in texts.items():
        module = ".".join(path.relative_to(directory).with_suffix("").parts)
        graph[module] = IMPORT.findall(check_sources.strip(text))
        imported.update(graph[module])
        declared[module] = declarations(text)
    main_result = f"{lib}.MainResult"
    used = closure(main_result, graph) if main_result in graph else None
    for path in sorted(sources):
        rel = path.relative_to(directory)
        module = ".".join(rel.with_suffix("").parts)
        if rel.as_posix() != "Axioms.lean" and PRINT_AXIOMS.search(check_sources.strip(texts[path])):
            err(f"{rel}: `#print axioms` belongs in Axioms.lean only")
        if rel.as_posix() in (f"{lib}.lean", "Axioms.lean"):
            continue
        if rel.parts[0] != lib:
            err(f"{rel}: Lean files belong under {lib}/")
            continue
        if used is not None and module not in used:
            err(f"{rel}: {main_result} does not use {module} (not in its imports, direct or indirect):"
                " what the main results do not need belongs in the top-level research/")
        elif used is None and module not in imported:
            err(f"{rel}: no Lean file of the project imports {module}")
        if module == f"{lib}.Statement" or module.startswith(f"{lib}.Statement."):
            for other in graph[module]:
                if not (other == "Mathlib" or other.startswith(("Mathlib.", f"{lib}.Statement."))
                        or other == f"{lib}.Statement"):
                    err(f"{rel}: the statement imports {other}; it may import only Mathlib and {lib}.Statement.*")
        if len(rel.parts) > 1 and rel.parts[1] == "ForMathlib":
            continue
        for number, full, inside in declarations(texts[path]):
            if not (full == lib or full.startswith(f"{lib}.")):
                err(f"{rel}:{number}: {full} is outside the namespace {lib}")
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
        if (directory / "main.tex").is_file():
            for problem in article_errors((directory / "main.tex").read_text(), requested, required,
                                          main_result in graph):
                err(problem)
        home = main_result if main_result in graph else f"{lib}.Statement"
        stated = {full for _, full, _ in declared.get(home, [])}
        for theorem in sorted(set(required) - stated):
            err(f"axioms/required.txt names {theorem}, which {home.replace('.', '/')}.lean does not declare:"
                " the main results are stated there")
    for problem in index.metadata(name, root)[1]:
        err(problem)
    readme = root / "README.md"
    if readme.is_file() and f"({name}/README.md)" not in readme.read_text():
        err("the top-level README.md does not link to its README.md")
    return errors


def main():
    names = projects.projects()
    errors = [e for name in names for e in check(name)]
    reason = index.stale()
    if reason:
        errors.append(reason)
    for name in names:
        for note in notes(name):
            print(note)
    if errors:
        shown = errors[:MAX_SHOWN]
        print("\n".join(shown), file=sys.stderr)
        if len(errors) > len(shown):
            print(f"... and {len(errors) - len(shown)} more of the same kinds ({len(errors)} in all)", file=sys.stderr)
        sys.exit(1)
    print(f"OK: {len(names)} project(s): {', '.join(names) or 'none'}")


if __name__ == "__main__":
    main()
