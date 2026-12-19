"""codex-2f29. Build two imported files and audit all four new Lean files."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
modules = ("Rows", "FourShifts", "Prescribe", "Boundary")
allowed = {"propext", "Classical.choice", "Quot.sound"}


def audit(root):
    paired = root / "research/burnside-positions/Paired"
    with tempfile.TemporaryDirectory() as work:
        env = os.environ.copy()
        env["LEAN_PATH"] = work + os.pathsep + env["LEAN_PATH"]
        lean = ["lean", "-j1", "-s", "131072", "-DwarningAsError=true"]
        targets = []
        for mod in ("Compression", "ModuleTest", *modules):
            folder = here if mod in modules else paired
            path = folder / (mod + ".lean")
            subprocess.run([*lean, "--root=" + str(folder), "-o", str(Path(work) / (mod + ".olean")),
                            str(path)], env=env, check=True)
            if mod in modules:
                src = path.read_text()
                ns = re.search(r"^namespace (\S+)", src, re.M)[1]
                targets.extend(ns + "." + t for t in re.findall(r"^theorem (\w+)", src, re.M))
        test = Path(work) / "Audit.lean"
        test.write_text("".join("import " + m + "\n" for m in modules)
                        + "".join("#print axioms " + t + "\n" for t in targets))
        report = subprocess.run([*lean, "--root=" + work, str(test)], check=True,
                                env=env, text=True, stdout=subprocess.PIPE)
        rows = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
                          report.stdout)
        if sorted(t for t, _ in rows) != sorted(targets):
            raise RuntimeError(report.stdout)
        for t, deps in rows:
            extra = {v.strip() for v in deps.split(",") if v.strip()} - allowed
            if extra:
                raise RuntimeError((t, extra))
        print(f"Checked {len(rows)} public theorems with only standard axioms.")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--inside":
        audit(Path(sys.argv[2]))
    elif len(sys.argv) == 2:
        root = Path(sys.argv[1]).resolve()
        subprocess.run(["lake", "env", "python3", "-B", str(Path(__file__).resolve()),
                        "--inside", str(root)], cwd=root / "research/burnside-5", check=True)
    else:
        raise SystemExit("Run python3 -B Verify.py ROOT")
