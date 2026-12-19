"""codex-2f29. Check all public statements with a fresh Lean output folder."""
from pathlib import Path
import tempfile
import os
import subprocess
import re
import sys

HERE = Path(__file__).resolve().parent
MODULES = ("Transfer", "Compression", "ModuleTest", "Sixteen")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit():
    with tempfile.TemporaryDirectory(prefix="paired-") as temp:
        env = os.environ.copy()
        env["LEAN_PATH"] = temp + os.pathsep + env["LEAN_PATH"]
        lean = ["lean", "-j1", "-s", "131072", "-DwarningAsError=true"]
        targets = []
        for m in MODULES:
            source = (HERE / (m + ".lean")).read_text()
            ns = re.search(r"^namespace (\S+)", source, re.M)[1]
            targets.extend(f"{ns}.{n}" for n in re.findall(r"^theorem (\w+)", source, re.M))
            proc = subprocess.run(lean + ["--root=" + str(HERE), "-o", str(Path(temp) / (m + ".olean")),
                                         str(HERE / (m + ".lean"))], env=env, text=True, stdout=subprocess.PIPE)
            if proc.returncode:
                print(proc.stdout)
                proc.check_returncode()
            print(f"{m}.lean checked", flush=True)
        a = Path(temp) / "Audit.lean"
        a.write_text("".join(f"import {m}\n" for m in MODULES)
                     + "".join(f"#print axioms {n}\n" for n in targets))
        report = subprocess.run(lean + ["--root=" + temp, str(a)], text=True,
                                env=env, stdout=subprocess.PIPE)
        print(report.stdout, end="")
        report.check_returncode()
        records = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",report.stdout)
        if sorted(t for t,_ in records) != sorted(targets):
            raise RuntimeError("Missing or repeated axiom records")
        for t, deps in records:
            extra = {v.strip() for v in deps.split(",") if v.strip()} - ALLOWED
            if extra:
                raise RuntimeError((t,extra))
        print(f"Verified {len(targets)} public theorems with only standard axioms.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--inside-lake"]:
        audit()
    elif len(sys.argv) == 2:
        project = Path(sys.argv[1]).resolve() / "research/burnside-5"
        subprocess.run(["lake", "env", "python3", "-B", str(Path(__file__).resolve()), "--inside-lake"],
                       cwd=project, check=True)
    else:
        raise SystemExit("Run python3 -B Verify.py ROOT after preparing the package.")
