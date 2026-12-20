"""Build selected Lean files in a clean directory, one process per module."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
core = here.parents[1] / "burnside-5"
sources = sorted(p for sub in ("Lean", "Formal") for p in (here / sub).glob("*.lean"))
modules = {p.stem: p for p in sources}
if len(sources) != len(modules):
    raise ValueError("Repeated module name")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("modules", nargs="*", help="module names, e.g. Sixty Orbit60")
parser.add_argument("--all", action="store_true", help="include the full matrix calculations")
parser.add_argument("--env", action="store_true", help="use prepared Lean 4.36 and LEAN_PATH")
args = parser.parse_args()
targets = list(modules) if args.all else (args.modules or ["Single", "Orbit60"])
order = []
external = set()


def visit(name):
    if name in order:
        return
    if name not in modules:
        parser.error(f"unknown local module {name}")
    for dep in re.findall(r"^import (\S+)", modules[name].read_text(), re.M):
        if dep in modules:
            visit(dep)
        else:
            external.add(dep)
    order.append(name)


for target in targets:
    visit(target)

if not args.env:
    subprocess.run(["lake", "build", "--wfail", *sorted(external)], cwd=core, check=True)
    subprocess.run(["lake", "env", sys.executable, str(here / "verify_lean.py"),
                    "--env", *targets], cwd=core, check=True)
    raise SystemExit

with tempfile.TemporaryDirectory() as tmp:
    env = dict(os.environ)
    env["LEAN_PATH"] = tmp + os.pathsep + env.get("LEAN_PATH", "")
    for name in order:
        p = modules[name]
        print("Checking", name, flush=True)
        subprocess.run([env.get("LEAN", "lean"), "-j1", "-s", "131072", "-DwarningAsError=true",
                        f"--root={p.parent}", "-o", str(Path(tmp) / f"{name}.olean"), str(p)],
                       cwd=core, env=env, check=True)
