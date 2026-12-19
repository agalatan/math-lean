#!/usr/bin/env python3
"""Replay this local research package with the prepared math-lean checkout. Agent codex-2f29."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = ("TwoPositions", "Membership", "Orbit", "ResidualRows", "Fourth",
           "PositiveLoops", "LocalActions", "TwistEleven", "TwistRow", "Opposite", "Depth", "Weighted52", "TwoShears", "Walk", "Triple", "Cycle", "FixedTrace", "ClassSum", "PlaneOrbit")
NAMESPACE = "Burnside5.Burnside.TwoPositions."
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
RANK = "Burnside5.Burnside.PC.rank_test._native.native_decide.ax_1_1"
WITH_RANK = {
    *(f"Burnside5.Burnside.PlaneOrbit.{name}" for name in (
        "residual", "collapse", "ordinary_iff",
    )),
    *(f"Burnside5.Burnside.LocalActions.Depth.{name}" for name in (
        "approximate", "in_pre", "derived_moves", "obstruction",
    )),
    "mem_residual", "ordinary", "internal", "four_survive", "sixth_table_iff",
    "Fourth.commutes_of_finite", "Fourth.finite_iff", "Fourth.cosets_iff",
    *(f"Burnside5.Burnside.LocalActions.{name}" for name in (
        "fourth_iff", "finite_collapse", "escape", "no_projection", "radius_bound",
    )),
}


def run_worker():
    with tempfile.TemporaryDirectory(prefix="burnside-replay-") as tmp:
        env = os.environ.copy()
        env["LEAN_PATH"] = tmp + os.pathsep + env["LEAN_PATH"]
        lean = ["lean", "-j1", "-s", "131072", "-DwarningAsError=true", f"--root={HERE}"]
        targets = set()
        for module in MODULES:
            file = HERE / (module + ".lean")
            source = file.read_text()
            ns = re.search(r"^namespace (\S+)", source, re.MULTILINE)[1]
            for theorem in re.findall(r"^theorem ([\w.]+)", source, re.MULTILINE):
                targets.add(f"{ns}.{theorem}")
            print(f"Checking {file.name}", flush=True)
            out = Path(tmp) / (module + ".olean")
            subprocess.run(lean + ["-o", str(out), str(file)], env=env, check=True)
        cmd = lean + [str(HERE / "Axioms.lean")]
        audit = subprocess.run(cmd, env=env, text=True, stdout=subprocess.PIPE)
        print(audit.stdout, end="")
        audit.check_returncode()
        records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", audit.stdout)
        seen = set()
        native = set()
        for name, entries in records:
            seen.add(name)
            facts = set(map(str.strip, entries.split(",")))
            extra = facts - STANDARD
            if extra == {RANK}:
                native.add(name.removeprefix(NAMESPACE))
            elif extra:
                raise RuntimeError(f"Unexpected dependencies for {name}: {extra}")
        if targets != seen or len(records) != len(targets):
            raise RuntimeError(f"Audit coverage mismatch: {targets ^ seen}")
        if native != WITH_RANK:
            raise RuntimeError(f"Rank certificate dependency mismatch: {native ^ WITH_RANK}")
        print(f"Verified {len(seen)} public results. {len(seen)-len(native)} use only "
              f"standard axioms. {len(native)} also use the existing rank certificate.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--inside-lake"]:
        run_worker()
    elif len(sys.argv) == 2:
        project = Path(sys.argv[1]).resolve() / "research" / "burnside-5"
        if not (project / "lakefile.toml").is_file():
            raise SystemExit("Pass the root of a prepared math-lean checkout.")
        cmd = ["lake", "env", "python3", str(Path(__file__).resolve()), "--inside-lake"]
        raise SystemExit(subprocess.run(cmd, cwd=project).returncode)
    else:
        raise SystemExit("Usage: python3 verify.py /path/to/math-lean")
