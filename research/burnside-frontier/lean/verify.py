"""Compile research/burnside-frontier Lean modules with -DwarningAsError=true and audit all axioms."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

repo = (
    Path(sys.argv[1]).resolve()
    if len(sys.argv) > 1 and not sys.argv[1].startswith("--")
    else Path(__file__).resolve().parents[3]
)
core = repo / "research/burnside-5"
for i, arg in enumerate(sys.argv):
    if arg == "--core" and i + 1 < len(sys.argv):
        core = Path(sys.argv[i + 1]).resolve()

here = Path(__file__).resolve().parent
new = [
    here / "PositiveGapAndCentralizerFrontier.lean",
    here / "BridgeGrowthAndDecagon.lean",
    here / "DecagonPotentialsAndSyllableFiltration.lean",
    here / "StatementAndAdjacency.lean",
    here / "StatementAndConsecutiveTriple.lean",
    here / "PerfectSupportsAndRowObstruction.lean",
    here / "FourHitsAndSubnormalClassTwo.lean",
    here / "TwoCentralizationsAndShiftOrbits.lean",
    here / "CollisionDescentAndSingleInput.lean",
    here / "CellCosetsAndNormalizerGrowth.lean",
    here / "InfiniteOrderJ2AndClass6.lean",
    here / "AdianAutomorphismsAndMorseWitness.lean",
    here / "AdianCharacterAndLevelBounds.lean",
    here / "PartnerEdgesAndShearIntertwiner.lean",
    here / "DirectNormsAndShearArray.lean",
    here / "DirectNormsAndQueueDefect.lean",
    here / "MirrorPeakAndClassSeven.lean",
    here / "GlobalPerimeterAndCoverObstructions.lean",
    here / "Z0EquivarianceAndClass3Obstructions.lean",
]
modules = [*new]

if "--env" not in sys.argv:
    local = {s.stem for s in modules}
    targets = sorted(
        {
            dep
            for src in modules
            for dep in re.findall(r"^import (\S+)", src.read_text(), re.M)
            if dep not in local
        }
    )
    subprocess.run(["lake", "build", "--wfail", *targets], cwd=core, check=True)
    cmd = [
        "lake",
        "env",
        sys.executable,
        str(here / "verify.py"),
        str(repo),
        "--core",
        str(core),
        "--env",
    ]
    subprocess.run(cmd, cwd=core, check=True)
    raise SystemExit

if {p.stem for p in here.glob("*.lean")} != {p.stem for p in new}:
    raise RuntimeError("Update the local module list in verify.py")

standard = {"propext", "Classical.choice", "Quot.sound"}

with tempfile.TemporaryDirectory() as temp:
    env = dict(os.environ)
    env["LEAN_PATH"] = temp + os.pathsep + env.get("LEAN_PATH", "")
    for src in modules:
        print(f"compiling {src.name}...", flush=True)
        args = [
            "lean",
            "-j2",
            "-s",
            "131072",
            "-DwarningAsError=true",
            "--root=" + str(src.parent),
            "-o",
            str(Path(temp) / (src.stem + ".olean")),
            str(src),
        ]
        p = subprocess.run(
            args,
            cwd=core,
            env=env,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        if p.returncode:
            print(p.stdout)
            p.check_returncode()
        if src in new:
            text = src.read_text()
            code_only = re.sub(r"/-.*?-/", "", text, flags=re.S)
            code_only = re.sub(r"--.*", "", code_only)
            tokens = re.findall(r"\b\w+\b", code_only)
            if "sorry" in tokens or "native_decide" in tokens:
                raise RuntimeError(f"Forbidden sorry or native_decide token in {src.name}")
            names = re.findall(r"^theorem (\S+)", text, re.M)
            flat_out = " ".join(p.stdout.split())
            reports = re.findall(
                r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                flat_out,
            )
            if [name.split(".")[-1] for name, _ in reports] != names:
                raise RuntimeError(
                    f"Axiom report mismatch:\nexpected={names}\ngot={reports}\n{p.stdout}"
                )
            print("\n=== Verbatim #print axioms output ===")
            print(p.stdout.strip())
            print("=== Axiom audit ===")
            for name, deps in reports:
                used = {s.strip() for s in deps.split(",") if s.strip()}
                extra = used - standard
                if extra:
                    raise RuntimeError(f"Non-standard axioms in {name}: {sorted(extra)}")
                print(f"{name}: {sorted(used)}")
            print(
                f"ALL {len(names)} PUBLIC THEOREMS VERIFIED (0 warnings, standard axioms only)."
            )
