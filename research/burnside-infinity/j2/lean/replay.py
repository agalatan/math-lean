"""Use lake env python3 -B from research/burnside-5 with Burnside5.Core.SecondFortyTwo built."""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MODULES = """FiveCommutators J2Infinite ShortPentagon J2Orbit J2Product J2AnyOrbit J2Automorphism
J2Cocycle J2NormGeneral J2Twisted Model Cells Codes Rigidity Identify Classification
Translate Order LiteralMagnus Degree8 LiteralOrder""".split()


def main():
    source = [HERE / (name + ".lean") for name in MODULES]
    source.extend([
        HERE.parent / "search/J2Square.lean",
        HERE.parent / "control/J1Fractional.lean",
        HERE.parents[2] / "burnside-widths/lean/magnus/J1.lean",
        HERE.parent / "control/Probe.lean",
    ])
    with TemporaryDirectory(prefix="j2-") as directory:
        build = Path(directory).resolve()
        env = os.environ.copy()
        env["LEAN_PATH"] = str(build) + os.pathsep + env["LEAN_PATH"]
        for src in source:
            print("Checking", src.name, flush=True)
            file = build / src.name
            shutil.copyfile(src, file)
            subprocess.run([env.get("LEAN", "lean"), "-j1", "-s", "131072",
                            "-DwarningAsError=true", "--root=" + str(build),
                            "-o", str(file.with_suffix(".olean")), str(file)],
                           env=env, check=True)


if __name__ == "__main__":
    main()
