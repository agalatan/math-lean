"""codex-2f29. Check all public proofs, finite computations and scan inputs."""
from pathlib import Path
import argparse, os, re, subprocess, sys
from tempfile import TemporaryDirectory
from hashlib import sha256

HERE = Path(__file__).resolve().parent
MODULES = ("InnerMatches InnerCyclic InnerFC InnerResidual InnerEscape InnerProducts InnerDepth InnerLoop InnerZeros InnerCentral "
           "Engel Three Weights Collisions AnyThree Multiplier Conjugates Exclusion "
           "Characters Residues Expansion Support").split()
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
AX = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", re.S)
ID = "8d3a7c71e762de7fe878f02422f26cfc0773c55e"


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def run(args, cwd=HERE, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout, flush=True)
        p.check_returncode()
    return p.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="path to math-lean checkout")
    parser.add_argument("--env", action="store_true", help="already in the built Lean environment")
    args = parser.parse_args()
    root = args.repo.resolve()
    core = root/"research/burnside-5"
    dep = root/"research/burnside-positions/TwoPositions.lean"
    check(sha256(dep.read_bytes()).hexdigest() ==
          "be24eaebd35a68aed1945759e51b7543071fbd0b18ee547f60c7c3d7cbef59fd",
          "TwoPositions.lean differs from the checked dependency")
    if not args.env:
        subprocess.run(["lake", "build", "--wfail", "Burnside5.Core.EngelCriterion",
                        "Burnside5.Core.ShiftCentralizer", "Burnside5.Core.LFOrbit"],
                       cwd=core, check=True)
        subprocess.run(["lake", "env", sys.executable, str(HERE/"verify.py"),
                        str(root), "--env"], cwd=core, check=True)
        return
    print("codex-2f29. Reference checkout", ID, flush=True)
    version = run(["lean", "--version"], core).strip()
    check("version 4.36.0" in version, version)
    print(version)
    check({f.stem for f in HERE.glob("*.lean")} == set(MODULES), "module list mismatch")
    with TemporaryDirectory() as temp:
        env = dict(os.environ)
        env["LEAN_PATH"] = temp + os.pathsep + env["LEAN_PATH"]
        seen = set()
        for mod in ["TwoPositions"] + MODULES:
            file = dep if mod == "TwoPositions" else HERE/(mod+".lean")
            source = file.read_text()
            out = run(["lean", "-j1", "-s", "131072", "-DwarningAsError=true",
                       "--root="+str(file.parent), "-o", str(Path(temp)/(mod+".olean")),
                       str(file)], core, env)
            if mod == "TwoPositions":
                print("Rebuilt TwoPositions.lean", flush=True)
                continue
            decl = re.findall(r"^theorem\s+(\S+)", source, re.M)
            reports = AX.findall(out.replace("does not depend on any axioms", "depends on axioms: []"))
            check(sorted(decl) == sorted(x.rsplit(".", 1)[-1] for x, _ in reports),
                  "axiom report mismatch in "+mod+"\n"+out)
            for name, axioms in reports:
                check(name not in seen and set(filter(None, re.split(r",\s*", axioms.strip()))) <= STANDARD,
                      "unapproved or duplicate report for "+name+" "+axioms)
                seen.add(name)
                print(name, "["+" ".join(axioms.split())+"]", flush=True)
        print("Verified", len(seen), "public theorems with only standard axioms.", flush=True)
    for name in ("Signed.py", "Obstruction.py", "Sharp.py"):
        print(name, flush=True)
        print(run([sys.executable, "-B", str(HERE/name)]).strip(), flush=True)
    js = run(["node", str(HERE/"InnerCheck.mjs"), str(root)])
    print(js[js.index("Inner differences,"):].strip(), flush=True)
    print(run([sys.executable, "-B", str(HERE/"scans/replay.py"), str(root)]).strip())
    print("All checks passed. The ordinary finiteness question remains open.")


if __name__ == "__main__":
    main()
