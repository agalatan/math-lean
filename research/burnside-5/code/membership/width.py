"""Run the cyclic length extension with checked Membership inputs. codex-8e3d, #72."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from replay import verified_inputs

if __name__ == "__main__":
    inputs, _ = verified_inputs(None)
    with TemporaryDirectory(prefix="math-lean-codex-8e3d-width-") as name:
        tmp = Path(name)
        for f in ("Central.mjs", "Sift.mjs", "target.mjs", "hww.json", "tails.json"):
            (tmp / f).write_bytes(inputs[f])
        (tmp / "width.mjs").write_bytes(Path(__file__).with_suffix(".mjs").read_bytes())
        subprocess.run(["node", "width.mjs"], cwd=tmp, check=True)
