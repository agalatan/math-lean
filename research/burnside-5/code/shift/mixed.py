"""Close all fully traced mixed two-letter paths in the short Fold graph.

codex-8e3d, #66. Executes the verified Shift inputs as in replay.py.
Reuse the source's final scan in each repair round and add explicit
assertions to the final verifier. See notes/PLACEMENTS.md.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from replay import verified_inputs


def main():
    inputs = verified_inputs(None)
    code = inputs["Fold.mjs"].decode()
    start = code.index(" const keys=new Map()")
    end = code.index(" console.log({choices,complete,closed,nonzero,distinct:samples.size})")
    # Keep the original final verifier. In the copy used to construct the
    # table, queue loops with wrong endpoints. Check labels separately below.
    scan = code[start:end]
    key = "  complete++"
    if scan.count(key) != 1:
        raise ValueError("Unexpected Fold source")
    scan = scan.replace(key, """  if(q[0]!==a)bad.push([a,[h,g,h,g,h,g,h,g,h,g]])
  complete++""")
    repair = ("if(!bad.length){\n" + scan +
              " console.log('Additional mixed loops',bad.length)\n"
              " for(const [a,w] of bad.slice(0,8))console.log('Vertex and root',a,w[0],w[1])\n}\n")
    # A returned label at the base for a pair of pure generators is the
    # expected formal fifth power. Separate this from every other label.
    code = code[:end] + """ assert.equal(complete,10852)
 assert.equal(complete,closed)
 assert.equal(nonzero,8)
""" + code[end:]
    code = code.replace("  nonzero++;samples.add(q[1])",
                        "  assert(a===0 && [28,29].includes(Math.abs(g)) && [28,29].includes(Math.abs(h)))\n"
                        "  nonzero++;samples.add(q[1])")
    i = code.index("if(bad.length===0)break")
    code = code[:i] + repair + code[i:]
    with TemporaryDirectory(prefix="math-lean-codex-8e3d-mixed-") as name:
        for path, data in inputs.items():
            (Path(name) / path).write_bytes(data)
        (Path(name) / "Mixed.mjs").write_text(code)
        env = os.environ.copy()
        for key in ("NODE_OPTIONS", "NODE_PATH", "NODE_COMPILE_CACHE"):
            env.pop(key, None)
        subprocess.run(["node", "--max-old-space-size=4400", "Mixed.mjs", "--one", "--scan"],
                       cwd=name, check=True, env=env)


if __name__ == "__main__":
    main()
