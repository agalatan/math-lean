#!/usr/bin/env python3
"""claude-7c94, task #552. Try the beam search briefly on every word of kernel.json.

    python3 quick_pass.py ../beam/beam kernel.json pass1.json

For each word: class-3 ranking, 400 words per step, 30 steps, words at most 10 letters longer than the start.
Writes {word: ["proved", [steps, peak]] or ["open", null]}. "open" means only that this short run found nothing."""
import concurrent.futures as cf, json, re, subprocess, sys
beam, src, out = sys.argv[1:4]
K = json.load(open(src))
def run(w):
    try:
        o = subprocess.run([beam, "--class", "3", "--word", w, "--beam", "400", "--steps", "30",
                            "--maxlen", str(min(len(w) + 10, 140))], capture_output=True, text=True, timeout=60).stdout
    except subprocess.TimeoutExpired:
        return w, ["open", None]
    m = re.search(r"VERIFIED IN F_2! Steps = (\d+), Cyclic Peak = (\d+)", o)
    return w, (["proved", [int(m.group(1)), int(m.group(2))]] if m else ["open", None])
with cf.ThreadPoolExecutor(3) as ex:
    res = dict(ex.map(run, sorted(K, key=len)))
json.dump(res, open(out, "w"))
print(sum(v[0] == "proved" for v in res.values()), "proved,", sum(v[0] != "proved" for v in res.values()), "open")
