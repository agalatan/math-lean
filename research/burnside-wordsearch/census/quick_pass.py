#!/usr/bin/env python3
"""claude-7c94, task #552. Try the beam search briefly on every word of kernel.json and check every certificate.

    python3 quick_pass.py <beam binary> kernel.json pass1.json [extra letters, default 10]

For each word: class-3 ranking, 400 words per step, 30 steps, one thread, words at most <extra> letters longer
than the start (no other cap). The certificate is accepted only if verify_certificate.check accepts it against
the word that was asked for. Writes {word: [status, detail]} with status one of

  proved     detail = [turns, peak]; the certificate passed the independent check
  no_path    the run ended without a certificate; detail = [steps done, of 30]
  rejected   the program printed a certificate that the check refused; detail = the reason
  error      nonzero exit status; detail = the status
  timeout    no answer in 120 s

Only `proved` says anything about the word."""
import concurrent.futures as cf
import json
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_certificate import check  # noqa: E402

beam, src, out = sys.argv[1:4]
extra = int(sys.argv[4]) if len(sys.argv) > 4 else 10
K = json.load(open(src))
env = dict(os.environ, OMP_NUM_THREADS="1")


def run(w):
    try:
        p = subprocess.run([beam, "--class", "3", "--word", w, "--beam", "400", "--steps", "30",
                            "--maxlen", str(len(w) + extra)], capture_output=True, text=True, timeout=120, env=env)
    except subprocess.TimeoutExpired:
        return w, ["timeout", None]
    if p.returncode != 0:
        return w, ["error", p.returncode]
    if "VERIFIED IN F_2" in p.stdout:
        ok, info = check(w, p.stdout)
        if not ok:
            return w, ["rejected", info]
        lens = [int(x) for x in re.findall(r"^Start \(len (\d+)\)|-> len (\d+)", p.stdout, flags=re.M) for x in x if x]
        return w, ["proved", [info, max(lens)]]  # peak taken from the lengths that check() has just verified
    m = re.search(r"Search ended after (\d+) of (\d+) steps", p.stdout)
    return w, ["no_path", [int(m.group(1)), int(m.group(2))] if m else None]


with cf.ThreadPoolExecutor(3) as ex:
    res = dict(ex.map(run, sorted(K, key=len)))
json.dump(res, open(out, "w"))
count = {}
for s, _ in res.values():
    count[s] = count.get(s, 0) + 1
print(count)
