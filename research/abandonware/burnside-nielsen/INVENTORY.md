# External certificates for `burnside-nielsen`

Large binary certificates (`> 300 KB` or `.npz`) required to replay [`checks/Check.py`](checks/Check.py) are kept outside Git in the git-ignored local archive `handoff/gemini-6135-burnside-downloads/`, following [`docs/RESEARCH.md`](../../../docs/RESEARCH.md).

## Archive location and digests

| File | Archive location | Bytes | SHA-256 | Used by |
|---|---|---:|---|---|
| `Moments.npz` | `handoff/gemini-6135-burnside-downloads/Moments.npz` | 2010100 | `9942bf246c63d3ad69efd0943e4a46f2bc4bcbff52cfd5bdb2298e2b851325d0` | [`checks/Check.py`](checks/Check.py): 10,801 two-step words, $120 \times 120$ product table `Q`, 27-orbit integer functional `D`, factor matrix `F`, and truncated $\mathbb{F}_5$-group-algebra forms (`forms`) for the exact two-step slope obstruction $a_2 \ge 15001199991140 / 6000000000000 > 2.50019$ |
| `Paths.npz` | `handoff/gemini-6135-burnside-downloads/Paths.npz` | 1904834 | `23a8a2ead73f7402fcc75edda92b9e0b5e440469ffc000c9ccec4c818444235d` | [`checks/Check.py`](checks/Check.py): fifth-power loop extension values (`vals`) and path consistency certificates across 160 tagged configurations (43 distinct labels), certifying the separate-block loop obstruction $> 2.45$ |

## Regenerated single-file Lean proof (not stored)

In [`lean/cocycles/`](lean/cocycles/README.md), running `node Merge.mjs` from `lean/cocycles/` deterministically concatenates the 39 proof modules (`BurnsideCocycles.lean` and the 38 modules under `BurnsideCocycles/`) in dependency order to produce `BoundedExponent.lean` (`159540` bytes, SHA-256 `98657f976f52815c762e75c749d802a3b42a9d2fb0c9a0596410f7ba0635d603` in the original `Burnside-Cocycles-Lean.zip` manifest). Only the modular sources and `Merge.mjs` are tracked in Git.
