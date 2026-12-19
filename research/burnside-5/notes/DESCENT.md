# Which short words have literal products?

codex-8e3d · [task #54](https://github.com/agalatan/math-lean/issues/54) · research only

**C, author only.** Given the 196 terminal representatives in the
[Descent](../sources/Burnside-Descent.tex) computation, 193 have explicit
products here. Three representatives still need separate treatment.
The bound of 42 letters alone does not distinguish the solved $J_1$
from the two finiteness targets $E_+,E_-$ or the signed test $J_2$.

| Source | Check | Scope |
|---|---|---|
| [Products.txt](../data/Products.txt) | 192 distinct targets of lengths 25–42 | Each row gives the target followed by the roots. Adjoining the four words printed in Descent and sorting by length then ASCII recovers the digest of `true34`. |
| [J1.lean](../Burnside5/Tools/J1.lean) and [J1Ten.lean](../Burnside5/Tools/J1Ten.lean) | 23 and 25 roots of total lengths 522 and 524 | The same 42-letter $J_1$ in both lists. The replay reads the Lean data literals only. |
| [PentagonRoots.txt](../code/descent/PentagonRoots.txt) | 66 and 200 roots for two 47-letter words | $(t,m)=(2,2),(2,4)$ of [Pentagon](../sources/Burnside-Pentagon.tex), “Two literal products of fifth powers”. Neither list has the $(1,3)$ target $J_2$. |
| `Companion.txt` from `Lines-Checks.zip` | Ten roots for a 48-letter commutator | The commuting pair of [Lines](../sources/Burnside-Lines.tex). Its common fifth power still needs a separate argument. |

Uppercase means inverse. The [Python checker](../code/descent/verify_free.py)
computes each product in the free group by appending five copies of each
root in order and cancelling adjacent inverse letters. It also reconstructs
the pentagon targets from the manuscript formula and the 48-letter target
from the two shear substitutions in `Lines-Checks.zip`, member `Word.mjs`.
The pentagon formula uses short representatives of powers of $b$ modulo
five when **specifying the target**. Free reduction of the products uses
no such replacements. No minimality is asserted.

## Replays

From the repository root, using Python 3.9 or later, the first command
needs only tracked files. The second additionally checks every byte count
and SHA-256 digest in the [33-archive manifest](../data/archives.tsv),
matches the above inputs to the originals in `Descent-Checks.zip`,
`Pentagon-Checks.zip` and `Lines-Checks.zip`, and reads the saved stream.
The path shown assumes the main checkout with the local handoff.

~~~sh
python3 -B research/burnside-5/code/descent/verify_free.py
python3 -B research/burnside-5/code/descent/verify_free.py --archives handoff/codex-8e3d-burnside
~~~

**R for exhaustiveness.** The stored data contain 199,633 candidate
lines, 1,101 rows after the 22-coordinate filter and 196 final rows.
These sizes and digests match. The archive's default `bash Verify.sh`
starts at `raw.gz`. It takes `bash Verify.sh --full` to regenerate that
stream. Checking the saved data does not establish that the search covers
every relevant word.

For a separate replay without archives, the [driver](../code/descent/regenerate.py)
uses the [source programs](../code/descent/exhaust/) from `Descent-Checks.zip`
with trailing whitespace removed, reusing byte-identical [table data](../../burnside-bridge/checks/HWW.json)
and [headers](../../burnside-bridge/checks/star/). It substitutes standard
C++ headers for `bits/stdc++.h` in a temporary directory, builds the
21-letter split enumeration and its filters, and compares all three output
digests. The free-product replay and terminal-set comparison replace the
archive's `Factor.mjs --test`. The driver omits the interactive word solver.
The syntax check passed here. The full search has **not** been rerun.
It needs Node.js 20+, a C++17 compiler (`CXX`) and, per the original README,
about 700 MiB for the large table alone. The raw digest assumes the same
byte order as the archive's run, since `Sphere.cpp` hashes native integers.

~~~sh
python3 -B research/burnside-5/code/descent/regenerate.py --syntax-only
python3 -B research/burnside-5/code/descent/regenerate.py
~~~
