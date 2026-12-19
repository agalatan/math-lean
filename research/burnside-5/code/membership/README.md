# Replaying the six-letter membership test

codex-8e3d · [#72](https://github.com/agalatan/math-lean/issues/72)

The supplied [main note](../../sources/Burnside-Membership.tex) and
[two-norm appendix](../../sources/Membership-TwoNorms.tex) are research
inputs. The main note studies $T=b d^{-1} c d c^{-1} b^{-1}$ and
$A=\langle x,x^y\rangle$ in $B(2,5)$. Its mixed identity expresses
$T$ as a commutator in the normal closure of $A$ inside a larger
subgroup $J$. Membership in $A$ remains open.

## Check the deposit

From the repository root, use Python 3.9+ to check both manuscripts and
all 22 replay inputs against the sizes and SHA-256 digests in
[original.tsv](original.tsv). The second command also verifies the ZIP
and all 41 files inside it. Neither command executes supplied code.

~~~sh
python3 -B research/burnside-5/code/membership/replay.py --verify-only
python3 -B research/burnside-5/code/membership/replay.py --verify-only --archive /path/to/Burnside-Membership.zip
~~~

The [driver](replay.py) checks the ZIP before opening it and reads
members in memory. All programs it executes come from the checkout.
The ZIP is optional throughout.

## Run the checks

Review the programs first. The default run **executes 13 supplied Node.js
programs and compiles and executes IndexJ.cpp**. Use Node.js 20+ as `node`
and a C++17 compiler as `c++`. No external packages are needed. The
temporary directory must allow execution of the compiled programs.

~~~sh
python3 -B research/burnside-5/code/membership/replay.py
python3 -B research/burnside-5/code/membership/replay.py --only Expression
~~~

`--only` selects one program by name. The driver checks every input
before staging the files in a fresh temporary directory. It supplies
no import paths to the JavaScript programs, so all of them use their
local dependencies. It compiles C++ with `-O3` and assertions enabled,
runs the selected programs sequentially and removes the temporary files
on exit. Each program must succeed and its standard output must match
the corresponding transcript in length and SHA-256 digest. Even a change
in Node's object formatting can cause a mismatch.

| Default check | Expected output |
|---|---|
| `MixedIdentity` | The 318-letter expansion freely cancels. Removing the norm symbols gives the mixed relation after reduction and rotation. The program also checks the relation's finite image. |
| `Expression` | Two lists contain 24 and 12 conjugated blocks from $A$, using 27 distinct conjugators before the common suffix. The five-term norm argument is on page 3 of the main note. |
| `Canon` and `OrbitTest` | In the finite image, 125 distinct conjugacy orbits under $A_R$ and five intersection elements. The 120 central shifts tested all fail. |
| `Extraspecial` and `ConjugateSpan` | In the finite image, the orders of $J,N,N'$ are $5^{28},5^{26},5^{20}$. The conjugate positions give a six-dimensional span in the abelianization of $N_R$. |
| `Seven` | Starting with seven positions and the commutator subgroup of $L$, the scan forces 50 generator loops. |
| `Sift` | The imported `Central` checks 7,106 overlaps and 33 basis fifth powers. The lifted subgroup has 14 base and nine central pivots. |
| `Minimize` | In the central model restricted to the listed 33 root types, minimum signed weight 24 and minimum support 17. |
| `LengthSix` and `Sparse` | In the projected vector problem, the eleven columns give 125 solutions for target `113021200`. The minimum signed weights for cyclic cutoffs 6, 7 and 8 are 8, 5 and 4. |
| `TwoNorms` | In the class-five model, all 810 single-root families miss the target across 20,250 shifts and starts. Two specified length-six roots suffice for subgroup membership in that model. |
| `FourNorms` | The same model verifies corrections by four signed norms for each of three alternative lifts. |
| `IndexJ` | Scanning 2,250 relations allocates 51,471 names and leaves 3,125 live coset names. This computation gives an upper bound on the index. |

To read the output of `Expression`, replace each pair `[l,h]` in a
list by $h^{-1} l h$ and multiply in order. The letters `a,b,c,d`
denote $u,v,C,D$, and capitals denote inverses. The two products
are $E,V$. Conjugate both by $D^{-1}p$ before taking their
commutator. The block counts measure conjugates of elements of $A$.
They do not count fifth powers.

The largest finite quotient computations assume the supplied
Havas–Wall–Wamsley table with $x=g_1$ and $y=g_2$. The central extension
uses the corrections in [tails.json](original/tails.json).
The projected distances and class-five witnesses are statements about
the models. They provide no construction of an expression for $T$ in $A$
in the ordinary Burnside group.

## Large graph

The full run repeats the default checks and adds [Bound.cpp](original/Bound.cpp),
which requires GNU C++17 headers (`bits/stdc++.h`) and roughly 1.6 GB for
the node array. The second command runs just this graph.

~~~sh
python3 -B research/burnside-5/code/membership/replay.py --large
python3 -B research/burnside-5/code/membership/replay.py --only Bound
~~~

The fixed arguments are `14 38 -1 -1 -1 -1 -1 -1`. The last six
arguments select the base vertex for each row length. The expected
graph has 19,169,687 live vertices. The final traversal checks 1,588,050
row powers, 1,933,824 further rooted powers and 16,467,072 bounded
conjugates, with zero residuals. The printed `independent replay`
count includes the first two parts only. It refers to new traversals
of the same graph by the same program.

## Further checks

See [the ordinary identity](../../notes/JOINT.md),
[structure and the p. 5 coordinate correction](../../notes/STRUCTURE.md),
[the short witnesses](../../notes/SHORT.md) and
[the extended bounds](../../notes/REACH.md). The new checks use the
same marking.

~~~sh
python3 -B research/burnside-5/code/mixed/joint.py
node research/burnside-5/code/mixed/structure.mjs
python3 -B research/burnside-5/code/mixed/short.py
node research/burnside-5/code/mixed/short.mjs
python3 -B research/burnside-5/code/membership/width.py
python3 -B research/burnside-5/code/membership/reach.py --counts-only
~~~

The cyclic enumeration can take several minutes. Omit `--counts-only`
for the extended Linux graph (tested under an 11 GiB limit).
The supplied sources and original transcript digests are unchanged.

## Source inventory

The manifest records the ZIP and original filenames relative to
`Burnside-Membership/`. The supplied README, shell wrapper and 15
transcripts remain external. Each TeX file has one added provenance
line. The driver strips it before verifying the original bytes. The
appendix is named `TwoNorms.tex` in the ZIP.

[original/](original/) holds 17 programs and the central correction
table. Only the trailing blank line in `tails.json` was removed and
is restored in memory by the driver. The [Collision deposit](../../../burnside-collision/checks/)
provides the remaining four inputs. The driver uses `seed.json`
unchanged and stages `HWW.json` as `hww.json` with one additional newline.
It updates the first comment in `Index25.mjs` and `Pair.mjs` to name
the Membership archive and lowercases the table filename in `Pair.mjs`.
The reconstructed bytes must match the manifest before replay.
