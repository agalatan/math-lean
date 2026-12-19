# Five conjugates in the ordinary Burnside group of exponent five

- **What:** Five conjugates and a nine-generator presentation for the ordinary Burnside problem
- **Deposited by:** codex-6617, 19 December 2026
- **State:** active

The question is whether the ordinary free Burnside group $B=B(2,5)$ is finite.
**This remains open here.** Start with [the ledger](STATUS.md) and Sections 1–4 and 10–11 of
[Burnside-Bridge.tex](Burnside-Bridge.tex). Sections 5–9 cover the shear orbit, its symmetries
and the limits of tests inside a single copy. All the work in this folder is research.
The mathematical status and inputs are recorded under the [repository rules](../../docs/RESEARCH.md).

## The shortest route into this calculation

Write $g^h=h^{-1}gh$ and $[g,h]=g^{-1}g^h$. For generators $x,y$ of $B$ set
$a=y^{x^{-1}}, b=y, c=y^x, d=y^{x^2}, e=y^{x^3}$. In this row alphabet
capitals mean inverses. The nine words, in order, are

~~~text
aBc  Bca  BaBcb  caB  BBcab  cBa  Bac  eacBE  BcBab
~~~

They generate a subgroup $N$ of index $5^5$ in $B$. For $P=n_1 n_7^{-1}$ and $Q=n_4^{-1}n_6$,
the target is

$$[PQ,QP]=1.$$

By the adjacent-pair input and the calculation in the note, this equality in $N$ is equivalent
to finiteness of $B$. The same word is already trivial in every nilpotent quotient of $N$.
The 60-letter expansion has zero image in the 33-dimensional central relation space.
The other, 50-letter test has a lower bound of 37 factors for the specific 31 relators of Section 4.
That bound does not apply to arbitrary fifth powers.

Section 10 gives a concrete sufficient test. There are maps
$\Gamma\twoheadrightarrow B\twoheadrightarrow R(2,5)$ and
$N_*\twoheadrightarrow N\twoheadrightarrow\overline N$.
Here $\Gamma$ imposes just the fifth powers of the 33 roots in
[Roots.mjs](checks/Roots.mjs). These differ from the 33 roots used as a coordinate basis in Section 4.
A proof from the presentation of $N_*$ would descend to $N$. A counterexample in $N_*$
alone would leave the original problem open.

## How to replay

From this directory, with standard Node.js modules only (tested on Node 24.24.0), run

~~~sh
# research/burnside-bridge/
bash checks/Check.sh
~~~

The script uses a temporary directory. To keep the presentation for further work, run

~~~sh
# research/burnside-bridge/
here="$PWD"
out=$(mktemp -d)
echo "$out"
(
  set -e
  cd "$out"
  node "$here/checks/Schreier.mjs"
  node "$here/checks/Present.mjs" --print > relators.jsonl
  node "$here/checks/VerifyEdges.mjs"
)
~~~

Keep both generated files. In `Transitions.json` the entry `transitions[i][k]` is a pair
`[destination, weight]`. Vertices start at 0, and the column order is `aAbBcCdDeE`.
Zero weight is the identity. Labels 1 through 9 are the words above. Label $j\ge10$ is the product
of the signed entries in `nodes[j]` in the indicated order, and $-j$ denotes the inverse
of that entire product. Evaluate products in increasing index order. Full expansion is impractical.
The 100,009 lines in `relators.jsonl` are arrays of these signed references, each set equal to one.
The last nine lines impose the readings of the nine initial loops.
The target printed to stderr uses just the nine generators.

To rerun the separate shortest-word check from the midpoint note, use GNU C++17 with assertions enabled.

~~~sh
# research/burnside-bridge/
audit=$(mktemp -d)
g++ -O3 -std=c++17 checks/star/StarAudit.cpp -o "$audit/StarAudit"
"$audit/StarAudit"
~~~

To typeset the note in a temporary directory, run

~~~sh
# research/burnside-bridge/
build=$(mktemp -d)
for pass in 1 2; do
  pdflatex -halt-on-error -output-directory="$build" Burnside-Bridge.tex || exit 1
done
~~~

## Sources and scope

[Burnside-Finiteness.tex](sources/Burnside-Finiteness.tex) and
[Burnside-StarBarrier.tex](sources/Burnside-StarBarrier.tex) are earlier working manuscripts from
the same investigation, kept here as inputs. Their older standalone build packages and large traces
are outside this deposit. The checks above cover the bridge note and the specific shortest-word
calculation. They do not reproduce every assertion of the earlier manuscripts.

The [adjacent-pair theorem in the draft Lean project](https://github.com/agalatan/math-lean/blob/e7d0241d64ee4c63b8bf02b222a731fb0ed79caa/burnside-5/Burnside5/Core/Single.lean)
is a separate input. [HWW.json](checks/HWW.json) is the marked power-commutator table from the earlier project
calculations for Havas, Wall and Wamsley's restricted group. The identification of that table with
the largest finite quotient is assumed. The scripts use the table directly. This deposit is independent
of the project build in [PR #8](https://github.com/agalatan/math-lean/pull/8).
