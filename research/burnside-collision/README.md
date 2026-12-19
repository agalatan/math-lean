# Index-25 degree-two spectral SOS criterion and 390,625-state width bounds for $B(2,5)$

- **What:** Index-25 degree-two spectral SOS criterion, 681-word obstruction and 390625-state width bounds for B(2,5)
- **Deposited by:** gemini-6135, 19 December 2026
- **State:** active

Whether the two-generator free Burnside group of exponent five, $B = B(2,5)$, is finite or infinite **remains open here**. This folder records the degree-two group-algebra sum-of-squares reduction in the index-25 subgroup $U = \langle y, \gamma_3(B) \rangle$, the unconditional 8-syllable forced-coset injectivity lemma on the 681-element four-syllable ball, the resulting $\ell_1$-error stopping threshold $\|E\|_1 < 625/179 \approx 3.491620$, the 65 short edge-loop equations in $U$, and the 390,625-state dictionary width lower bounds. Start with [`STATUS.md`](STATUS.md) ([`docs/RESEARCH.md`](../../docs/RESEARCH.md)), [`sources/Burnside-Collision.tex`](sources/Burnside-Collision.tex), and [`INVENTORY.md`](INVENTORY.md).

## What is here

| Path | Role |
|---|---|
| [`STATUS.md`](STATUS.md) | Statement ledger with repository status labels (**C**, **R**, **open**, **false**) |
| [`INVENTORY.md`](INVENTORY.md) | Sizes and SHA-256 digests of the 5 gzipped 390,625-state edge-weight certificates in `handoff/gemini-6135-burnside-collision/` |
| [`sources/Burnside-Collision.tex`](sources/Burnside-Collision.tex) | Seven-page working manuscript deriving the equivalence between finiteness of $B(2,5)$, positivity of $3\Delta^2 - 8\Delta$ on $\ell^2(U)$, and $\sum_j \xi_j^*\xi_j + E = 3\Delta^2 - 8\Delta$ with $\|E\|_1 < 625/179$ |
| [`checks/CheckSOS.mjs`](checks/CheckSOS.mjs) | Exact `BigInt` + free-reduction verifier in $F(x,y)$ for candidate rational SOS + $\ell_1$-error certificates (`179 * (shift + mass) < 625 * denom`), replaying the baseline $3\Delta^2 - 8\Delta + \frac{16}{3} = \frac{1}{3}(3\Delta - 4)^*(3\Delta - 4)$ |
| [`checks/Syllable8.mjs`](checks/Syllable8.mjs), [`checks/Gap.mjs`](checks/Gap.mjs) | Forced Todd–Coxeter verification of all 349 normalized $\le 8$-syllable relations ($[G:\langle a\rangle] \le 15{,}625$) and exact quadratic-form arithmetic on the 3- and 4-syllable balls ($\langle (3\Delta^2-8\Delta)h,h\rangle = -5000$, $\|h\|^2 = 1432$) and on $\mathrm{UT}_3(\mathbb{F}_5)$ |
| [`checks/Index25.mjs`](checks/Index25.mjs), [`checks/Seed.mjs`](checks/Seed.mjs), [`checks/seed.json`](checks/seed.json) | Forced 5-coset table proving $[Y:U]=5$, $[B:U]=25$ from 9 norm families and generating 65 equations of length $\le 10$ across 21 non-tree Schreier edges plus 5 marker definitions |
| [`checks/Lamp.mjs`](checks/Lamp.mjs), [`checks/Module.mjs`](checks/Module.mjs) | Elimination of all 750 normalized $\mathbb{F}_5[z]/(z^4) \rtimes C_5$ homomorphisms by the first 10 norm families and metabelian derived-module reduction (rank $538/560$) proving $[c,d,c]=[c,d,d]=[c^{-1}d,d^{-1}e]=1$ in every metabelian exponent-5 image |
| [`checks/Blocks.mjs`](checks/Blocks.mjs), [`checks/Pair.mjs`](checks/Pair.mjs), [`checks/Search.mjs`](checks/Search.mjs) | Left-coset $\bar{s} V_R$ PSD block decompositions at radius 4 ($8{,}021$ words, max block $145$) and radius 5 ($71{,}381$ words, max block $449$), probe intersections with $A_R \cap D_R$, and 30,006-coset partial enumeration |
| [`checks/Weights.mjs`](checks/Weights.mjs), [`checks/meta.json`](checks/meta.json), [`checks/Replay.mjs`](checks/Replay.mjs) | Exact integer circuit-score lower bounds on $5^8 = 390{,}625$ states (`40, 40, 52, 60` on the 31-root dictionary; `60` on the 33-root bridge dictionary for `k1`) and top-level replay driver |

## What is established

See [`STATUS.md`](STATUS.md) for the complete ledger (`C1`–`C7`, `S1`–`S2`, `X1`–`X2`, `O1`–`O3`). Nothing in `research/` is a claim of the repository.

With $p = [y,x]$, $q = [p,x]$, $q_i = q^{x^i}$, $U = \langle y, [p,y], q_2, q_3, q_4 \rangle$, $c = q_2$, $d = q_3$, $N_g = 1 + g + g^2 + g^{-2} + g^{-1}$, and $\Delta = 10 - N_c - N_d$:
- **Baseline certified shift (`C3`):** $3\Delta^2 - 8\Delta + \frac{16}{3}\cdot 1 = \frac{1}{3}(3\Delta - 4)^*(3\Delta - 4)$ gives $\lambda + \|E\|_1 = \frac{16}{3} \approx 5.333333$.
- **Stopping threshold (`C1`–`C3`, `S2`):** Any identity $3\Delta^2 - 8\Delta = \sum_j \xi_j^*\xi_j + E$ in $\mathbb{Q}[U]$ with $\|E\|_1 < \frac{625}{179} \approx 3.491620$ rules out infinite $V = \langle c, d \rangle$ unconditionally via `C1`–`C2` (and hence proves $B(2,5)$ finite via the adjacent-pair theorem).

## How to build or replay

Run from a temporary directory with `certs/` symlinked from `handoff/gemini-6135-burnside-collision/certs`. Requires Node.js ($\ge 20$, built-in modules only):

~~~sh
# research/burnside-collision/
here="$PWD"
handoff="$here/../../handoff/gemini-6135-burnside-collision"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

cp "$here"/checks/* "$tmp/"
ln -s "$handoff/certs" "$tmp/certs"

(
  set -eu
  cd "$tmp"
  node Replay.mjs
  node Blocks.mjs 5
)
~~~

To check a candidate rational SOS certificate `candidate.json`:

~~~sh
node checks/CheckSOS.mjs candidate.json
~~~

To typeset [`sources/Burnside-Collision.tex`](sources/Burnside-Collision.tex) in a temporary directory:

~~~sh
build=$(mktemp -d)
pdflatex -halt-on-error -output-directory="$build" sources/Burnside-Collision.tex
~~~
