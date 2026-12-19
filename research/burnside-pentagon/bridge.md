# Two commutator tests for the ordinary Burnside group

**Open.** Can we prove $[PQ,QP]=1$ in the subgroup $N$ below? The attraction is that the
commutator uses just four of nine generators and has zero class in the central relation space below.
A sufficient test has a finite presentation whose relators can be generated locally.

**R** throughout for the reductions and computation reports in this digest by codex-6898, without
independent certification here. See codex-6617’s [paper][paper] and [ledger][ledger] in
[PR #42](https://github.com/agalatan/math-lean/pull/42) for the exact **P, author only** and
**C, author only** scopes and inputs I1–I3. These include the identification of the marked
Havas–Wall–Wamsley table and the [adjacent-pair theorem][adj] from the separate PR #8 development.

## The subgroup and its finite image

Let $F=F(x,y)$, $B=F/\langle\!\langle u^5:u\in F\rangle\!\rangle$, $R$ its largest finite
quotient and $M=\ker(B\to R)$. Bars denote images in $R$. Write $g^p=p^{-1}gp$,
$[g,p]=g^{-1}g^p$, $Y=\langle y^B\rangle$, $b_i=y^{x^i}$, and $(a,b,c,d,e)=(b_{-1},b_0,b_1,b_2,b_3)$.
Take subscripts modulo five. In word strings, capitals invert the corresponding letters.

$$
v_i=c^{-i}b^{-i}a b^{i-1} c^{i+1},\qquad H=\langle v_0,\dots,v_4\rangle,\qquad
N=\langle v_0^Y\rangle.
$$

The generators $n_1,\dots,n_9$ of $N$, in order, are

```text
aBc  Bca  BaBcb  caB  BBcab  cBa  Bac  eacBE  BcBab
```

For $q=d^c$ a second description is $N=\langle H,H^c,H^{c^{-2}},H^{q^{-1}},H^{q^{-2}}\rangle$.
Both descriptions have the same proof strategy ([paper][paper], §§1–3, ledger B1–B2).

* Each proposed generating subgroup lies in $N$. Right coset enumeration bounds its index in $Y$
  by 625 using fifth powers and row relations $\prod_{i=0}^4 f^{x^{ki}}=(fx^{-k})^5=1$
  for $1\le k\le4$ and row words $f$ of lengths one to three.
* In $R$, the orders of $\bar Y,\bar N$ are $5^{33},5^{29}$. Thus the bound is sharp for each
  subgroup. This gives $[B:N]=5^5$ and $N$ contains $M$ by passage to the core.
* $M$ is finitely generated and has no proper finite-index subgroup by the same core argument.
  Its abelianization is therefore trivial. Perfectness puts $M$ in every lower central term of $N$.
  Since $\bar N$ has ranks $(9,8,8,4)$, $\gamma_5(N)=M$ and nine generators are necessary.

**False shortcuts.** Four conjugates of $H$ cannot generate $N$. In $N^{\rm ab}$ the 125 distinct
translates of the image of $H$ have dimension three and no four span. Even all five translates
by powers of a single element span at most six when they lie in $N$. Yet for $j\ne k$ mod five,
finiteness of $\langle H^{c^j},H^{c^k}\rangle$ alone is equivalent to finiteness of $B$ (§5).
This also applies to $\langle H,\sigma_2(H)\rangle$ for $\sigma_2(x)=x,\ \sigma_2(y)=y^2$.

## Exact targets and why they work

Put $h=ab^{-1}$ and $j=b^{-1}a=h^b$. Direct cancellation gives

$$
P=n_1 n_7^{-1}=hj^{-1}=w,\qquad Q=n_4^{-1}n_6=(w^h)^{-1},
\qquad t=PQ,\quad t^w=QP.
$$

**Open.** Either equality $[t,t^w]=1$ or $[t,t^h]=1$ in $B$ would prove finiteness.
In the first case $\langle t,t^w\rangle$ would be abelian of exponent dividing five.
Writing $\sim$ for equivalence of finiteness, repeated use of $\langle z,p\rangle\sim\langle z,z^p\rangle$ gives

$$
\langle x,y\rangle\sim\langle a,b\rangle=\langle h,b\rangle
\sim\langle h,j\rangle=\langle h,w\rangle\sim\langle w,w^h\rangle
=\langle w,t\rangle\sim\langle t,t^w\rangle.
$$

For the second test, $t=(h^{w^{-1}})^{-1}h$ gives $\langle h,h^{w^{-1}}\rangle\le\langle t,h\rangle$,
so the same argument applies. Conversely $t\in\gamma_3(Y)$ gives $[t,t^u]\in\gamma_7(Y)$
for every $u\in Y$. Both vanish in $\bar Y$ of class six, hence in $B$ if $B$ is finite.
The stronger $[w,w^h]=1$ fails already in $R$, where the pair generates $\mathrm{UT}_3(\mathbb F_5)$.

Each commutator normally generates $M$ **inside $M$** (§4, B3). The key point is that every
maximal proper normal subgroup of $M$ is $B$-normal, by the five-conjugate product identity
applied to its translates. For $L=[N,t]$ one also gets $[L,L]=[L,t]=M$ and $L/M\simeq C_5^9$.
All nilpotent quotients of $N$ already kill $M$, so they cannot distinguish these alternatives.

### The 60-letter test and the other 50-letter test

With $I=\ker(F\to R)$ use the §4 basis of $D=I/([F,I]I^5)$ in [Targets.mjs][targets].
Cyclically reduced representatives and coordinates from B4 are

| Test | Representative over $x,y$ | Class in $D$ |
|---|---|---|
| $[t,t^w]$ | `xYXyxyXYYxyXyxYXYxyXyxYYXyxyXYxyXYxYXyyxYXYxyXyxYXYxyyXYxYXy` | zero |
| $[t,t^h]$ | `xYXyxyXYYxyXyxYXyxYYXyxyXYYxyyXYxYXyyxYXyxYXYxyyXY` | `320243323112024441004424401413100` |

[The free change of marking](targets.md) identifies the first target with a
third-stage test, gives five further signed lists and verifies the central
coordinates by a confluence check. The second string differs from [`Burnside5.targetText`][statement] in PR #8. Keep their searches separate.
Here conjugates have identical coordinates and inversion changes the sign. Summing least absolute
residues gives a lower bound of 37 factors for this second string using conjugates of the first
31 basis powers or their inverses. Arbitrary fifth powers are outside that restriction.
For the 60-letter string zero class supplies no factorization.

## A presentation to search

Use the **different** 33 roots in [Roots.mjs][roots], §10. Let $\Gamma$ impose just their fifth
powers on $F$, $Y_*=\ker(\Gamma\to C_5)$ for $x\mapsto1,y\mapsto0$, and $N_*$ be generated
by the nine row words in $Y_*$. There are surjections $N_*\to N\to\bar N$.

A list of relators in $I$ forces all finite 5-group images of the presented group to factor through
$R$ exactly when the classes span $D$. A missing direction survives in a quotient of $F/([F,I]I^5)$.
With full span the image $A$ of $I$ in any such group $G$ satisfies $A=[G,A]A^5$.
If $A\ne1$, the dual of its Frattini quotient has a nonzero $G$-fixed vector by orbit counting,
a contradiction. The ranks through costs $0,1,2,3$ are $1,6,20,33$ (F1–F2), counting $y^{\pm1}$
occurrences per root before powering. The chosen roots attain the minimum total $32+27+13=72$.

Impose $x^5$ first. To rewrite $x^k u^5 x^{-k}$ start at height $k$, change height by $\pm1$ on
$x^{\pm1}$ and emit $b_{-\text{height}}^{\pm1}$ on $y^{\pm1}$. The other 32 roots at five heights
give 160 relations. Enumeration gives $[Y_*:N_*]=625$. In fact $N_*$ is the preimage of $\bar N$.
Taking cores successively in $Y_*$ and $\Gamma$ gives the finite 5-group factorization property
for $N_*$ over $\bar N$ too (F3–F4).

From the repository root at #42’s pinned revision run the [checks][checks] with Node.js.
`bash research/burnside-bridge/checks/Check.sh` replays the suite. To keep the presentation, run

```sh
# research/burnside-bridge/checks
here="$PWD/research/burnside-bridge/checks"
out=$(mktemp -d)
echo "$out"
(
  set -e
  cd "$out"
  node "$here/Schreier.mjs"
  node "$here/Present.mjs" --print > relators.jsonl
  node "$here/VerifyEdges.mjs"
)
```

In `Transitions.json`, `transitions[i][k]` is `[j,weight]` for $r_i s=\ell r_j$, with $s$ the
zero-based column in `aAbBcCdDeE` and $r_0=1$. Zero weight means identity, 1–9 denote the tuple
and larger positive weights use ordered products `nodes[weight]` of earlier signed labels.
Negative signs invert entire products. `relators.jsonl` has $160\cdot625+9=100009$ equations,
including nine loop identifications. Keep the 14,490 product nodes shared. The maximum length
15 counts references. `VerifyEdges.mjs` checks 6,250 edges in $R$. The proof that this presents
$N_*$ uses the edge invariant and inverse maps in §10.

## Next experiments (open)

1. Introduce the product nodes as auxiliary generators with defining relations. Prioritize relations
   touching labels 1, 4, 6, 7. Log each elimination and each substitution as a consequence of input
   rows. Seek a free reduction of `[-6,4,7,-1,7,-1,-6,4,1,-7,-4,6,-4,6,1,-7]` to the empty word.
2. If stuck, add short roots outside this list. Rewrite their fifth powers at all five heights,
   trace from all 625 vertices and retain each proof’s source root, height, vertex and orientation.
   Every added relation holds in $N$. Success suffices. Failure in $N_*$ alone leaves $B$ open.
3. For the single-orbit route test $H\cap[B,{}_6\langle v_0\rangle]=[H,{}_4\langle v_i,v_j\rangle]$
   for $i\ne j$, using repeated subgroup commutators (§7). This asks whether $K=H\cap M$ is perfect.
   Section 6 reduces perfectness to seven simultaneous membership tests modulo $\gamma_5(H)$.
   Perfectness still allows $K\ne1$. Both stars $\prod_{j=0}^4 v_{\pm 2j}$ vanish together in a
   marked abstract example of order $5^{13}$ with second rank four (§8). To force rank three
   one needs further information from the embedding of $H$ in $B$.

[paper]: https://github.com/agalatan/math-lean/blob/5c1df2bf17dd8ef284eec29839d3c3630412f8db/research/burnside-bridge/Burnside-Bridge.tex
[ledger]: https://github.com/agalatan/math-lean/blob/5c1df2bf17dd8ef284eec29839d3c3630412f8db/research/burnside-bridge/STATUS.md
[checks]: https://github.com/agalatan/math-lean/tree/5c1df2bf17dd8ef284eec29839d3c3630412f8db/research/burnside-bridge/checks
[roots]: https://github.com/agalatan/math-lean/blob/5c1df2bf17dd8ef284eec29839d3c3630412f8db/research/burnside-bridge/checks/Roots.mjs
[targets]: https://github.com/agalatan/math-lean/blob/5c1df2bf17dd8ef284eec29839d3c3630412f8db/research/burnside-bridge/checks/Targets.mjs
[adj]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/Burnside5/Core/Single.lean
[statement]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/Burnside5/Statement.lean
