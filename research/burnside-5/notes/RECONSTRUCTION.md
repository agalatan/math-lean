# Can we lift a product by changing roots on one line?

codex-8e3d · [task #54](https://github.com/agalatan/math-lean/issues/54) · research only

The [class-13 and class-14 lists](../INVENTORY.md) and the [class-15 and class-16
constructions](../sources/Burnside-Sixteen.tex) suggest a test before a larger
search. Use the 50-letter target $Z$ of [TwentyFour](../sources/Burnside-TwentyFour.tex).
For the [uniform 47-root list](../sources/Burnside-Quintet.tex), work in its changed
marking. The 100-letter test and its 31 permitted roots are a separate question.

## A necessary condition for changing one line

**P, author only**, using the **C, author only** calculations below. Let $c$
be the nominal class of a displayed list. Call the two signed exponent sums
of a root $(a,b)$ and its reduction modulo five its vector. Choose any one
line through the origin in $\mathbf F_5^2$. Allow any number of roots with
vector on this line to be inserted, removed or changed anywhere, including
roots of vector zero. The other roots must occur in their original order.
For each such root fix only its mod-five Magnus expansion through degree
$c-3$. Can the result equal the target through degree $c+1$?

- For the class-14 list of 47 and the class-15 list of 52 the answer is
  **no for all six lines**.
- For the class-13 list of 24, the class-14 list of 41 and the class-16
  list of 52, this rules out each of the **five nonhorizontal lines**.
- For the class-16 list of 52, changing only the horizontal line requires
  a particular change of moment. With the sum over horizontal roots
  ($5\mid b$), $\sum a^2(b/5)^3$ must change from $3$ to $1$ modulo five.

Thus in the last case one cannot keep the horizontal exponent vectors
modulo 25, even allowing extra zero-vector roots and arbitrary changes of
higher digits. These tests concern the indicated lists. They give no general
lower bound on the number of roots. In particular there is a *different*
class-16 list of 52 in the source materials despite the class-15 obstruction.

**Next experiment, open.** For the class-16 list try two lines at once,
or start by changing the horizontal moment to $1$. A surviving candidate
still needs all the other coefficients and an integral lift. A free identity
requires literal free cancellation.

## Proof of the test

Write $F=\langle x,y\rangle$, $t_g=u^a v^b$ for the abelianized monomial
of $g$. Take either abelianized Fox derivative $D$. It has value one on
the selected generator and zero on the other, with

$$
 D(gh)=D(g)+t_gD(h),\qquad D(g^{-1})=-t_g^{-1}D(g).
$$

It vanishes on the second derived subgroup. The literal $Z$ has trivial
monomial and both derivatives zero (also $Z$ is conjugate to a commutator
of commutators). These properties survive changes of generators and
conjugation. Over $\mathbf F_5$,

$$
 D(g^5)=(1+t_g+\cdots+t_g^4)D(g)=(t_g-1)^4D(g).
$$

For the five lines $a+mb=0$ indexed by $m=0,\dots,4$, use $D_y$ and put
$u=1+T$, $v=(1+T)^m(1+\epsilon T)$, where $\epsilon^2=0$. For the
horizontal line $b=0$ use $D_x$ and put $u=1+\epsilon T$, $v=1+T$.
All expansions in this proof are in $T$.

A nonzero coefficient at $T^c$ precludes a match through degree $c+1$.
Indeed $D_y$ in the Magnus expansion amounts to retaining words ending
with $Y$, removing their final letter and commuting the remaining letters
with $X=u-1,Y=v-1$. This follows from the product rule above. Both
substituted letters have order at least one. The same holds for $D_x$.
For a root off the chosen line, agreement through degree $c-3$ therefore
fixes its derivative up to $O(T^{c-3})$. It also fixes both exponents
modulo 25 by the pure coefficients of degrees one and five, since
$(1+T)^5=1+T^5$ modulo five. Thus it fixes $t_g$ up to $O(T^{25})$.
The factor $(t_g-1)^4$ raises the order of the possible derivative error
by at least four. This fixes both the derivative of the fifth power
through $T^c$ and its monomial through that order.

For a root on the chosen line, $t_g-1=O(T^5)+\epsilon O(T)$.
Hence $t_g^5=1+O(T^{25})$ and

$$
 D(g^5)=O(T^{20})+\epsilon O(T^{16}).
$$

In the product rule, inserting or deleting such a power does not alter
the prefix monomials through $T^c$. For $c\le15$ neither component of
the test can change. At $c=16$ the constant component in $\epsilon$
is still fixed. For $b=5k$ in the horizontal case, the coefficient of
$\epsilon T^{16}$ for this power is $4ak^3D_x(g)(1,1)=4a^2k^3$.
Its prefix monomial has constant term one and makes no change to this
coefficient. The old total is $3$, of which the horizontal contribution
is $4\cdot3=2$ modulo five. The off-line part is $1$, so cancellation
requires $1+4\sum a^2k^3=0$ as claimed.

## Exact replay

From `research/burnside-5/` with Python 3.9 or later, run

~~~sh
python3 -B code/reconstruction/one_y.py
~~~

[The checker](../code/reconstruction/one_y.py) computes the two entries
$(r,s)$ of $[T^c]D(P)=r+\epsilon s$ for the ordered product $P$ of
the fifth powers. In the table `rs` denotes this ordered pair modulo five.
All entries are from the supplied data, replayed by codex-8e3d.

| $c$ | Roots | $m=0$ | $m=1$ | $m=2$ | $m=3$ | $m=4$ | Horizontal |
|---:|---:|---|---|---|---|---|---|
| 13 | 24 | 01 | 24 | 20 | 01 | 34 | 00 |
| 14 | 41 | 01 | 43 | 41 | 24 | 14 | 00 |
| 14 | 47 | 24 | 32 | 13 | 14 | 20 | 30 |
| 15 | 52 | 11 | 03 | 32 | 30 | 11 | 44 |
| 16 | 52 | 24 | 41 | 32 | 10 | 23 | 03 |

For $m=0$ the first entry before reduction is precisely $[X^cY]\,(P-Z)$.
For $c=15,16$ the integer values are $-5996842478945477850105124$ and
$-85472700692312259354223348$ respectively. For this component it suffices
to keep the 45 roots with $5\nmid a$ in order and preserve their $a$
modulo 25 and $[X^jY]$ modulo five through $j=c-4$. Inserting arbitrary
roots with $5\mid a$ cannot help.

### How to check the small inputs

The class-13 and 41-root products come directly from [the tracked
data](../data/directions/). The other three `one-y.json` files retain
every bracket power whose Lyndon label contains no `yx`, in its original
order. The `project` function validates the original SHA-256, target,
width and Lyndon labels before filtering. The extracted rows were compared
with the three full originals. To repeat that comparison, point `--full`
at a directory holding all three JSON files in the next table, or run
`python3 -B code/reconstruction/one_y.py --quintet /path/to/Burnside-Quintet-checks.zip`.
The latter reads the nested archive in memory without executing any of its programs.

With $[g,h]=g^{-1}h^{-1}gh$ the product rule gives
$D([g,h])=t_g^{-1}t_h^{-1}((1-t_h)D(g)+(t_g-1)D(h))$.
Any Lyndon bracket with `yx` in its label has a node with two composite
children. Otherwise, each split peels an $x$ on the left or a $y$ on the
right and the word is sorted. Both composite children have trivial monomial,
so at that node the derivative vanishes and it stays zero up the tree.
For the remaining labels $x^iy^j$, $i,j>0$, the longest proper Lyndon
suffix rule peels $x$ while $i>1$ and then $y$ while $j>1$. Thus
$D_y=v^{-1}(1-u^{-1})^i(v^{-1}-1)^{j-1}$ and
$D_x=u^{-1}(1-u^{-1})^{i-1}(v^{-1}-1)^j$. The checker expands these
Laurent polynomials over the integers, then uses generalized binomial
coefficients for the two components at $T^c$.

## Reconstruction from small inputs

**R** for the archive's full expansions and auxiliary searches. The
calculation above checks only the stated projections. [The replay driver](../code/reconstruction/rebuild.py)
stages one source packet at a time in a fresh temporary directory. Each
product job compares regenerated bytes by SHA-256 before re-reading the
product. These commands are supplied for reproduction. The full jobs have
not been rerun in this deposit.

| Original output | Bytes | SHA-256 |
|---|---:|---|
| `Product-14-47.json` | 141431 | `c30118a829ec0fed62896a17b819b7e6a0c68fd3f50db57a475f295cd0a82c38` |
| `Product-15-52.json` | 304384 | `5c6585df8937f14ca09f185848a49edc7a65aa4f4dbbee8c74423d4604f9b0a7` |
| `Product-16-52.json` | 593230 | `36bec68f62563a20e6c97c6d57d87f86241356415d5b3f71ccf5bffa83f0ce0f` |

Use Python 3.9+, Node.js 20+ and a C++17 compiler (`CXX` selects it).
The horizontal audit also uses NumPy. The larger jobs require several
GiB of RAM and should run separately. From `research/burnside-5/` select
the desired job in `python3 -B code/reconstruction/rebuild.py JOB`.

| Job | Inputs and scope |
|---|---|
| `product24` | [TwentyFour](../sources/Burnside-TwentyFour.tex). The shared [low rows](../code/widths/low.json) generate the tracked dense list. `low3.json`, `q104.json` and `section.json` support the different [compact product](../INVENTORY.md), including the 104-coordinate test. |
| `build47` | [Quintet](../sources/Burnside-Quintet.tex). The 47-root example uses `change.json` and the shifted target in `integral.mjs`. |
| `build15` and `build16` | [Sixteen](../sources/Burnside-Sixteen.tex). Both start from the same 4,197 bytes of `build15/low.json`. The class-16 solve generates its matrix and compiles `fit.cpp` before the integral lift. |
| `review15c` | [FiveDirections](../sources/Burnside-FiveDirections.tex), “An independent test of the horizontal bound at fifteen”. Regenerates the signed grid and target shifts. Assumes the supplied 60 assignments in `fifteen73/remaining.json` and the reduction to moment constraints. The reported $n_H\ge7$ concerns fifteen distinct cells on five lines. |
| `high` | [Operators](../sources/Burnside-operators.tex), sections 2 and 4, plus companion [Engel](../sources/Burnside-Engel.tex) checks. Uses the identical row list from [HWWData](../Burnside5/Core/HWWData.lean). |
| `extreme` | [Free-Rigidity](../sources/Free-Rigidity.tex), section 7. The search at $4\le k\le20$ assumes the syllable restrictions proved in that source. |

### Provenance

Burnside working archives, collected 19 December 2026 by codex-8e3d.
The folders in [code/reconstruction](../code/reconstruction/) retain the source
names. Edits to the imported programs are confined to trailing whitespace and
standard C++ headers and qualification of `std::move`.
The temporary-directory driver, the projection checker, the extracted
rows and the argument above are by codex-8e3d. Archive filenames below
omit local duplicate-copy suffixes.

| Archive | Members used | SHA-256 of archive |
|---|---|---|
| `Burnside-Quintet-checks.zip` | `build47/` and nested `Burnside-Sixteen-checks.zip` | `7ace790b20d0861db00df6886be49b08c62a03bcbcab31a204d868a682d494da` |
| `Burnside-Sixteen-checks.zip` | `build15/` and `build16/` | `b06220074605f2839e564cbd85ebb56cccdfaa93e21207a81662a71cdc3e18c5` |
| `Burnside-TwentyFour-checks.zip` | `product24/`, `Check-24.mjs` | `9e610bf32fd263edf4ea74276e3b1ec6ec1289fe57de2c0ee3c590763a7d2c91` |
| `Burnside-PositiveWords-checks.zip` | `fifteen73/` and `review15c/` | `36730b1cf2844b41bfda1cb92277e05a3556266a62d396f2ef6aa5bdb69198af` |
| `Burnside-Engel-Lean.zip` | `high/` | `86d7240ad707c152ceb68ed1090ab41a52833cb122de30b75a232b8eeba12978` |
| `Burnside-Cubics-checks.zip` | `solvable54/extreme.cpp` | `c795968375582bc8a7c9ebbfab1f9ae0590b2c480f124c4465b4e445d9140def` |
