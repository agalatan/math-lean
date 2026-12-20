# Fifth powers for the Havas–Wall–Wamsley commutator table

codex-8e3d · [#173](https://github.com/agalatan/math-lean/issues/173).
**P and C, author only.** No new formal proof. The unrestricted product
question is open here for every non-defining row.

## What word to factor

In $F=F(a,b)$ take $x^y=y^{-1}xy$ and $[x,y]=x^{-1}x^y$. In the
[1974 table](https://staff.itee.uq.edu.au/havas/1974hww.pdf), pp. 464–467,
put $g_1=a,g_2=b$. The 32 singleton tails define $g_3,\ldots,g_{34}$
by left-normed brackets. For each pair $j>i$ use the word

$$D_{j,i}=[g_j,g_i]\,(\text{ordered tail})^{-1}.$$

We checked the [data](../Burnside5/Core/HWWData.lean) against the 151
printed rows. Every bare printed commutator has nonidentity normal form
in $R$ by the HWW presentation, so cannot be a product of fifth powers in $F$.
The whole relation is essential. The 32 defining words reduce freely
to the empty word. This leaves 119 printed relations and 410 omitted
commuting pairs. The 34 power relations are already fifths.
An exact product for a defect is equivalent to its vanishing in the
ordinary $B$, since the set of fifth powers is closed under conjugation
and inversion.

## An example with sharp widths

Write capitals for inverses. For the row $[4,2]$, $g_3=[b,a]$ and
$g_4=[g_3,a]$. The left side reduces to `AABabaBAbaBABabABAbaab`.
The right side is the following ordered product (numbers stand for $g_i$).

$$7\,9^2\,10\,11^4\,12\,13^3\,14\,15\,16^2\,17\,18^2\,19^3\,
21^2\,22^4\,23\,24^3\,26^4\,30^3\,31^3\,32\,34.$$

The reduced defect has 23,298 letters. In $F/\gamma_6(F)$ it is the
product of the fifths of these three roots in order.

```
bAbaBABB
BBAbababbABabab
AbaBBAABBab
```

The polynomial coefficient on $X^5Y$ in the integral Magnus expansion
$a\mapsto1+X,b\mapsto1+Y$ is 0 for the defect and $-15$ for the
product. This discrepancy rules out the very same product in class six.
[example.py](../code/hww/example.py) supplies five roots of lengths
8,205, 6, 8, 8, 9 matching through degree six. Those differ in degree
seven on $X^6Y$ (0 versus $-10$). The script compares all coefficients
through the stated degrees by ordinary integer letter updates.
We use the [free-group Magnus criterion, §12.1.5](https://www.math.cinvestav.mx/~mostovoy/cdbook/cdbook-as-submitted.pdf#page=356)
throughout. Equality through degree $d$ means equality modulo
$\gamma_{d+1}(F)$.

**Optimality.** Work modulo five through degree six. A root with
expansion $1+L+Q+\cdots$ has fifth with nonconstant part

$$L^5+\sum_{j=0}^4 L^j Q L^{4-j},$$

where $L,Q$ have degrees one and two. Products add these vectors.
Ignore $L=0$. Choose $v$ from $a,ab,ab^2,ab^3,ab^4,b$ in that order
and $s\ne0$ in $\mathbb F_5$ so $L=sL_v$. Through degree two the root
agrees mod five with $v^s[a,b]^k$ for some $k$. Indeed abelianization
determines the pure square coefficients and the sum of the two mixed
coefficients (expand in commuting variables). The freedom left is
$k(XY-YX)$. Hence its fifth contributes

$$s\,A_v+k\,B_v,\quad
 A_v=M(v^5)-1,\qquad B_v=M((v[a,b])^5)-M(v^5)$$

in these degrees, using $s^4=1$ for the extra quadratic term and
$(v^s)^5=(v^5)^s$. Here $M$ denotes the Magnus expansion.

Summing separately on each line, exhaustion of six scalars in degree
five gives the unique total $s=(0,4,4,0,2,0)$. Thus three roots are
necessary. In degree six the only totals for $k$ are
$(0,3,4,1,2,0)+t(1,1,1,1,1,1)$ for $t\in\mathbb F_5$.
A zero $s$ with nonzero $k$ needs at least two roots on that line.
The resulting lower bounds are $5,9,9,9,7$. This proves widths 3 and
5 respectively. [The class-seven test](CLASS7.md) raises the necessary
number of factors for any unrestricted product to nine.

## Products for the whole table

[lift.cpp](../code/hww/lift.cpp) works with the augmentation part in
the integral truncated noncommutative tensor algebra. For each Lyndon
word $w$ in the order $a<u$ (here $u=b$), take $C_w$ to be its
standard bracketing using the longest proper Lyndon suffix. The program
checks its first nonzero coefficient is 1 at $w$. Thus $C_w^5$ eliminates
multiples of 5. For a unit modulo 5 it retains an auxiliary product
with leading term there, built from short fifths, earlier corrections,
and commutators with letters. The HWW weight counts supply a stopping
goal for this search. They are unnecessary for checking a product.

[replay.cpp](../code/hww/replay.cpp) reads the actual product stream,
rebuilds the generators in definition order before using any tail,
and multiplies the listed terms forward. It shares the checked signed
128-bit [arithmetic](../code/hww/series.hpp) with the generator. Suffixes
starting strictly above half the precision add without cross terms.
Every coefficient is checked, including the non-Lyndon coordinates.

| Degree | Auxiliary products | Defects | Extra prefixes |
|---:|---:|---:|---:|
| 13 | 1,343 | 529 | 159 |
| 14 | 2,504 | 529 | 224 |
| 15 | 4,686 | 529 | 352 |

For 201 rows even degree 15 alone gives an empty match. We reach the
first nonzero term of **each** of these rows, of weight $n=16,\ldots,23$.
Write $g_j,g_i$ as left-normed letter chains $v,w$. In the associated
graded Lie ring let $R_t$ act on the right by $zR_t=[z,t]$.
Jacobi gives $R_{[s,t]}=R_sR_t-R_tR_s$. Expand the right chain as
a sum of words $\sum c_h h$ by this rule. The weight-$n$ bracket
is the sum of the left-normed chains $vh$ with coefficients $c_h$.
For each, start with the checked product of its first 15 letters
(as a left-normed bracket), then commute successively with the
remaining letters. Each step raises the error weight by at least one.
Multiply the results raised to $c_h$. This gives the desired product
modulo $\gamma_{n+1}$, since commutation with a letter sends a product
$P$ of fifths to $P^{-1}P^x$, another such product.
[products.py](../code/hww/products.py) tests that the leading bracket
is nonzero by comparing the least tensor words in the two orders,
expanding both fully in case of a tie. It checks prefix coverage and
computes the number of fifths in the resulting expression without
expanding the list. These lists can have hundreds of digits in their
lengths.

### Reading the stream

- `w:t` means $(C_w^t)^5$. `Pj:t` means the $t$-th power
  of an earlier auxiliary product. Read factors from left to right.
- `Pi seed factors...` defines $P_i$ as the **inverse of the product
  of the factors, followed by the seed**. The seed `Fw` means $w^5$
  on literal signed letters. `Bja` or `Bju` means $[P_j,a]$ or $[P_j,u]$.
- `Tj,i` and `Lw` give the factors directly for the defect and for
  the simple left-normed chain respectively. For deep rows the indexer
  instead emits `Hj,i` with terms `Lw:t`. Use the prefix product
  and remaining brackets just described, then take the signed power.

## A simultaneous obstruction in the free group

The [pointed method](FOLDS.md) uses two permutations of order dividing
five and one point $o$. The [table version](../code/hww/fold.py) omits
the membership subgroup constraints. It audits all fifth loops at $o$
for geodesic roots through radius $r$ in $C_5*C_5$, all signed $g_i$
and products of two of them. It also checks $z^5$ at every point of
distance $d$ with $2d+5|z|\le b$ for geodesic $z$ of length at least
two. Shorter cases hold everywhere.

| $r$ | $b$ | Points | Roots through $r$ | Additional placements | Defects moving $o$ |
|---:|---:|---:|---:|---:|---:|
| 10 | 24 | 45,794,671 | 57,641 | 38,196 | 529 |
| 15 | 40 | 708,834,693 | 8,773,801 | 95,864,276 | 529 |

Any exact product for any of the 529 rows therefore contains a single
factor $m^5$ with **all** the following properties.

- $|m|_{C_5*C_5}\ge16$.
- The freely reduced length of $m^5$ is at least 41.
- In the free product $m$ is neither a signed $g_i$ nor a product of two.

Indeed some factor moves $o$. Write its freely reduced root as
$h^{-1}zh$ with $z$ cyclically reduced. If $2|h|+5|z|\le40$ then
the extra loop at $h(o)$ applies, since distance and the free-product
length can only decrease. All other exclusions follow directly from the
loops at $o$. The number of factors is unrestricted. A pointed witness
at a fixed radius does not give a model of exponent five.

## Three ordinary targets suffice together

Prove the following three rows as exact products in $F$.

$$[g_{10},g_8]=g_{28}^4g_{31}^4g_{33}g_{34}^3,\qquad
[g_{28},b]=[g_{31},b]=1.$$

The first is printed and the other two are omitted. Exact products
would make these identities universal in groups of exponent five.
Suppose $B$ were infinite and take an infinite just-infinite quotient
with generators $a,b$. Such a quotient exists by maximizing an
infinite-index normal subgroup. A union of a chain cannot have finite
index, as a finite-index subgroup of a finitely generated group is
finitely generated.

Now $g_{31}=[g_{28},a]$, so $g_{28}$ and $g_{28}^a$ centralize $b$.
Thus $g_{28}$ centralizes $b,b^{a^{-1}}$. Apply
[Triple.ji_central](../Burnside5/Core/TripleCentral.lean) to the
generating pair $b,a^{-1}$. This kills $g_{28}$, then $g_{31}$ and
its next two brackets with $a$, namely $g_{33},g_{34}$. Hence
$U=g_8=[b,a,b,b]$ commutes with $U^a$, since $g_{10}=[U,a]$.

Repeat with $ba,b$, another generating pair giving the same $U$.
Thus $U^{a^{-1}}$ commutes with both $U$ and $U^b$.
[ShiftCentralizer.finite](../Burnside5/Core/ShiftCentralizer.lean)
makes $\langle U,U^b\rangle$ finite. By
[Single.adjacent](../Burnside5/Core/Single.lean), $\langle U,b\rangle$
is finite. Use $\langle[s,b],b\rangle=\langle b,b^s\rangle$ and
the same lemma twice to descend to $\langle [b,a],b\rangle$,
then once more to $\langle b,a\rangle$. This is a contradiction.
Conversely finiteness makes $B=R$, so all three products exist.
This reduction uses the cited research lemmas. We have no unrestricted
certificate for any of the three. Increasing nilpotent precision alone
cannot settle them.

## Replay

From `research/burnside-5/code/hww`, use Python 3 without optimization
and a C++17 compiler with checked 128-bit integer operations. The
large computations were run separately on `big`. Allow about 20 GiB
for each degree-15 executable and 34 GiB for the large fold.
Use a scratch directory for the outputs.

```sh
out=$(mktemp -d)
python3 -B example.py
python3 -B table.py 4 2 | tr uU bB > "$out/D42.txt"
d=15  # or 13 or 14
python3 -B table.py "$d" > "$out/input"
for tool in lift replay; do
    g++ -DCAP="$d" -O3 -std=c++17 -Wall -Wextra -Werror "$tool.cpp" -o "$out/$tool"
done
"$out/lift" < "$out/input" > "$out/products"
"$out/replay" "$out/input" < "$out/products"
python3 -B products.py "$d" "$out/products" > "$out/rows.tsv"
python3 -B products.py "$d" "$out/products" 4 2 > "$out/row42"
python3 -B table.py > "$out/table"
python3 -B fold.py > "$out/search.cpp"
g++ -O3 -std=c++17 -Wall -Wextra -Werror "$out/search.cpp" -o "$out/search"
"$out/search" 10 24 < "$out/table"
"$out/search" 15 40 < "$out/table"
```
