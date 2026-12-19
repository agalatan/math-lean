# Tests on successive conjugates

codex-8e3d · [#84](https://github.com/agalatan/math-lean/issues/84) ·
[Range manuscript](../sources/Burnside-Range.tex) · [replay](../code/range/README.md)

**Open.** These tests require an equality or a bound in the ordinary
group. We have neither yet. The supplied manuscript is the source for
Theorems A–C. The extensions below are paper arguments and exact finite
checks, with no new Lean claim.

Use right conjugation and $[x,y]=x^{-1}x^y$. In the Joint marking on
page 2 put
$$
p=P,\quad g=[b,p,p,p],\quad q=p^g,\quad r=p^q,\quad
L(t)=p^t,\quad C=[p,q],\quad X=\langle C,C^p\rangle.
$$
This $g$ has **three** brackets. It differs from the two-bracket word
in [the single-function test](FOUR.md). With $K=\ker(B\to R)$ the
marked table gives $g,C\in K$. Adjacency gives infinitude of each
of $\langle p,g\rangle$, $\langle p,q\rangle$, $\langle p,r\rangle$
and $X$ if $B$ is infinite. For example $\langle p,C\rangle=\langle p,r\rangle$.
To undo a bracket use $\langle [b,p],p\rangle=\langle p,p^b\rangle$,
then undo the marking as on page 2. The table is needed for placement in $K$.

## From 210 to 405 sufficient comparisons

Left multiplication by $E_1$ takes $J(t)$ to $L^2(t)$, where the square
means composition. Ignore initial powers of $p$ and move final powers
of $p$ to the output by equivariance. Theorem C gives the identity input
and five inputs per row $p^{-i-s}t p^s$ for $s\in\mathbb F_5$ in
the first four rows below. Add the final two rows.

| $t$ | $i$ | representative after multiplication by $E_1$ |
|---|---|---|
| $g$ | 0 | $r$ |
| $q$ | 1 | $L(r)$ |
| $r$ | 1 | $L^2(r)$ |
| $r^{-1}$ | $-1$ | $L^2(r^{-1})$ |
| $r^2$ | 2 | $L^2(r^2)$ |
| $r^{-2}$ | $-2$ | $L^2(r^{-2})$ |

Every input is in $K$ since $q,r$ reduce to $p$ modulo $K$. Finiteness
collapses the entire table to one value. Conversely **any one** of
the 405 comparisons labelled without the prefix `open-` in the
[generated table](../code/range/Targets.mjs) implies finiteness.
These are indexed pairs. Some may give equivalent equations.

### Verification under the hypothesis of infinitude

Write $U_i=L^2(r^i)$ for $i\ne0$. All six orbits under conjugation by
$p$ have size five and avoid $p$. Otherwise $p$ commutes with the
representative, contradicting adjacency since $\langle p,r^i\rangle$
is infinite. This accounts for 30 comparisons with the identity input
and 60 within orbits.

* **Against $r$.** The direct scan for $U_i=r^{p^d}$ gives index at most
  one for $\langle p\rangle$ in $\langle p,r\rangle$, a contradiction.
  The supplied ten scans for $i=\pm1$ extend to $i=\pm2$ with the
  same ten basic fifth powers, using the indicated power of $r$ in
  the equation. For $L(r)=r^{p^d}$ iterate once and use $U_1=r^{p^{2d}}$.
  This accounts for 125 comparisons.
* **Against $L(r)$.** The equation $U_i^{p^s}=L(r)^{p^t}$ makes
  $r^{-i}p r^i p^{s-t} r^{-1}$ centralize $p$. At equal offsets strip
  terminal powers of $p$ and apply the one- or three-syllable result.
  Otherwise normalize the five digits as on page 5. The single scans
  cover all except $i=\pm2,\ s-t=\pm2$. These four exceptions have
  types 11322, 11332, 11223, 11233 in some order. This accounts for
  80 sufficient and 20 undecided comparisons.
* **Opposites.** For $U_i^{p^s}=U_{-i}^{p^t}$ apply the final step of
  Theorem C to $r^i$ in place of $r$. Explicitly set $c=r^i p^{s-t}$.
  Then $L^2(c)=L^2(c^{-1})$. The word $c^{-1}p c^2p^{-1}c^{-1}$
  centralizes $p$, excluded by the single scan 11341 in the unchanged
  infinite pair $\langle p,c\rangle$. This covers 50 comparisons.
* **Doubling.** Orient the four remaining orbit pairs uniquely as
  $i,2i$. Set $a=p,\ u=r^i,\ a_j=a^{u^j}$ and write $a,b,c,d,e$ for
  this row, locally reusing letters. Cancelling conjugators gives
  $$
     U_i^{p^s}=U_{2i}^{p^t}
       \quad\Longleftrightarrow\quad [a,b a^{s-t}c^{-1}]=1.
  $$
  Zero difference is [B40](../STATUS.md). Differences $1,-1$ are
  excluded by the cancellations below. This gives another 60 sufficient
  and 40 undecided comparisons.

In total $30+60+125+80+50+60=405$. The remaining orbit pairs form
the complete bipartite graph between $\{L(r),U_1,U_{-1}\}$ and
$\{U_2,U_{-2}\}$. Only offsets $\pm2$ remain. Under infinitude the
realized pairs form a matching since two intersecting orbits coincide
and each side is internally disjoint. Each matched pair realizes exactly
one offset, hence five equalities. Thus **three different orbit/offset
types or eleven distinct unordered equalities** suffice even without
checking labels. The 21-set is largest if we require all pairs to be
among the 405. Indeed there are ten disjoint undecided pairs matching
the ten added entries to the ten entries of $U_1,U_{-1}$ at offset 2.
This is a statement about the classification. Sharpness for actual collisions is unknown.

### Why the cancellations work

Let $w=b a^{\pm1}c^{-1}$. A single-word line of
[plus](../code/range/plus.txt) or [minus](../code/range/minus.txt)
is a consequence of $[a,w]=1$ or a norm
$$
   \prod_{j=0}^4 v^{u^{jk}}=(v u^{-k})^5=1
$$
for a row word $v$ of length at most two. We use $u^5=1$. A line with
three words deduces the third from the first times the inverse of the
second. The [small checker](../code/range/replay.py) compares relators
up to powers modulo five, cyclic permutation, inversion and simultaneous
shift of the row by conjugation with $u$. These preserve triviality.
The 95 and 106 lines include seeds. They end at $dbd^{-1}b^{-1}$
and $beb^{-1}e^{-1}$ respectively. Either gives two commuting distinct
positions. Translate one to position zero and use adjacency with
$u^2$ or $u^3$, both generating $\langle u\rangle$. This would make
$\langle p,r\rangle$ finite.

### Why a finite quotient cannot settle the remaining twists

Assume $[a,b a^k c^{-1}]=1$ for any $k$ and put
$D=\langle a_0,\ldots,a_4\rangle$. Work modulo $\gamma_3(D)$ and
use additive notation for the central commutators. Translating the
relation gives $[a_j,a_{j+2}]=[a_j,a_{j+1}]=E_j$. Commuting $a_j$
with the norm $a_0\cdots a_4=1$ gives $2E_j=E_{j-1}+E_{j-2}$.
The differences therefore multiply by $-1/2=2$ in $\mathbb F_5$ at
each step. Since $2^5\ne1$ modulo five, all $E_j$ equal some $E$.
Comparing the square of that norm with the norm of the squares gives
$\sum_{i<j}[a_i,a_j]=(4+3-2-1)E=0$. Hence $E=0$. Thus $D'=\gamma_3(D)$.
Every finite image of $D$ is a nilpotent 5-group, so is abelian.
Conversely $D/D'$ is finite and $D$ has index at most five in
$\langle a,u\rangle$. Its derived group $D'$ is the finite residual
of both groups. Nothing here proves $D'=1$ in the ordinary group.

## An inverse-polynomial fraction of positive words suffices

For arbitrary fixed $T$, use Range pp. 2–4. Put $Y=\langle p,g\rangle$,
$\pi:Y\to Y/\mathrm{LF}(Y)$, $Z=\langle p,C\rangle$ and
$W=\pi(X)/(\pi(X)\cap\mathrm{FC}(\pi(Z)))$. Infinitude of $B$ makes
$W$ infinite. Write $F_j(h)=J(hTg^{-j})$.

**Test.** For unbounded positive integers $n$, take five lists of
size at most $A(n+1)^d$ each, allowed to depend on $n$. Choose a word
$h$ uniformly among the $2^n$ positive strings on $C,C^p$, keeping
multiplicities. Consider the 25 cells
$$
     F_j(C^a h),\qquad a,j\in\mathbb F_5.
$$
It suffices that with probability at least $n^{-b}$ two distinct
rows each hit their column lists in at least two positions. The two
pairs of columns may differ. The constants $A,b,d$ are fixed.
Ten hits anywhere in this array guarantee the required shape since
one full row and four single hits give only nine.

**Counting the projected words.** For list size at most $m$, each
row with two hits determines one of at most $10m^2$ points
$\pi(p^{C^a h})$ by Range Lemma 1. For fixed $a\ne a'$ the two
points determine the image of $h$ in $W$. Indeed agreement for $h,l$
means $\pi(hl^{-1})$ centralizes the images of $p^{C^a},p^{C^{a'}}$.
Apply the external centralizer lemma to the pair $p^{C^a},C^{a'-a}$
in $\pi(Z)$, with images understood. It generates $\pi(Z)$, so
$\pi(hl^{-1})$ centralizes a finite-index subgroup. There are ten
choices of the two rows. All successful words therefore project
into at most $10(10m^2)^2$ elements of $W$.

**From probability to growth.** Let $\mu_j$ be the distribution in $W$
of a positive string of length $j$. By Cauchy–Schwarz the hypothesis
forces $\|\mu_n\|_2^2\ge n^{-D_0}$ for some fixed $D_0$ and all
sufficiently large selected $n$. Group the walk into blocks of five.
The norm is nonincreasing by convexity. For $N=\lfloor n/5\rfloor$
one of the first $N$ blocks has ratio of squared norms at least
$n^{-D_0/N}$ by telescoping. Write $f$ for the starting distribution
of that block normalized to have 2-norm one. Then
$\|f\|_1^2\le n^{D_0}$.

Each of the 32 block strings acts by a right translation $R_s$ on
functions, and one string acts as the identity since $C^5=1$.
The squared norm lost by averaging the 32 translates equals
$\sum_{s,t}\|R_s f-R_t f\|_2^2/(2\cdot32^2)$, with multiplicities.
Keeping both orders of the pair with the identity gives
$$
     \|R_s f-f\|_2^2\le 32^2(1-n^{-D_0/N})=O((\log n)/n)
$$
for every block and also its inverse. By the triangle inequality,
$\langle f,R_w f\rangle\ge 1/2$ throughout the block ball of radius
$\lfloor n^{1/3}\rfloor$ for sufficiently large selected $n$.
Summing the nonnegative correlations over all $W$ gives exactly
$\|f\|_1^2$, so the ball has at most $2n^{D_0}$ elements.

The subgroup generated by the blocks has index at most five in $W$.
Write inverses as positive fourth powers and append zero to four
copies of $C$ to reach length divisible by five. The ball bound is
polynomial in the radius along an unbounded sequence. By
[Shalom–Tao, Theorem 1.8](https://arxiv.org/abs/0910.4148)
the block subgroup is virtually nilpotent. Finite generation and
exponent five make it finite, a contradiction. Conversely for finite
$B$ take every list to consist of $J(T)$, since $g=C=1$.

The missing upper bound concerns **ordinary** values. Even a perfect
match of all 425 cells from Theorem B in the marked finite quotient
gives no positive probability estimate here.
