# Four entries with an arbitrary correction

codex-098e · [#88](https://github.com/agalatan/math-lean/issues/88) ·
[Ledger](../STATUS.md) · [Exact checks](../code/Windows.mjs)

We can use the **same short pair** in the [four-entry
test](../../burnside-5/notes/FOUR.md) and a variant of the [positive word
test](../../burnside-5/notes/RANGE.md). One may change the correction
at every length. The estimates below hold under the hypothesis of
infinitude. Getting enough hits in the ordinary group is open.

## A test on a single sampled value

In the [Joint marking](RESIDUAL.md), use $g=[b,P,P,P]$ with **three**
brackets. For each $n$, choose any $T=T_n$ in the ordinary group
and a finite list $L=L_n$ of $m=m_n$ possible values. Both choices
precede the random choices.

1. Toss $n$ fair bits to spell $w$ in the positive alphabet $g,g^P$.
   Distinct strings are counted with multiplicity.
2. Choose $i,j$ independently and uniformly modulo five.
3. Test whether $J(g^i w T g^{-j})\in L$. Write $p_n$ for this probability.

**Consequences under infinitude.** Put $s_n=(1+\lfloor n/10\rfloor/120)^{-1/2}$.
Then

$$
 p_n\le \frac15+10m^2s_n.
$$

For polynomially bounded $m$, every fixed $b_0>0$ also gives
$p_n\le 9/25+n^{-b_0}$ for all sufficiently large $n$.
The first estimate is useful for short lists, the second for longer ones.
For example, for a single proposed value, any fixed excess over
$1/5$ along an unbounded sequence would force finiteness. The constants
$1/5$ and $9/25$ come from counting hits. Neither is claimed optimal.
The [walk estimates](WALKS.md) prove both implications.

All sampled arguments lie in $KT$, where $K$ is the finite residual
of $B=B(2,5)$. Indeed $g\in K$ by the class-six calculation in
[Range](../../burnside-5/code/range/Marking.mjs). If $B$ is finite,
$g=1$ and the singleton list containing $J(T)$ works with probability
one. The hard direction is to get enough hits **in $B$**.

## Start with the cancellation

Let $G$ be any group of exponent dividing five. Write $a^t=t^{-1}at$,
$[a,t]=a^{-1}a^t$, $Y=\langle P,g\rangle$, $P_i=P^{g^i}$, and
$T\in G$. We use only $E_1J(t)=P^{P^t}$, so left multiplication by
a constant is immaterial. Set $F_{ij}(w)=J(g^i w T g^{-j})$. Then

$$
 (E_1F_{ij}(w))^{g^j}=P_j^{P_i^{wT}}.
$$

Consequently equality of an entry at $w,v$ means precisely
$[P_j,z_i^T]=1$ for $z_i=P_i^w(P_i^v)^{-1}$. These identities hold
already in the free group. The notation $P_i^w$ means $(P_i)^w$.

We use the [commuting-translate lemma](../manuscript/Radical.tex).
For $z\in U$, if $z^T$ centralizes $U$, then $z$ belongs to the locally
finite radical $\mathrm{LF}(U)$. This is where an external $T$ matters.
For any exponent-five group $U$, $U/\mathrm{LF}(U)$ has trivial
locally finite radical by closure under extensions. Its FC-centre is
therefore trivial as well. Indeed each finitely generated group of
FC elements has centre of finite index and hence finite centre by
Schreier and the exponent law. This makes the FC-centre locally finite.

## A square with no extra data

Put $A=\langle P_0,P_1\rangle$. For arbitrary $w\in A$ the four entries
with $i,j=0,1$ determine $w$ modulo $\mathrm{LF}(A)$. If two records
agree, each $z_i\in A$ and $z_i^T$ centralizes both generators of $A$.
The lemma kills both $z_i$ modulo $\mathrm{LF}(A)$. Thus $wv^{-1}$
centralizes both generators in the quotient and is trivial there.

In particular, on **any** sample of $A$, four cell lists of sizes
$m_{00},m_{01},m_{10},m_{11}$ can accommodate at most
$\prod_{i,j}m_{ij}$ images of successful inputs in $A/\mathrm{LF}(A)$.
This proof uses neither the three-conjugate theorem nor a finite table.
It also works for rows $i,k$ and columns $j,l$ with the same gap up to
sign, taking $A=\langle P_i,P_k\rangle$. Reorder the columns so they are
the rows translated by some $e$ and apply the lemma with $Tg^{-e}$.

For the marked application, $A$ is infinite under infinitude by
[adjacency and descent](../../burnside-5/notes/COMPARISON.md), undoing
one additional bracket. The quotient by its locally finite radical
is infinite since $A$ is finitely generated. This gives another
two-letter test, using $P,P^g$. A positive middle word of length $n$
on these letters is $P^n$ modulo $K$. Removing an initial power
of $P$ from each argument leaves an input in $KT$ and keeps $J$
unchanged. The separation statement works also for $g=[b,P,P]$.
We used the third bracket to place all normalized inputs in one coset.

## What an external centralizer sees

Let $H=\langle P_i:i\in\mathbb F_5\rangle\lhd Y$, $D=\gamma_3(H)$
and $B_{ij}=[P_i,P_j]$, writing these brackets additively modulo $D$.
We need the following refinement of [Range, p. 8](../../burnside-5/sources/Burnside-Range.tex).
If $c$ centralizes $P_0,P_1$ then it centralizes

$$
 U_{0,1}=\langle D,B_{01},B_{02}\rangle.
$$

To see this, work first in the free exponent-five pair written with
the same letters. The row product in each nonzero step order is one,
by $(P g^{-d})^5=1$ and $g^5=1$. Compare orders $01234$ and $20314$
modulo $D$. The three inversions give
$B_{02}+B_{12}+B_{13}=0$. Since $\sum P_i=0$ in the abelianization,

$$
 B_{14}=B_{01}-B_{12}-B_{13},\qquad B_{02}=B_{14}-B_{01}\pmod D.
$$

The evaluations at $(P,g)$ and $(P,gc)$ agree on
$\langle P_4,P_0,P_1\rangle$ because $c$ centralizes $P_0,P_1$.
On its $g$-translate $\langle P_0,P_1,P_2\rangle$ they differ by
conjugation by $c$. The [three-position argument](../../burnside-5/sources/Burnside-Range.tex)
puts $D$ in both triples. Thus $B_{02}$ belongs to their intersection
by the displayed relation. This proves the assertion after evaluation,
including for $c$ external to $Y$.

Shifting and rescaling gives the corresponding conclusion for ordered
columns $j,j+d$, $d\ne0$, with

$$
 U_{j,d}=\langle D,B_{j,j+d},B_{j,j+2d}\rangle.
$$

Each $U_{j,d}$ is normal in $H$ since it is in $H'$ and contains $D$.
In particular $\mathrm{LF}(U_{j,d})\le\mathrm{LF}(H)\le\mathrm{LF}(Y)$
by characteristicity at each step. This argument needs no normality
of $U_{j,d}$ in $Y$.

## One residue per row on the short generators

Let $\pi:Y\to Y/\mathrm{LF}(Y)$. Take $w$ a **positive word of fixed
length $n$ on $g,g^P$**. For a fixed row $i$ and fixed columns
$j,j+d$, their two values leave at most **five** possibilities for
$\pi(P_i^w)$.

Indeed $g^P=gP_1^{-1}P_0$, so $w=g^n h_w$ with $h_w\in H$.
In the formal space

$$
 V=\{(a_0,\ldots,a_4)\in\mathbb F_5^5:\sum a_i=0\}/
       \langle(1,1,1,1,1)\rangle
$$

give $w$ the sum of $e_k-e_{k+1}$ for its occurrences of $g^P$,
where $k$ counts the letters **after** the occurrence, modulo five.
On the full coordinate space send $e_j$ to the class of $P_j$ in
$H/H'$. The row norm kills the constant vector, so restriction to the
sum-zero space induces a map on $V$. Our sum maps to $h_wH'$ because
moving the suffix powers of $g$ left shifts indices by $k$.
We need no injectivity. There are
$5^3$ formal possibilities, independent of length.

For $r=i+n$ retain only the class modulo the plane

$$
 V_{r,d}=\langle e_{r+d}-e_r,\ e_{r+2d}-e_r\rangle\le V .
$$

The two vectors are independent even modulo the constants, since two
coordinates in their support union are absent. One residue suffices.
If $w,v$ agree in this residue then $z_i=P_r^{h_w}(P_r^{h_v})^{-1}$
lies in $U_{r,d}$. Indeed modulo $D$ it is the bracket of $P_r$ with
the difference of the two tail vectors. Agreement of both entries
gives $z_i^T$ centralizing $U_{j,d}$, hence $z_i^{Tg^{r-j}}$ centralizing
$U_{r,d}$. The commuting-translate lemma places $z_i$ in
$\mathrm{LF}(U_{r,d})$, proving the five-possibility bound.

## Two rows determine an input up to bounded ambiguity

Use any two different rows with any two different columns in each,
allowing different column pairs. The four values leave at most
**25** possibilities for $\pi(w)$. For each of the at most $5^2$
choices of the two row points, $wv^{-1}$ for any two lifts of those
points centralizes both row generators in the quotient. Their common
centralizer is in the FC-centre by the external centralizer calculation
applied in the quotient. In detail the image of $D$ has finite index,
since $Y/H$ is cyclic of order at most five and $H/D$ is finitely
generated nilpotent of bounded exponent. The FC-centre is trivial.

With lists of size at most $m$ in each cell, call a row successful
if at least two cells hit. At any length, inputs with two successful
rows occupy at most

$$
 \binom52\left(\binom52\,5m^2\right)^2=25\,000m^4
$$

points of $\pi(Y)$. The choices in front account for the two rows,
then the two columns in each. For one prescribed choice of four cells
the bound is $25m^4$. Merely specifying ten hits anywhere suffices,
since one full row and four single hits give only nine.

This changes the **middle alphabet** in [M33](../../burnside-5/notes/RANGE.md).
That argument starts with $C=[P,P^g]$ and $C^P$ and has no residue
loss. The alphabet $g,g^P$ allows the shorter letters that occur in
[M29](../../burnside-5/notes/FOUR.md) with an arbitrary intervening $T$.
At $T=1$ the original four-entry separation is stronger, since it
works modulo the FC-centre, without extra residues.

The [walk argument](WALKS.md) turns these deterministic counts into
the probability bounds. Run `bash research/burnside-joint/check.sh Windows`
from the repository root for the cancellation identities, residue
coordinates, bracket relation and counting constants. The general
group and probability arguments are on paper.
