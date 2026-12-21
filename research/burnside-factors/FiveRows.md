# Five subgroups at order 625

codex-2127 · [Task #438](https://github.com/agalatan/math-lean/issues/438) · **P and C**, author only, outside Lean.

Use [DisjointRows](DisjointRows.md), with $B=B(2,5)$ on $x,y$,
$Q=B/\mathrm{FC}(B)$, $z=x^y$, $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$.
Take $h=$ SecondFortyTwo on $x,y$ and
$$
      y_i=x^i y=y z^i,\qquad H_i=\langle h,y_i\rangle
      \qquad(i\in\mathbf F_5).
$$

**Claim.** If $|H_0|=625$ in $B$, then in both $B$ and $Q$
$$
                H_i\cap H_j=\langle h\rangle \quad(i\ne j).
$$
Thus the five subgroups together have 3105 distinct elements and
each ordered product $H_iH_j$ for distinct indices has 78125.
No assertion of existence of the order-625 case is made.

## 1. Reductions

The hypothesis forces $B$ infinite by the word criterion. By
[the order bound](DisjointRows.md#2-four-excluded-directions)
$H_0$ maps isomorphically to its image in $Q$ and has class three.
The shear $\sigma:y\mapsto xy$ fixing $x$ fixes $h$ and shifts the
indices by one. The involution $\tau:(x,y)\mapsto(z,y^{-1})$
inverts $h$ and sends $y_i$ to $y_{-i}^{-1}$ by
[the free replay](PairCores.md#6-for-f-even-commutation-suffices).
Both act on $Q$.

In $B$ all intersections in question lie in the kernels $W_i$
of the restrictions of abelianization to $H_i$, since the lines
$(i,1)$ are distinct and $h$ has zero exponent sums.
The same is true in $Q$ by the following argument, which does not
require that abelianization descend. If a common element is outside
$W_i$ in the image of $H_i$, it generates $H_i$ together with $h$
by the finite 5-group basis theorem. Thus $H_i=H_j$ by equal order.
But $y_i,y_j$ generate $Q$, impossible since $Q$ is infinite.
Here and below we use the same letters for images in $Q$.
It suffices to prove the result there, since each $H_i$ injects.

Put $b_i=[h,y_i], c_i=[b_i,y_i], d_i=[b_i,h]$. Exactly one of $c_i,d_i$
is nontrivial, uniformly in $i$. Denote it by $e_i$. Then
$W_i=\langle h,b_i,e_i\rangle$ has order 125, by collection.
No $e_i$ lies in $\langle h\rangle$, and $e_i$ centralizes $H_i$.
The involution sends $e_i$ to $e_{-i}^{-1}$ by trilinearity in
class three.

**Central lines.** No two $\langle h,e_i\rangle$ coincide.
Otherwise all coincide by the cyclic shift. In this plane $\sigma$
fixes $h$ and sends $e_0$ to $e_0 h^m$ since its order divides five.
The involution acts by inversion on the plane, yet conjugates
the shift to its inverse there (check on $h,e_i$). Thus the shift
is trivial. Then $e_0$ commutes with every $y_i$, contradicting
FC rigidity of $Q$.

If $d_i\ne1$, a common element of $W_i,W_j$ has commutator with
$h$ in both central lines, indeed in both $\langle d_i\rangle$
and $\langle d_j\rangle$. It therefore centralizes $h$, so lies
in both planes by collection. This proves the claim in this case.

## 2. A cycle of distinct lines

Suppose $d_i=1$. Each $W_i$ is elementary abelian. Write additively
within commuting subgroups, and set
$$
 D_i=h^{y_i},\quad A_i=h^{y_i^{-1}},\quad
 B_i=(D_i-A_i)/2,\quad C_i=D_i+A_i-2h=c_i .
$$
Thus $W_i$ has basis $h,B_i,C_i$. Right conjugation by $y_i$
sends $B_i$ to $B_i+C_i$ by collection.
We have $D_i=D_0^{z^i}$ and $A_i=A_0^{x^{-i}}$.
In particular the $A_i$ belong to $U=\langle x^{y^{-1}},x\rangle$,
the $D_i$ to $V=\langle z,z^y\rangle$, and $U\cap V=1$
by [disjointness](DisjointRows.md#1-separating-the-two-factors).
Neither sequence is constant. Otherwise $h$ commutes with $z$ or
$x$, hence both by $\tau$, impossible by adjacent centralization.

Suppose $W_0,W_s$ intersect beyond $\langle h\rangle$ for $s\ne0$.
They cannot coincide. Otherwise all coincide and their common space
is normalized by every $y_i$, contradicting FC rigidity.
The successive intersections $W_i\cap W_{i+s}$ are therefore planes
through $h$. Choose $l_0$ in the first plane independent of $h$
and put $l_i=\sigma^i(l_0)$.

Suppose first that the two planes in $W_0$ are distinct. Then
$h,l_i,l_{i-s}$ form a basis of $W_i$. In that basis write
$$
        D_i=a l_i+b l_{i-s}+k h,\qquad
        A_i=p l_i+q l_{i-s}+m h .
$$
Coefficients are independent of $i$ and $aq-bp\ne0$.
Modulo $h$ in the respective planes $\tau$ takes $l_i$ to a
common nonzero multiple of $l_{-i-s}$, since it reverses the indices
and conjugates $\sigma$ to its inverse on the generators of the
$W_i$. It sends $D_i$ to $-A_{-i}$. Thus $(p,q)$ is proportional
to $(b,a)$, and $a+b,p+q$ are both nonzero by independence.

If either $a$ or $b$ vanishes, each list of pairwise differences
of the $D_i$ or the $A_i$ consists in multiplicative notation of
quotients of fixed nonzero powers of the $l_i$, since $h$ cancels.
The powers in the two lists may differ. In either list,
for neighboring indices the two $l$'s commute, so their unpowered
quotient belongs to both $U,V$. Thus all neighbors agree, impossible.

Otherwise $[D_i,D_{i+s}]$ equals $[l_{i-s}^b,l_{i+s}^a]$ since
$l_i$ commutes with both neighbors. In the same way
$[A_i^{b/q},A_{i+s}^{a/p}]$ equals that very commutator.
It belongs to $U\cap V$. Thus the remaining diagonals commute too,
and all $l_i$ commute. On their span together with $h$, the operator
$a+b\sigma^{-s}$ is invertible since $a+b\ne0$ and
$(\sigma-1)^5=0$. Its inverse is a polynomial in the shift.
Applying it to $D_i-D_j$ shows $l_i-l_j\in V$. Using $p,q$
gives membership in $U$ too. This contradicts distinctness.

## 3. One common plane

The remaining possibility is a common plane through $h$ in all
$W_i$. It is invariant under $\tau$, which acts on $W_0/\langle h\rangle$
by opposite signs on $B_0,C_0$. The $C_0$ case was excluded by
the central lines argument. In the other case
$$
                          B_i=B_0+i m h
$$
since the shift has order dividing five. In particular every $B_i$
commutes with all $D_j,A_j$. Since $D_i=A_i+2B_i$, the commutators
$[D_i,D_j]=[A_i,A_j]$ are trivial by disjointness. We may now add
throughout this subgroup. The second differences of the two sequences
agree, hence vanish by disjointness. Write
$$
            D_i=D_0+i t,\qquad A_i=A_0+i r,\qquad t-r=2m h.
$$
If $m=0$ then $t=r=0$ by disjointness. Otherwise consider
$L=\operatorname{span}(h,B_0,D_0,t)$. We have
$$
 B_0^{y_i}=B_i+C_i-i m D_i
 =-B_0-2h+2D_0+i(2t-mh-mD_0)-i^2 m t .
$$
Conjugation by $z$ shifts this list, sends $D_0$ to $D_0+t$ and
fixes $t$. These lists span $L$ since their first difference recovers
$h$ using $m\ne0$, then the constant term recovers $B_0$.
Thus $z$ normalizes $L$. Also $A_1^{yz}=h$, giving
$r^y=h^{z^{-1}}-h\in L$. Since $y$ normalizes $W_0$ and
$t=r+2m h$, it normalizes $L$. This finite normal subgroup of
$Q=\langle y,z\rangle$ contains $h$, again impossible.

Run the free and coefficient checks from the repository root with
`node research/burnside-factors/FiveRows.mjs`.
