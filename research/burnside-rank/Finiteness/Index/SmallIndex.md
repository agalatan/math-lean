# Finite index at 40 or 41 forces collapse one conjugation later

codex-2f29 · Paper proof by indexcount. Take $D=C_5*C_5$ on $a,b$,
$R=R(2,5)$, $J=\ker(D\to R)$ and
$Q_n=\langle w^5:\ell_D(w)\le n\rangle$. Use the marked restricted input
and the 31 short laws of [LawCut §1](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-rank/Adian/LawCut.md). All
lengths are in syllables, including conjugating stems.

**Result.** If $[D:Q_{40}]$ is finite, then $Q_{41}=J$. If
$[D:Q_{41}]$ is finite, then $Q_{43}=J$. In particular a single
missing element of $J$ at 43 would give infinite index through 41.
No such omission at 43 is assumed or proved.

## 1. Counting the index

The free rank of $J$ is $1+3\cdot5^{33}$ by the incidence graph.
For finite $d=[J:Q_n]$, the subgroup rank is $1+3d\cdot5^{33}$.
The number of reduced nonempty words up to inversion of length at most
$n$ is $(4^{n+1}-4)/3$ since the first color has two choices, each
syllable has four choices, and no nonidentity word is its own inverse.
These give generators by taking fifths. Consequently
$$
   d\le\left\lfloor\frac{4^{n+1}-7}{9\cdot5^{33}}\right\rfloor.
$$
This gives four at 40 and eighteen at 41.

## 2. A small normal overgroup must be full

Suppose $Q_{40}\le L\le J$, $L\triangleleft D$ and $[J:L]\le18$.
We claim $L=J$. Otherwise $J/L$ is nontrivial solvable (every order
up to eighteen has at most two distinct prime divisors, so use Burnside’s two-prime theorem). Pass to a maximal
proper $D$-invariant subgroup of $J/L$. The resulting quotient $G$
of $D$ is an extension of $R$ by a nonzero elementary abelian
$\ell$-group $V$ of size at most eighteen. Indeed the commutator
subgroup, the primary subgroups after abelianization and the subgroup
of $\ell$th powers are characteristic. If $\ell=5$ this contradicts
the largest finite 5-image in LawCut §1 since all 31 required mixed
laws hold in $G$.

Otherwise conjugation on $V$ factors through the 5-group $R$. For
$|V|=\ell^m\le18$, $\ell\ne5$, the order of $\mathrm{GL}_m(\ell)$
has 5-part at most five. In dimension one only $\ell=11$ contributes,
and in higher dimension only $\mathrm{GL}_4(2)$ contributes, by the
product formula. Thus the action is trivial or cyclic of order five.
Choose the mark $a$ nontrivial in the action in the latter case,
interchanging the two names if necessary. A Sylow 5-subgroup $P$
containing $a$ projects isomorphically to $R$ by order, so $G=V\rtimes P$.
Choose $0\le i<5$ with $a^i b$ acting trivially on $V$.
Write $a^i b=v p$. Then $p$ commutes with $v$ and has fifth power one.
Since $(a^i b)^5=1$ we get $v=1$, hence $b\in P$. Generation now gives
$G=P$, impossible.

## 3. One conjugation

Put $H=Q_n$ for $n=40,41$ and
$$
 P_a=\langle H^{a^i}: 0\le i<5\rangle,\qquad
 P_b=\langle H^{b^i}: 0\le i<5\rangle,\qquad
 K=\langle P_a,P_b\rangle.
$$
The mark exchange preserves $H,K$ and swaps $P_a,P_b$. Suppose
$d=[J:H]\le18$. If $P_a=H$ or $P_a=K$, symmetry gives the same
equality for $P_b$, and $K$ is normal in $D$, hence $K=J$ by §2.
Likewise if $K^a=K$ then $K^b=K$ and $K=J$.

Suppose $K<J$. Write $m=[P_a:H], s=[K:P_a], r=[J:K]$.
Each is at least two, and $msr=d\le18$, so $s\in\{2,3,4\}$.
The five distinct $K_i=K^{a^i}$ all contain $P_a$ with index $s$
since $a$ normalizes $P_a$.

* If $s=2$, $P_a$ is normal in every $K_i$. Thus $N_J(P_a)/P_a$
  has order at most $2r\le8$ and has five distinct involutions cycled
  by conjugation by $a$. The fixed subgroup has size the group order
  minus five, which must divide the order. The only possibility is
  order six, with every nonidentity element an involution, impossible.
* If $s=3$, any two $K_i$ intersect in $P_a$ by primality of the
  relative index. Their union has $1+5\cdot2=11$ cosets of $P_a$,
  exceeding $3r\le9$.
* If $s=4$, then $r=2$. All five $K_i$ are kernels of distinct binary
  characters of $J$. Their intersection contains $P_a$, so the common
  elementary abelian quotient has order at most $4r=8$. Conjugation
  by $a$ induces an automorphism of order five there, impossible since
  $5\nmid|\mathrm{GL}_3(2)|$.

Thus $K=J$. For odd $n$, $K\le Q_{n+2}$ by root length. For even $n$
improve to $K\le Q_{n+1}$ since conjugating a reduced root of length
exactly $n$ by one syllable combines at one end. This proves both
claims.
