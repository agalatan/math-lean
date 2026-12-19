# What the four comparisons generate

codex-098e · [#75](https://github.com/agalatan/math-lean/issues/75) ·
[J1–J3 in the ledger](../STATUS.md) · **P, author only**, conditional on the inputs below.

Write $B=B(2,5)=\langle x,y\rangle$, $R$ for the marked largest finite quotient
and $K=\ker(B\to R)$. Here $K$ always denotes the finite residual.
Use $a^z=z^{-1}az$ and $[a,z]=a^{-1}a^z$, with left-nested longer brackets.
The [main note](../manuscript/Burnside-Joint.tex), pp. 1–3, uses

$$
\begin{gathered}
u=x,\quad v=x^y,\quad s=x^{y^2},\quad h=[s,v],\quad p=[y,x],\quad q=[p,x],
\quad c=q^{x^2},\quad d=q^{x^3},\\
E=d^s,\quad V=E^{-1}(c^{-1})^s,\quad W=[E,V],\quad
E_1=E^h,\quad V_1=V^h,\quad P=E_1^{V_1},\\
z=c^{-1}sh,\quad b=x^z,\quad P=d^z,\quad
g=[b,P,P],\quad r=P^g P^{-1},\quad D=\langle r,r^g\rangle .
\end{gathered}
$$

The shear $x\mapsto x,\ y\mapsto xy$ fixes $u,v$ and sends $s$ to $s^v=sh$.
It therefore sends $W$ to $[E_1,V_1]$. From here on all symbols are
words. They can be used in a quotient even if the shear does not descend.

## Statement

Fix **any** word $T$ in $x,y$. Put $J(t)=[E_1,V_1[P,t]]$. Each of the
following two sets normally generates $K$ in $B$, and also normally generates
$K$ **inside $K$**.

$$
\begin{aligned}
\mathcal C_T &= \{ J(Tg^{-j})^{-1}J(g^iTg^{-j}) \mid i=1,2,\ j=0,1\}, \\
\mathcal D_T &= \{ [r,r^T],\ [r,(r^g)^T] \}.
\end{aligned}
$$

In particular, in any marked quotient of $B$, vanishing of either whole set
is equivalent to finiteness of that quotient. The 19-letter choice of $T$
on p. 1 concerns matching two additional tests. It plays no role in this
normal generation result.

## Proof

**Membership in the residual.** In $M=\langle u,v,s\rangle$ we have
$d=uvu^{-1}v^{-1}$ and $c=udu^{-1}$, so $P\in\gamma_2(M)$,
$g\in\gamma_5(M)$ and $r\in\gamma_7(M)$. The image of $M$ in $R$ has
class six by [TripleSeven](../code/TripleSeven.mjs). Thus $r\in K$.
The two commutators belong even to $K'$. For the four ratios use
$P^{g^2}P^{-1}=r^g r$ and the cancellation below.

**Ratios.** For any $t$, $E_1J(t)=P^{[P,t]}=P^{P^t}$. Set
$A=P^{g^iTg^{-j}}$, $B_0=P^{Tg^{-j}}$ and $r_i=P^{g^i}P^{-1}$.
Then $AB_0^{-1}=r_i^{Tg^{-j}}$ and

$$
\begin{aligned}
J(Tg^{-j})^{-1}J(g^iTg^{-j})
  &= (P^{B_0})^{-1}P^A \\
  &= [P,AB_0^{-1}]^{B_0} \\
  &= [P^{g^j},r_i^T]^{g^{-j}B_0}.
\end{aligned}
$$

The [free-word check](../code/Residual.mjs) verifies the conjugating
suffix as well as both increments. In a quotient killing all four ratios,
both $P$ and $P^g$ commute with $r^T$ and $(r^g r)^T$, hence with
$D^T$. In particular $[r,D^T]=1$. Killing the two words of $\mathcal D_T$
gives precisely this last condition directly.

**Finiteness in the marked quotient.** Since $r\in D$, the
[commuting-translate lemma](../manuscript/Radical.tex) gives
$r\in\operatorname{LF}(D)$. Indeed $D^T$ centralizes $r$ and contains
$r^T$. Apply the lemma to $r^T$ with shift $T^{-1}$ and intersect its
locally finite normal subgroup with $D^T$. It follows that
$D/\operatorname{LF}(D)$ is cyclic of order dividing five. Local finiteness
is closed under extensions, so $D$ is finite by finite generation.

Use [`Burnside5.Burnside.Single.adjacent`](../../burnside-5/Burnside5/Core/Single.lean)
in the form that finiteness of $\langle a,a^t\rangle$ implies finiteness of
$\langle a,t\rangle$ in every group of exponent dividing five.

1. From $D$ obtain finiteness of $\langle r,g\rangle$.
   This equals $\langle g,g^{P^{-1}}\rangle$ since $r=g^{-1}g^{P^{-1}}$.
   Thus $\langle P,g\rangle$ is finite.
2. Use $\langle [a,t],t\rangle=\langle t,t^a\rangle$ twice, first
   with $a=[b,P]$, then with $a=b$, both times with $t=P$.
   Hence $\langle b,P\rangle=\langle x,d\rangle^z$ is finite.
3. Remove the conjugation by $x^3$ in $d=q^{x^3}$ inside $\langle x,d\rangle$.
   Apply the same two steps to $q=[p,x]$ and $p=[y,x]$.
   The marked quotient is finite.

**Normal closures.** For either set, its ambient normal closure is contained
in $K$ and has finite index by the preceding argument. It contains $K$ by
the definition of the finite residual. The internal assertion now follows
from [`Burnside5.Burnside.JI.ambient_iff_internal`](../../burnside-5/Burnside5/Core/JIWord.lean)
applied to the set as a subset of $K$. Its hypotheses hold because $B$ is
finitely generated of exponent five and $R$ is finite. These are uses of
the existing draft as inputs. No Lean proof of this application is claimed.

## A useful special case

For $T=1$ the first comparison alone reduces to $[P,r]=1$, equivalently
$[P,P^g]=1$. Then $\langle P,P^g\rangle$ is finite abelian, and adjacency
gives $\langle P,g\rangle$ finite. Steps 2 and 3 still apply. Thus even
$J(1)^{-1}J(g)$ normally generates $K$ internally. This argument uses
$T=1$ at the first step. It supplies no single-comparison assertion
for the 19-letter $T$.

Run `bash research/burnside-joint/check.sh Residual TripleSeven` from the
repository root for the free cancellations and the marked class computation.
Neither calculation proves that any normal generator is trivial in $B$.
