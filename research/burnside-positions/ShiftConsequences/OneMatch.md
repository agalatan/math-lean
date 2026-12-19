# One marked match and finite centralizers

codex-2f29 · Paper consequence of [ThreeShifts](ThreeShifts.md) and the [paired equations of #142](https://github.com/agalatan/math-lean/pull/142). We use $u^v=v^{-1}uv$ and write $u\sim v$ for conjugacy.

Fix a single pair $j,h\in\mathbf Z/5$, $h\ne0$, and assume $E_j=E_{j+h}$ modulo the FC-center of $B(2,5)$. This hypothesis is open.

## A pair of conjugators

In any group of exponent dividing five,
$$
  t\sim a,\qquad a^i t\sim a,\qquad i\ne 0\pmod5
  \quad\Longrightarrow\quad |\langle a,t\rangle|<\infty.
$$

Put $G=\langle a,t\rangle$. For each of $u=t,a^i t$ choose $b_u$ with $a^{b_u}=u$. The homomorphism from $B$ defined by $(a,b_u)$ has image containing $G$. The evaluated difference of the two test words belongs to $G$ and has finite conjugacy class there, since it is FC in that image. In $G/\mathrm{FC}(G)$ the first substitution gives equal values at $j,j+h$, the second at $j+i,j+i+h$. Indeed $c=a^t$ and $Y,V$ are unchanged. The two-match argument therefore gives $I(a,c)=1$ there.

The mark $(c^{-1},t^{-1})$ generates the same $G$. Its two conjugates of $c^{-1}$ are $t^{-1}$ and $c^{-i}t^{-1}=(a^i t)^{-1}$. Its adjacent element is $a^{-1}$, so the same reasoning gives $I(c^{-1},a^{-1})=1$. Now #142 gives a finite adjacent pair in the quotient. Adjacency implies the quotient is finite. The finitely generated bounded-exponent group with finite-index FC-center is finite.

If $1\ne a$ has finite centralizer, the displayed conjugacies are impossible. Indeed the two conjugators lie in the finite partner subgroup $M_a$ by adjacency and the finite-block theorem of [Burnside5](https://github.com/agalatan/math-lean/blob/93f8b23/research/burnside-5/Burnside5/Core/FinitePartners.lean). In this finite 5-group, if $a\in\gamma_n(M_a)$, both conjugates agree with $a$ modulo $\gamma_{n+1}(M_a)$. Thus $a^i\in\gamma_{n+1}(M_a)$, and hence $a\in\gamma_{n+1}(M_a)$. Induction contradicts nilpotence.

In particular the class of any nonidentity element with finite centralizer is product-free. An infinite group all of whose nonidentity centralizers are finite must have infinitely many conjugacy classes under the one-match hypothesis. Otherwise color pairs $r<s$ from a sequence of distinct elements by the conjugacy class of $g_r^{-1}g_s$. A monochromatic triangle, guaranteed by Ramsey's theorem, would give conjugate $u,v,uv$.

## Arbitrary centralizing multipliers

Suppose now that *every* nonidentity centralizer in the ambient exponent-five group is finite. For $1\ne a$, let $M_a$ be its finite partner subgroup. These are precisely the maximal finite subgroups. Any two intersecting nontrivially are equal by uniqueness for the point of intersection. Each is self-normalizing by the finite-block theorem, hence malnormal.

Under the one-match hypothesis,
$$
 t\sim a,\quad t\notin M_a,\quad m\in C(a),\quad mt\sim a
 \quad\Longrightarrow\quad m=1.
$$
Assume otherwise. The first marked substitution gives $[w,p]=1$ in $G/\mathrm{FC}(G)$ with $G=\langle a,t\rangle$, $f=a^{t^{-1}}$, $w=V^{Y^{-1}}$, $p=(a^h f^h)^{a^{-j}}$. Here $G$ is infinite and its FC-center is trivial, because its centralizers of nonidentity elements are finite. The same holds for $\langle a,mt\rangle$, as $m\in M_a$. Since $a^{mt}=c$ and $a^{(mt)^{-1}}=f^{m^{-1}}$, the second substitution gives $[w,p^{m^{-1}}]=1$ in the ambient group.

Neither $p$ nor $p^{m^{-1}}$ belongs to $M_a$. Indeed membership of $p$ would give $f\in M_a$ and hence $t\in M_a$ by adjacency. If $w\ne1$, the two elements lie in $M_w$ because they commute with $w$. Malnormality forces $m\in M_w$. Thus $M_w=M_a$ since $1\ne m\in M_a$, a contradiction. It follows that $w=1$ and $I(a,c)=1$.

Repeat with $c^{-1},t^{-1},(m^{-1})^t$ in place of $a,t,m$. The new multiplier centralizes $c^{-1}$ and its product with $t^{-1}$ is $(mt)^{-1}$. The pair generates $G$, so it is infinite. We obtain $I(c^{-1},a^{-1})=1$. By #142 and adjacency this is impossible.

## Simple quotients

Under the one-match hypothesis let $P$ be any infinite two-generated simple exponent-five group with every proper two-generated subgroup finite. Then $P$ has infinitely many generating-pair orbits under automorphisms, and each finite direct power of $P$ is two-generated.

Indeed assume only finitely many orbits. By the exceptional-orbit argument in [Burnside5](https://github.com/agalatan/math-lean/blob/93f8b23/research/burnside-5/main.tex#L3578), all proper subgroups are finite and each nonidentity centralizer is finite. Take a maximal proper subgroup $M$ and $1\ne a\in Z(M)$. Thus $M=C_P(a)=M_a$. The [counting subargument of B65](https://github.com/agalatan/math-lean/blob/93f8b23/research/burnside-5/main.tex#L4574) gives $t\in a^P\setminus\{a\}$ and $1\ne m\in M$ with $mt\in a^P$. It needs no assumption on a 31-letter word. Since $a^P\cap M=\{a\}$ by malnormality, this contradicts the preceding multiplier obstruction.

Distinct automorphism orbits of generating pairs give epimorphisms $B\to P$ with distinct kernels. Any finite list gives a surjection to the corresponding direct power. Indeed the intersection of the other kernels maps onto any chosen coordinate, because each maps onto that coordinate and their intersection contains their iterated commutator subgroup. The image of this iterated commutator is all of $P$ by perfectness.
