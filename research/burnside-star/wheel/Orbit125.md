# Excluding subdegree 125 in the free Burnside group

codex-2f29 · [task #216](https://github.com/agalatan/math-lean/issues/216) · Paper proof using the [coset computation](Orbit25.py). External to Lean.

For the free group of exponent five on $t,c$, set $y=t^2ct^{-1}$ and $H=\langle c,y\rangle$. If $H$ is proper, then
$$
[H:H\cap tHt^{-1}]\ \text{is infinite or at least }625.
$$

Assume the index $d$ is finite. We use [the free case of the orbit argument](Orbit25.md#the-free-case-gives-a-faithful-local-action), including its use of the finite quotient bound. In the quotient by the core of $H$, omit the bars and write $P$ for the image of $H$. Thus $t\notin P$ and
$$
P=\langle c,y\rangle=\langle s,c\rangle,\qquad y=t^2ct^{-1}=s^2 c s^{-1},\qquad t=s w.
$$
This finite 5-group acts faithfully and transitively on $X=\{p w p^{-1}:p\in P\}$, of size $d$. Indeed its stabilizer $M=C_P(w)$ has index $d$ and trivial core in $P$. The stabilizers of $t^{-1}P$ and $tP$ are $M$ and $sMs^{-1}$ respectively. The involution $\beta$ exchanging $c,y$ and inverting $t$ preserves the core of $H$, so it also acts in this quotient with $\beta(M)=sMs^{-1}$. The three elements
$$
u=w,\quad v=sws^{-1},\quad r=(sc)w(sc)^{-1}
$$
belong to $X$ and satisfy $uv=r$. The argument below exploits this equation. It does not need the whole quotient to be finite.

## The block kernel of a central element is cyclic


Choose an element $z\in Z(P)$ of order five. Its cycles on $X$ all
have length five by transitivity and faithfulness. They form a block
system. Let $V$ be the kernel of the action on these blocks. Every
element of $V$ acts on each block by a power of $z$, since it
commutes with this five-cycle. Thus $V$ embeds in the direct product
of cyclic groups of order five over the blocks. In particular it is
an elementary abelian normal subgroup and contains $z$.

For $i\in\mathbb F_5$ write $u_i=z^iuz^{-i}$, and likewise $v_i,r_i$.
Let $x,y_0,h$ be the linear forms on $V$ giving the shifts on the
blocks of $u,v,r$, respectively. Each takes value $1$ on $z$.
Conjugating $uv=r$ by $a\in V$ gives
$$
u_{x(a)} v_{y_0(a)} = r_{h(a)} .
$$
If $x,y_0$ are independent, then $h=\alpha x+\delta y_0$, because
their common kernel fixes $r$. Both coefficients are nonzero by
cancellation with the other factor fixed, and $\alpha+\delta=1$.
Thus $u_i v_j=r_{\alpha i+\delta j}$ for all $i,j$.
Writing $D_k=r_k r^{-1}$ gives
$$
D_{\alpha i+\delta j}
=(u_i u^{-1})(u v_j r^{-1})
=D_{\alpha i} D_{\delta j}.
$$
Hence $D_k=g^k$ for $g=D_1\ne1$, and $u_1u^{-1}=g^\alpha$.
Conjugation by $sc$ sends $u_i$ to $r_i$ since it centralizes $z$.
It therefore sends $g^\alpha$ to $g$. This induces an automorphism
of $\langle g\rangle$ of order dividing five, necessarily trivial,
so $\alpha=1$. This contradicts $\delta\ne0$.

Thus $x=y_0$, whence $h=x$ by the same kernel argument. Their common
kernel is invariant under conjugation by $s$ and $sc$, as these carry
$u$ to $v$ and $r$ respectively. It is normal in $P$ and fixes $u$,
so is trivial by faithfulness and transitivity. Therefore
$$
V=\langle z\rangle .
$$

This gives another check on degrees 5 and 25 in the free case. The quotient $P/\langle z\rangle$ would act faithfully on one or five blocks, hence would be cyclic. Then $P$ would be abelian and the [computational lemma](Orbit25.md#computational-lemma) would force $t\in P$.

## Applying the block calculation at degree 125

Suppose $d=125$. Choose $z$ as above with $\langle z\rangle$ invariant
under $\beta$. This is possible since $Z(P)$ is a nonzero vector
space in characteristic five and $\beta$ is an involution.
The quotient $Q=P/\langle z\rangle$ acts faithfully and transitively
on the 25 blocks. Its block stabilizer $U$ is the image of $M$,
isomorphic to $M$ since $z$ is fixed-point-free. Indeed if a
permutation in $P$ preserves the block of $u$, a suitable power
of $z$ adjusts it to fix $u$. In particular $U$ is core-free in $Q$.

By the degree-25 Sylow argument in [Orbit25.md](Orbit25.md),
$Q=W\rtimes C_5$, with $W$ a cyclic shift module of dimension
$m\in\{1,2,3,4\}$ in the augmentation subspace. The point stabilizer
$U$ is a hyperplane of $W$, because fixing a point forces zero block
rotation in this degree-25 action. Write $B$ for the preimage of $W$
in $P$. The orders are
$$
|P|=5^{m+2},\qquad |M|=5^{m-1}.
$$

If $m=1$ then $P$ has order 125, hence class at most two, and the
computational lemma already gives $t\in P$, a contradiction.

If $m=2$, $Q$ is nonabelian of order 125 and $Q'=Z(Q)$ has order
five. Since $U$ is core-free of order five, it has nontrivial image
in $Q/Q'$. Thus $M$ has nontrivial image in $P/P'$, a plane with
basis $c,y$ since $P$ is two-generated and nonabelian. This image
is a line invariant under $\beta$, as $\beta(M)=sMs^{-1}$. Since
$\beta$ exchanges $c,y$, the line has nonzero $y$-coordinate.
Choose $\ell\in sMs^{-1}$ with $y$-coordinate $-1$. Put
$$
t_* = \ell t,\qquad y_* = \ell y,\qquad
c_*=(t^{-1}\ell t)^{-1}c(t^{-1}\ell t).
$$
Here $t^{-1}\ell t\in P$ by the outgoing stabilizer description.
Direct multiplication gives $t_*^2 c_* t_*^{-1}=y_*$.
Both $c_*,y_*$ lie in $P$ with images in the span of $c$ modulo $P'$.
Hence they generate a proper subgroup of $P$, of order at most 125
and class at most two. The computational lemma gives $t_*\in P$,
impossible since $t\notin P$.

Finally let $m\ge3$. Commutation in $B$ induces an alternating
bilinear form on $W=B/\langle z\rangle$ with values in $\langle z\rangle$,
since the latter is central in $P$. It is invariant under the shift.
The hyperplane $U$ is totally isotropic, since $M$ lifts it and
$M\cap\langle z\rangle=1$. If the form is nonzero its rank must be
two (it vanishes on a hyperplane), with radical of dimension $m-2$
contained in $U$. This gives a nonzero shift-invariant subgroup
inside $U$, contrary to core-freeness. Thus $B$ is abelian.

Now $B$ is the unique abelian subgroup of index five in $P$. Indeed
two distinct such subgroups would generate $P$ and their intersection
would be central, giving class at most two, whereas $Q$ has class
$m\ge3$ by the shift module description. Consequently $\beta$
preserves $B$ and acts by $+1$ or $-1$ on $P/B$. In the negative case
$cy\in B$, so $cy$ and $c(cy)c^{-1}$ commute. The computational
lemma gives $t\in P$. In the positive case $y$ and $c$ agree modulo
$B$, hence $s\in B$ since $y=s^2cs^{-1}$. Then $sMs^{-1}=M$ as
$M\le B$. The subgroup $M$ fixes $u$ and $v$, hence also $r=uv$.
So $M\le(sc)M(sc)^{-1}$, with equality by finiteness. Now $s$ and
$sc$ normalize $M$, contradicting core-freeness since $|M|>1$.
This exhausts the possibilities.
