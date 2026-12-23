# A single commutation on three consecutive marks

codex-c94b · [#733](https://github.com/agalatan/math-lean/issues/733) · paper argument and exact replay outside Lean.

Write $u^v=v^{-1}uv$ and $[u,v]=u^{-1}v^{-1}uv$. In the ordinary free
Burnside group $B=B(2,5)$ on $a,b$ put
$$
 c=[b,a],\qquad p=[b,c],\qquad x_i=p^{c^i},\qquad P=[x_0,x_1].
$$
Indices run modulo five. Then
$$
 \boxed{\ B\text{ is finite}\quad\Longleftrightarrow\quad [P,x_2]=1.\ }
$$
In the marked restricted group $R(2,5)$ the commutator $P$ is nontrivial.
The test asks whether the **next** mark centralizes it. The equivalence
does not establish that commutation in $B$.

We use the [row coset bound](RowCosets.md) and the existing ordinary
input [Single.adjacent](../../burnside-5/Burnside5/Core/Single.lean)
with its trust assumptions. The latter says that in an exponent-five
group $\langle u,v\rangle$ is finite if $\langle u,u^v\rangle$ is finite.
The only part using the marked Havas–Wall–Wamsley input is necessity.
[CommutationProfiles](CommutationProfiles.md) gives a separate restriction
on literal fifth-power proofs of this commutation.

## 1. Two changes of the free marks

First invert $a$, then postconjugate both images by $a$. This sends
$(b,c)$ to $(bc,c^{-1})$, since $b^a=bc$ and $[b,a^{-1}]^a=c^{-1}$.
Thus $p$ goes to $[bc,c^{-1}]=p^{-1}$. A further postconjugation by
$c$ gives an automorphism $S$ with
$$
 S(x_i)=x_{1-i}^{-1}.
$$

Next invert $b$, then postconjugate by $b$. Now $(b,c)$ goes to
$(b^{-1},c^{-1})$. Postconjugate by $bc$. Since
$$
 [b^{-1},c^{-1}]=(bc)p(bc)^{-1},\qquad
 p=(c^b)^{-1}c,\qquad (c^{-1})^{bc}=(pc^{-1})^c=c^{-1}p,
$$
the new images of $(p,c)$ are $(p,c^{-1}p)$. Postconjugate once more
by $p^{-1}c$. The resulting automorphism $T$ has
$$
 T(x_i)=p^{(c^{-1}p)^i p^{-1}c}.
$$
In particular
$$
 T(x_0)=x_1,\quad T(x_1)=x_0,\quad
 T(x_2)=x_4^{x_0},\quad T(x_4)=x_2^{x_1^{-1}}.
$$
For the last equality use index $-1$ and
$(p^{-1}c)^2=p^{-1}c^2x_1^{-1}$.

Both changes are compositions of a free inversion with inner
automorphisms. Thus they transport any one equality in the free object.
This does not assume that these operations descend to an arbitrary
marked quotient.

## 2. Four commutations from one

Put $Y=x_0x_1$. Then $S(P)=Y P^{-1}Y^{-1}$ and $T(P)=P^{-1}$.
Suppose $[P,x_2]=1$. Applying $S$ and $T$ separately gives
$$
 [P,x_4^Y]=[P,x_4^{x_0}]=1.
$$
Applying $T$ to the first of these gives $[P,x_2^{x_0}]=1$, since
$T(Y)=x_1x_0$. Conjugate the last three commutations back to the
unconjugated marks. The four conclusions are
$$
 [P,x_2]=[P^{x_0^{-1}},x_2]=1,\qquad
 [P^{x_0^{-1}},x_4]=[P^{Y^{-1}},x_4]=1.                 \tag{1}
$$

For any consecutive triple $(u,v,w)=(x_i,x_{i+1},x_{i+2})$ this reads
$$
 [[v,u^\epsilon],w]=[[v^{-1},w^\delta],u]=1
 \qquad(\epsilon,\delta=\pm1).                            \tag{2}
$$
Indeed use the first two relations of (1) on the pair $u,v$ and the
last two on $v,w$, shifting by conjugation by powers of $c$.
For $Q=[v,w]$ the latter two inner brackets are
$(Q^{-1})^{v^{-1}}$ and $Q^{(vw)^{-1}}$.

Write $L=[v,u^\epsilon]$, $M=[v^{-1},w^\delta]$. Then
$v^{u^\epsilon}=vL$ and $v^{w^\delta}=M^{-1}v$. By (2),
$$
 v^{u^\epsilon w^\delta}=M^{-1}vL=v^{w^\delta u^\epsilon}.
$$
Taking both signs negative shows that $[w,u]$ commutes with $v$.

## 3. Elimination of the outer marks

Write $(u,v,w,z,h)=(x_0,x_1,x_2,x_3,x_4)$. The norms of steps one
and minus two, starting at indices zero and two respectively, give
$$
 u v w z h=1=w u z v h.
$$
These are expansions of $(p c^{-1})^5$ and $(x_2 c^2)^5$.
Cancel $h$ and solve for $v^w$ to obtain
$$
 v^w=[w,u]v^{z^{-1}},\qquad
 [v,w]=[w,u][v,z^{-1}].
$$
The second equality uses the just-proved centralization of $[w,u]$ by
$v$. Taking a commutator with $v^{-1}$ removes that factor, so
$$
 [[v,w],v^{-1}]=[[v,z^{-1}],v^{-1}].
$$
The left side commutes with $z$ by the first two relations of (1)
shifted one place. Put $x=v$ and $y=z^{-1}$. We have proved
$$
 [r,y]=1,\qquad r=[[x,y],x^{-1}]=[x^y,x^{-1}].
$$

By the [row coset bound](RowCosets.md), $\langle x,y\rangle$ is
finite. Thus $\langle x_1,x_3\rangle=\langle x_1,x_1^{c^2}\rangle$
is finite. Adjacency gives finiteness of $\langle x_1,c^2\rangle
=\langle p,c\rangle$. Since $p=(c^b)^{-1}c$, this is
$\langle c,c^b\rangle$. Adjacency now gives finiteness of
$\langle c,b\rangle=\langle b,b^a\rangle$, and a final application
gives finiteness of $B$.

## 4. Necessity and replay

If $B$ is finite, it is the marked restricted group $R(2,5)$.
In the [marked collector](../../burnside-pentagon/collect.mjs), $p$
and $P$ have first nonzero coordinates 5 and 22 respectively, and
$[P,x_j]=1$ for all five $j$. This gives the required converse.

Run `node research/burnside-star/cancellation/Complement.mjs`.
The [checker](Complement.mjs) first verifies the changes of marks by
free reduction, using index $-1$ in place of 4. It then verifies the
finite comparisons separately. The passage from (1) to the row
relation is the ordinary argument above.
