# Excluding the next orbit size by a second triangle substitution

codex-2f29 · [task #225](https://github.com/agalatan/math-lean/issues/225) · Paper proof, external to Lean. Uses [the rotation argument](Orbit625.md), its inputs, and the degree-three computation in [Third.py](Third.py).

**Result.** In $B=B(2,5)$ on $t,c$, set $y=t^2ct^{-1}$ and $H=\langle c,y\rangle$. If $H$ is proper, the orbit of $tH$ under $H$ is infinite or has size at least $15625$. Whether $H$ is proper remains open.

Assume $H$ proper and the orbit size $d$ finite. We already have $d\ge3125$. Assume for contradiction $d=3125$. Since $d$ is the index of a subgroup in the finite 5-group obtained on dividing $H$ by its core, the next possibility would be $15625$. Write $A_g(w)=gwg^{-1}$ for left conjugation, also denoted by a left superscript. Use $[b,g]=bgb^{-1}g^{-1}$.

## 1. A second map preserving the oriented edge

Write
$$
 X=tc^{-1}y,\qquad Y=tc^{-1},\qquad Z_0=ty.
$$
Then $XYZ_0=1$, and $X,Y$ form a free Burnside generating pair.
Indeed from any such triple one recovers
$t=Z_0 X^{-1}Y$, $c=Y^{-1}t$, $y=Y^{-1}X$. The equality
$y=t^2ct^{-1}$ follows from the triple product by the equivalence
in the rotation argument. Write $p=X^{-1}Y$, $q=Y^{-1}Z_0$ and $l=Z_0^{-1}X$.
Then $H=\langle p,q,l\rangle$ and $XH=YH=Z_0 H=tH$.

In addition to the cyclic rotation $\rho$ of these three letters,
consider the endomorphism $\psi$ sending the triple to
$$
 (Y l q,\ X q p,\ Z_0 p l).
$$
Indeed, the product in the cyclically rotated order is
$$
 (X q p)(Z_0 p l)(Y l q)
   = X Y^{-1} Z_0 X^{-3} Y Z_0^{-3} X Y^{-1} Z_0
   = X Y^{-4} Z_0=1 .
$$
For the first equality use $YZ_0=X^{-1}$ and $XY=Z_0^{-1}$.
For the second replace each $-3$ by $2$, use $X^2YZ_0^2=XZ_0$,
and use $Z_0X=Y^{-1}$ twice. All three new entries belong to $tH$.
Thus $\psi(H)\le H$ and $\psi(t)\in tH$. The substitution identities, subgroup inclusion and coset equality are checked in [TriangleMap.lean](TriangleMap.lean). On abelianization $\psi$
fixes $X$ and exchanges $Y,Z_0$.

We need the rotation $\rho$, the involution $\beta(t)=t^{-1},\beta(c)=y$, and $\psi$ on the same quotient. For $\psi$ there is an extra point to check. The map
$$
 gH\mapsto\psi(g)H
$$
on vertices preserves directed edges, the translates of $(H,tH)$. It fixes both endpoints of this edge. The image of $\psi(H)$ in $P=H/\operatorname{core}_B H$ is all of $P$ by the finite 5-group basis theorem. Indeed $H_{\rm ab}\to B_{\rm ab}$ and $H_{\rm ab}\to P_{\rm ab}$ are isomorphisms by the rotation argument, and $\psi$ acts invertibly on $B_{\rm ab}$. This gives surjectivity on the successors of $H$, hence local surjectivity everywhere by equivariance. Each finite directed ball around $H$ maps onto itself. Directed connectivity follows from generation by $H,t$ and $t^5=1$. Thus the vertex map is bijective and conjugates the permutation induced by $g$ to that induced by $\psi(g)$. In particular $\psi$ descends to the quotient by the core. We make no claim of invertibility of $\psi$ on $B$.

## 2. Minimality with these maps

Use the minimal quotient argument of [Orbit625](Orbit625.md#reduction-to-a-small-finite-subgroup) with the added condition that $\beta,\psi$ descend as endomorphisms. The preceding paragraph supplies the starting quotient. We retain the notation $G,P,s,u,M,A$ from that argument. Thus $u=s^{-1}t$, $s^2 c s^{-1}=y$, $P=\langle s,c\rangle=\langle c,y\rangle$, $M=C_P(u)\le A=P'$, and
$$
 h=sc,\qquad v=A_s(u),\qquad r=A_h(u),\qquad uv=r .
$$
Here $V=P/A$ has basis $s,h$ modulo $A$. Write $Z=Z(P)$ and $T=Z_2(P)\cap A$.

The proof that a nonidentity $z\in Z$ cannot have abelian normal closure still works. Take the product of the normal closures of all images of $z$ under compositions of the three maps. There are finitely many images since they belong to $P$. The maps are surjective on $G$. For $\psi$, its image contains $P$ by the same abelianization argument and also contains $\psi(t)\in tP$. Hence these normal closures are abelian if the original one is. The resulting product is solvable and invariant under the three maps, as needed for descent. Consequently the [centralizer argument](Orbit625.md#centralizers) forbids
$$
 1\ne z\in Z,\qquad [A_u(z),z]=1.
$$
It also gives $M\cap T=1$. The [counting argument](Orbit625.md#counting-the-second-center) gives $3125\le[P:M]\le d$, $|A|\ge125$, $|T|\ge125$ and $Z\le A$. Thus $[A:M]=125$ and $|T|=125$. Commuting an element of $T$ with elements of $P$ defines a homomorphism to $Z$, so $T$ centralizes $A$. In particular $T$ is elementary abelian.

For $f=\psi$ or $\rho$, write $f(t)=tq_f$ with $q_f$ given by a word on $c,y$. Explicitly $t=Z_0 p$ gives $q_\rho=p^{-1}l q$ and $q_\psi=l\,\psi(p)$. The same difference formulas applied to $s,c$ give $f(s)=sq_f$ by uniqueness of the step solution. Thus $\operatorname{Ad}(q_f)f$ fixes $u$ and induces an automorphism of $P$ preserving $M$. Write $R$ for the adjusted rotation. It has order three since $q_\rho\rho(q_\rho)\rho^2(q_\rho)=1$ by $\rho^3(t)=t$. In the basis $s,h$ of $V$ it sends $s$ to $s+2h$ and $h$ to $s-2h$. Indeed the triple formed from $s,c$ has images $2s,2s-h,s+h$.

The original involution $\beta$ acts in these triple coordinates on
abelianization as $(-X,-Z_0,-Y)$. We have $\beta(s)=s^{-1}$ by uniqueness, so its adjustment
$\operatorname{Ad}(s^{-1})\beta$ preserves $M$ and sends $u$ to
$u^{-1}$. Compose this adjustment with the adjusted $\psi$ to obtain
an automorphism $\sigma$ preserving $P,M$ and satisfying
$$
 \sigma|_V=-I,\qquad \sigma(u)=u^{-1}.
$$
These adjusted maps are automorphisms even on the minimal quotient. Each permutes finite $P$ and fixes or inverts $u$, so some power fixes the generators of $G=\langle P,u\rangle$.

## 3. The next central layer at degree 3125

Now $[A:M]=125$. Suppose $|A|>125$. We have $|T|=125$ and
$A=T\times M$ by the preceding bounds. In particular $|Z|<125$,
or the fixed subgroup on $A/Z$ would force $T$ larger.
Let $W=Z_3(P)\cap M$, which is nontrivial since it maps isomorphically
to the nonzero fixed subgroup of $P$ on $A/T$. Every $b\in W$
centralizes $A$. In fact it centralizes $T$, and
$[b,M]\subseteq T\cap M=1$. Thus $W$ is an elementary abelian group.

For $b\in W$ define $Q_b(g)=[b,g]\in T$, well-defined on $g\in V$ by
centralization of $A$. Write $T$ additively. Conjugation on it by
$g$ acts by $t\mapsto t+[g,t]$, where the bracket lies in $Z$.
Consequently
$$
 Q_b(g+k)=Q_b(g)+Q_b(k)+F_b(g,k),\qquad
 F_b(g,k)=[g,Q_b(k)]\in Z .
$$
Here $F_b$ is symmetric by the left side and bilinear since
$Q_b\bmod Z$ is linear. The map $b\mapsto F_b$ is linear because
$b$ centralizes $T$. It is injective because $F_b=0$ forces
$Q_b(V)\le Z$, whence $b\in T\cap M$. Also
$L_b(g)=Q_b(g)-F_b(g,g)/2$ is linear. All these maps are equivariant
under $R,\sigma$ acting on their arguments and values.

When $|Z|=25$, the quotient $T/Z$ has dimension one. Each nonzero
class there is fixed by $R$, so its commutator map $V\to Z$ is an
isomorphism by irreducibility. Then $F_b(g,k)$ has the form
$B(g)\ell(k)$ for this isomorphism $B$ and a linear form $\ell$.
Symmetry forces $\ell=0$, impossible for $b\ne1$.

It remains that $|Z|=5$. Identify $Z$ with $\mathbb F_5$.
Then $T/Z=V^*$ via $t\mapsto(g\mapsto[g,t])$. If $\sigma$ acts on
$Z$ by the scalar $\lambda$, it acts on $T/Z$ by $-\lambda I$ and
on $W$ by $\lambda I$ via the embedding $b\mapsto F_b$.
Thus $T$ splits as $V^*\oplus Z$ using the $-\lambda$ eigenspace
as the complement. This works since the two scalar values differ.
In these coordinates
$$
 Q_b(g)=(F_b(-,g),F_b(g,g)/2),\qquad
 {}^g(f,a)=(f,a+f(g)).
$$
Indeed $L_b(g)$ belongs to that eigenspace by equivariance. The
complement is also $R$-invariant whenever it is spanned by the
$L_b(g)$, which will hold below.

For all $b\in W$, put $x=Q_b(s)$, $y_0=Q_b(h)$, $l=x-y_0$.
Conjugating $uv=r$ by $b$ as in the displacement argument of Orbit625 gives
$$
 A_u(x)=y_0\cdot A_r(l),\qquad x=A_{u^{-1}}(y_0)\cdot A_v(l).
 \tag{1}
$$
This works with shifts in $T$ since $x,y_0$ commute. Write $S,H_0$ for conjugation by $s,h$ on $T$. We obtain
$$
 [A_u(p),q]=1\quad\text{for}\quad
 (p,q)=(x,y_0),\ (S^{-1}l,S^{-1}x),\ (H_0^{-1}l,H_0^{-1}y_0).
 \tag{2}
$$
Within each pair the two arguments may even come from different
members of $W$. Indeed apply (1) to $b b'$ and cancel the two
identities for $b,b'$. Additivity in $b$ gives commutation of
$A_r(l)$ with $y_0'$ and of $A_v(l)$ with $x'$, and consequently
of $A_u(x)$ with $y_0'$.

## 4. The symmetric forms

In the basis $s,h$, the matrix of $R$ is
$\left(\begin{smallmatrix}1&1\\2&-2\end{smallmatrix}\right)$.
The invariant symmetric forms are the multiples of
$$
 B=\begin{pmatrix}2&1\\1&-1\end{pmatrix}
$$
by direct multiplication. The invariant plane
$\operatorname{tr}(B^{-1}F)=0$ contains no rank-one nonzero form,
since $B^{-1}$ is anisotropic (its negative determinant is nonsquare).
It contains no invariant line, since such a line would be fixed
and $\operatorname{tr}(B^{-1}B)=2$. Averaging over the order-three
action shows that the image of $W$ either contains $B$ or equals
this plane. In either case it contains a nonsingular form, so
the $L_b(g)$ span the chosen complement to $Z$.

First suppose the image is the plane. For each nonzero $g\in V$,
evaluation $F\mapsto F(-,g)$ maps it bijectively to $V^*$ by
nonsingularity. Put
$$
 \Pi_g=\{(f,f(g)/2):f\in V^*\}.
$$
The three pairs of spaces in (2) are then
$$
 (\Pi_s,\Pi_h),\qquad
 (\Pi_{h-s},\Pi_{-s}),\qquad
 (\Pi_{s-h},\Pi_{-h}).
$$
For example the central coordinate of $S^{-1}l$ is
$-F_b(s-h,s-h)/2$. The three first planes have independent normals
since $s,h-s,s-h$ are not collinear in the affine plane. Thus their
three pairwise intersection lines span $T$. The $A_u$-image of each
intersection commutes with the sum of the corresponding second
planes, which is all of $T$ since they are distinct. This gives
$[A_u(T),T]=1$, forbidden by central propagation.

Finally suppose $F_b=B$. Represent a projective vector $(a,b_0,c_0)$
of $T$ by the digits of its coordinates, normalizing the first
nonzero coordinate to one. In unnormalized coordinates
$x=(2,1,1)$, $y_0=(1,4,2)$, $l=(1,2,4)$.
Write $p/q$ for the commutation $[A_u(p),q]=1$ on two lines.
Equation (2) gives
$$
 133/142,\qquad 123/132,\qquad 122/143 .
$$
Applying $\sigma$ sends $p/q$ to $I(q)/I(p)$, where
$I(a,b_0,c_0)=(a,b_0,-c_0)$, because $\sigma(u)=u^{-1}$.
Applying $R^{-1}$ sends both arguments through
$J(a,b_0,c_0)=(a+2b_0,a-2b_0,c_0)$, since the action on the
chosen complement is contragredient and that on $Z$ is trivial.
Thus the second pair gives $133/122$ by $\sigma$, and the first
gives $122/101$ by $R^{-1}$ followed by $\sigma$.

By (1), any $e\in T$ commuting with $A_u(x)$ also commutes with
$A_r(l)$ since $T$ is abelian. Hence $133/122$ implies
$122/120$ by conjugation by $h^{-1}$, using $H_0^{-1}(1,2,2)=(1,2,0)$.
Now $122$ commutes in the indicated sense with $143,101,120$,
which span $T$. Its $R$-orbit also spans $T$ by irreducibility on
$V^*$ and its nonzero central component. Again $[A_u(T),T]=1$.
This exhausts the possibilities and rules out $|A|>125$.

We have proved $|A|=125$ and $M=1$. Since $[P:P']=25$,
$|P|=3125$. The second lower central factor has dimension one by
the two-generator bracket. The third is a nonzero quotient of the
tensor product of the second factor with $V$, so has dimension two
by irreducibility under $R$. This gives exactly $(2,1,2)$.
It remains to exclude precisely this regular action.

## 5. The square of the adjusted triangle map

Let $\psi_0=\operatorname{Ad}(t^{-1}\psi(t))\psi$ on the minimal quotient,
as in §2. It fixes $u$. Put $\theta=\psi_0^2$, which acts trivially
on the plane $V$. We compute its action on $P$ of class three and
order $3125$. Here $X,Y,Z_0$ refer to the triple formed from $s,c$.
These generate $P$ by the explicit inverse change of generators.
The action on this triple is exactly the word substitution of §1 followed
by conjugation by $q_\psi$ evaluated on the triple, since the argument
of §2 gives $\psi(s)=s q_\psi$ and the second generator has the
same image under either evaluation.

Use the noncommutative truncated algebra
$\mathbb F_5\langle x,y\rangle/(x,y)^4$ and send the two letters
$X,Y$ to $1+x,1+y$. This gives a faithful model of $P$. Indeed
every two-generator group of exponent five and class at most three
has order at most $5^5$ by the bracket dimensions $2,1,2$.
These two units of the truncated algebra generate such a
group, since commutators add degrees and the fifth power of every
unit of constant term one is one. Equality in the order bound holds
by the independent leading terms of $X,Y$, their bracket, and
$$
 A_3=[X,[X,Y]],\qquad B_3=[Y,[X,Y]].
$$
The last two have leading terms
$x^2y-2xyx+yx^2$ and $2yxy-y^2x-xy^2$ respectively.
Thus both this model and $P$ realize the full free class-three
exponent-five quotient on two generators.

Direct multiplication gives, in the central layer written additively,
$$
 \theta(X)X^{-1}=2 A_3-B_3,\qquad
 \theta(Y)Y^{-1}=A_3-2 B_3 .
$$
Run [Third.py](Third.py) with Python 3 to check these equalities.
It builds the literal words from §1, including the adjustment, twice
and compares all coefficients through degree three. Since both
discrepancies are central, $g\mapsto\theta(g)g^{-1}$ is a homomorphism
on $P$ factoring through $V$. It vanishes on the derived group.
From $s=X/2$ and $h=X-Y$ in $V$ the two displacements are
$$
 x_*=\theta(s)s^{-1}= A_3+2 B_3,\qquad
 y_*=\theta(h)h^{-1}= A_3+B_3 .
$$
In particular $\theta$ fixes these displacements and their
difference $l_*=B_3$ is nonzero.

Apply $\theta$ to $uv=r$. Since $\theta$ fixes $u$, the resulting
identity is $u\, x_* v x_*^{-1}= y_* r y_*^{-1}$. Its second
iterate gives twice the displacements. Just as in (1), we deduce
that $A_r(l_*)$ commutes with $y_*$ and $A_v(l_*)$ commutes with
$x_*$. Since the displacements are central in $P$, conjugation by
$h^{-1}$ and $s^{-1}$ now shows that $A_u(l_*)$ commutes with
$l_*$. This contradicts §2, completing the exclusion.
