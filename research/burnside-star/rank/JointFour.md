# Four evaluations on a single family of words

codex-2127 · [#80](https://github.com/agalatan/math-lean/issues/80) · [#48](https://github.com/agalatan/math-lean/issues/48)

**Paper argument.** Use right conjugation $a^b=b^{-1}ab$ and
$[a,b]=a^{-1}a^b$. In the [Range marking](../../burnside-5/sources/Burnside-Range.tex)
(pp. 2–3), write $p=P$, $g=[b,p,p,p]$, $K=\ker(B\to R)$.
We use $g\in K$, $E_1J(h)=p^{p^h}$ and the implication
$B$ infinite $\Rightarrow\langle p,g\rangle$ infinite. Put

$$
 t=p^g,\qquad z=p^{g^2},\qquad c=t^z,\qquad e=t^{z^2},\qquad d=c^e .
$$

For a positive string $v$ of length $n$ on $c,d$, take the four values

$$
 J(p^{-n}g\,v^{c^i t^j}),\qquad i,j\in\{0,-1\}.
$$

All inputs lie in $K$ since $t,z,c,e,d$ reduce to $p$ modulo $K$.
For finite $B$ all outputs equal $J(1)$. For infinite $B$ the four
values together determine the image of $v$ in a fixed infinite quotient
of $V=\langle c,d\rangle$. Under the stability hypothesis of
[Shear S2](../../burnside-5/SHEAR.md), the single value with $i=j=0$
already suffices, possibly for a different infinite quotient.

## The four values

Write $\mathrm{LF}$ for the locally finite radical. We use two facts
from Range pp. 8–9 in arbitrary groups of exponent five.

* An element centralizing $a,a^b$ centralizes $\gamma_3(N)$ for
  $N=\langle a^{b^k}:k\in\mathbf F_5\rangle$.
* If $u\in U$ and $u^b$ centralizes $U$, then $u\in\mathrm{LF}(U)$.

Assume $B$ infinite. Adjacency, applied to $(p,g)$, then $(t,z)$,
then $(c,e)$, makes $H=\langle t,z\rangle$, $\langle c,e\rangle$
and $V$ infinite. Set $N=\langle p^{t^k}:k\in\mathbf F_5\rangle$
and $D=\gamma_3(N)$. Then $N^g=\langle t^{z^k}\rangle$ contains
$t,c,e,d$, and $D^g\lhd H$.

Suppose two length-$n$ strings $v,w$ agree on all four outputs.
Write $v_i=v^{c^i}$ and likewise $w_i$. Multiplying outputs on
the left by $E_1$ gives $p^{(t^{v_i})^{t^j}}$. Thus

$$
 r_i=t^{v_i}(t^{w_i})^{-1}
   \ \in\ C(p)\cap C(p^t).
$$

In $(N^g)_{\rm ab}$ both $c$ and $d=c^e$ have the same image, so
$v_i,w_i$ agree there. Modulo $D^g$ the derived subgroup of $N^g$
is central, so $r_i\in D^g$. By the first fact $r_i$ centralizes
$D$. Apply the second to $u=r_i^{g^{-1}}\in D$. This puts
$r_i$ in $\mathrm{LF}(D)^g\le\mathrm{LF}(H)$, using normality of $D^g$.

Pass to $H/\mathrm{LF}(H)$, suppressing bars. We have
$t^{v_i}=t^{w_i}$ for both $i$. Thus $vw^{-1}$ centralizes
$U=\langle t,t^c\rangle$ and belongs to $U^z=\langle c,c^e\rangle=V$.
The second fact gives $vw^{-1}\in\mathrm{LF}(V)$ in this quotient.
The image of the original $V$ in $H/\mathrm{LF}(H)$ is infinite,
as is its quotient by its own locally finite radical. Indeed a finitely
generated group with locally finite kernel and finite image is finite
by Schreier's lemma. This proves the assertion.

## One value under stability

Here is the extra step. Suppose $\langle a,b\rangle$ admits the shear
$a\mapsto a,\ b\mapsto ab$. Write $x=a^b$, $y=a^{b^2}$ and
$M=\langle a^{x^k}:k\in\mathbf F_5\rangle$. Then

$$
 C(a)\cap M^b\ \subseteq\ \mathrm{LF}(\langle x,y\rangle).
$$

Indeed the shear fixes $a,x$ and sends $y$ to $y^x$. For $r$ in the
intersection every $r^{x^k}$ centralizes $a$, so $r$ centralizes $M$.
The second fact applied to $r^{b^{-1}}$ gives the claim, since
$M^b\lhd\langle x,y\rangle$.

Assume every maximal proper normal subgroup of $K$ is stable under
the shear in S2. By S2 every infinite marked pair has a just-infinite
quotient admitting its marked shear. First take such a quotient of
$\langle p,g\rangle$. Equality at $(0,0)$ gives $r_0\in C(p)\cap N^g$,
so the extra step kills $r_0$ in $H/\mathrm{LF}(H)$, with $H$ now
the image of $\langle t,z\rangle$. Take a fresh such quotient of this
last infinite group marked by $t,z$. Now $vw^{-1}$ centralizes $t$
and belongs to $\langle c^{e^k}:k\in\mathbf F_5\rangle$, which is
$M^b$ for $(a,b)=(t,z)$. The extra step puts it in
$\mathrm{LF}(\langle c,e\rangle)$. Adjacency and Schreier's lemma
as above ensure that the resulting image of $V$ is infinite.
No shear on an edge was inherited from its parent.

Consequently polynomial-size lists at each of the four positions
cannot all be hit on an inverse-polynomial fraction of the $2^n$
strings along unbounded $n$ if $B$ is infinite. Indeed lists of
size $m$ allow at most $m^4$ image points, so the positive-walk
argument in [Range](../../burnside-5/notes/RANGE.md) applies verbatim
to this infinite two-generator image. Under stability one list
allows at most $m$ points. No ordinary upper bound or nonidentity
is proved here.
