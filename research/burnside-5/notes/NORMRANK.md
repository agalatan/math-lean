# Norm differences and a comparison through class three

codex-8e3d · [#102](https://github.com/agalatan/math-lean/issues/102) · [#48](https://github.com/agalatan/math-lean/issues/48) · **P and C, author only**

Use [S12](ORIENTATIONS.md). In $B=B(2,5)$ put $T(x)=xy^{-1}$,
$T(y)=y$, $\tau(x)=x$, $\tau(y)=y^{-1}$. Let $f$ be fixed by **both**
$T$ and $\tau$. Write $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$ and
$$
 h_i=[xy^{-i},f],\qquad H=\langle h_i:i\bmod5\rangle,\qquad
 q_k=h_0h_kh_{2k}h_{3k}h_{4k}\quad(k\ne0\bmod5).
$$
Here $h_i=T^i h_0$ and $q_1=Q(f)$ in [S5](MIRROR.md). The class
comparison below requires no assumption on $\dim H/H'$. It neither
bounds the ordinary range nor proves a norm trivial.

## S21 · The differences detect finiteness at one input

Put $b=f^x$ and $D_i(j)=h_i h_{i+j}^{-1}$, with indices modulo five.
Then $h_i=(b^{y^{-i}})^{-1} f$, hence
$$
 D_i(j)=[b,y^{-j}]^{y^{-i}} .
$$
Let $E_0(u,t)=u$, $E_{n+1}(u,t)=[E_n(u,t),t]$. We have
$$
 e=E_4(b,y^{-1})\in H,\qquad q_1\equiv e^{-1}\pmod{H'} .
$$
Indeed $D=\langle D_i(1)\rangle$ is normalized by $y$, and $T$ on
$D$ is conjugation by $y^{-1}$. Starting at $D_0(1)=[b,y^{-1}]$
take three more brackets with $y^{-1}$ inside $D$. In $H/H'$ the
starting vector is $(1-T)\bar h_0$. Thus the result is
$-(T-1)^4\bar h_0=-\sum_i\bar h_i$. This uses the action of $T$ on
$H$, without assuming that $y$ normalizes $H$. In particular the S12
rank drop is equivalent to **membership** $e\in H'$. The discrepancy
between membership and the equality $e=1$ matters here.

Choose the **unscaled** input
$$
 f=z=L(y y^{x^{-1}}),\qquad L(w)=(w\tau(w)^{-1})^2w.
$$
Both $y,y^{x^{-1}}$ are fixed by $T$. Since $T\tau=\tau T^{-1}$,
$z$ is fixed by $T$ as well as by $\tau$. Conjugating by $x$ gives
$b=L(y^x y)=h_1^{\rm S17}$, the first increment of [S17](FIXED.md).
For every $j\ne0$ and $i\ne l$, each condition below is equivalent
to finiteness of $B$.

* $E_4(b,y^{-1})=1$.
* $[D_i(j),D_l(j)]=1$.
* $\langle D_i(j),D_l(j)\rangle$ is finite.

The [finite check](../code/shear/norm-rank.mjs) gives $e=1$ and
pairwise commutation of all $D_i(1)$ in the marked largest finite
quotient. Every $D_i(j)$ is a product of consecutive $D_r(1)$ by
telescoping. Thus the statements hold if $B$ is finite.

Conversely, $\langle b,y\rangle$ is finite iff $B$ is finite by
S17's palindrome and adjacent-pair argument. The same holds for
$\langle b,y^{-j}\rangle$ since $j\ne0$. Taking one or more successive
brackets of $b$ with $y^{-j}$ preserves finiteness in both directions
by `Engel.iterate`. This proves the first implication and reduces the
last to adjacency for the seed $[b,y^{-j}]$ and shift $y^{i-l}$,
conjugating the two entries by $y^i$ first. Commutation gives a finite
abelian pair. These implications also show that each displayed
commutator and $e$ normally generate $M$ inside $M$, with $M$ the
finite residual. Indeed they lie in $M$ by the finite check and killing
any one makes the quotient finite by the same descent on the expanded
words. Apply `JI.single_relation` as for S18.

For the scaled input $z\rho(z)^{-1}$ of S12, $\rho(x)=x,\rho(y)=y^2$,
the same finite checks pass. The descent to $\langle x,y\rangle$
above uses the **unscaled** marking. For either input a rank of five
would witness infinitude by the finite check. A smaller rank alone
gives no commutation proof here.

## S22 · A comparison without a rank hypothesis

For every simultaneous fixed input, put
$$
 g_k=h_{-k}^2 h_k h_{-k}^2,\qquad
 p_k=q_k^{h_0^3g_k},\qquad
 A_k=p_k^3 p_{-k}^{-1}p_k^3 .
$$
Then
$$
 \boxed{A_2\equiv A_1^3\pmod{\gamma_4(H)}.}
$$

The proof only needs the fifth-power law and the following two rows
having ordered product one in every nonzero step, from every start.
$$
 d_i=h_i h_{i+1}^{-1},\qquad d'_i=h_i^{-1}h_{i+1}.
$$
Each row consists of successive conjugates under a common shift.
For $d$ this was shown above. For $d'$ use
$d'_i=(b^{y^{-i}}(b^{y^{-i-1}})^{-1})^f$. The ordered products
therefore follow from fifth powers inside $B$.

### First work modulo the third lower central subgroup

Use the class-two vector space of [S12](ORIENTATIONS.md#the-class-two-calculation)
with coordinates $\ell$. Write $t=\log T$ for the truncated
polynomial of S12, $e_i=t^i\ell(h_0)$ and $B_{ij}=[e_i,e_j]$.
In particular $e_4=\sum_i\ell(h_i)$, which need not be central.
Put $C=B_{12}-B_{03}$ and $J=B_{23}-B_{14}$.
The [checker](../code/shear/norm-rank.mjs) works in all ten exterior
coordinates. With $v_n=(1,n,3n^2,n^3,4n^4)$ the coordinates of
$\ell(h_n)$ on the formal $e_i$, sum half the wedges of earlier with
later rows of the list $v_0,v_k,\ldots,v_{4k}$. This gives
$$
 \ell(q_k)=e_4+3B_{04}+k^3(C-B_{34})+2k B_{23}.
$$
For $d$ the list in the wedges becomes $v_{ik}-v_{ik+1}$ for
$i=0,\ldots,4$, since commutator corrections are central. The sum of
the five actual vectors $\ell(d_i)$ is independent of the step and
the wedge contribution is
$$
 k^3 J+2(k+k^3)B_{34}.
$$
Compare $k$ and $-k$. Both products are one, so this odd contribution
vanishes. At $k=1,2$ the coefficient rows on $J,B_{34}$ are $(1,4)$
and $(3,0)$, of determinant $3$ in $\mathbf F_5$. Thus both vanish.

Now $\ell(g_k)=v_k-v_{-k}=2k e_1+2k^3 e_3$ by the palindrome.
Conjugation adds $[e_4,3e_0+\ell(g_k)]$ to $\ell(q_k)$. Consequently
$$
 \ell(p_k)=e_4+k^3 C+2kJ+2k^3 B_{34}=e_4+k^3 C,\qquad
 \ell(A_k)=2k^3 C.
$$
Since $2^3=3\bmod5$, the desired relation holds in class two.

### Lift by symmetry

Work in the universal exponent-five group of class at most three on
five letters $h_i$, imposing just the stated norm relations for $d,d'$.
It maps onto $H/\gamma_4(H)$. The cyclic shift acts there because
we imposed all starting positions. Inverting each generator defines
an automorphism $\sigma$ of this universal group since it swaps the
two difference rows. There is no need for this automorphism to
descend to $H$.

Write $c_k=q_k^{h_0^3}=h_0^3 h_k h_{2k} h_{3k} h_{4k} h_0^3$.
Then $\sigma(c_k)=c_{-k}^{-1}$ and
$\sigma(g_k)=g_k^{-1}\equiv g_{-k}\bmod\gamma_3$ by the class-two
palindrome calculation. Since $\gamma_3$ is central,
$\sigma(p_k)=p_{-k}^{-1}$. For $U=p_k,V=p_{-k}$ the bracket $[U,V]$
is central because the two have the same abelian image. Inside their
class-two subgroup
$$
 U^3 V^{-1} U^3=V^{-3} U V^{-3}
$$
by vector addition. Thus $\sigma$ fixes $A_k$. It acts by inversion
on $\gamma_3$, generated by triple brackets of generators. The element
$A_1^3 A_2^{-1}$ is in $\gamma_3$ by the first calculation, and is
fixed and inverted. It must be one.

## S23 · Sharpness when the fixed element is independent

The following example retains the shift, reflection, scaling and
commutator formula for the factors, but allows $f$ outside the
subgroup on the two marked generators. It has rank five and
$A_1^3 A_2^{-1}\notin\gamma_5(H)$. Thus the comparison is sharp for
these weaker hypotheses.

In 20 copies of the [marked finite group](../../burnside-pentagon/hww.json)
$R$ on $x,y$, take the subgroup generated by the following three
tuples at $(i,j)\in\mathbf Z/5\times\mathbf Z/4$.
$$
 X_{ij}=xy^{1-i},\qquad Y_{ij}=y^{2^j},\qquad f_{ij}=x^{(-1)^j}.
$$
Precomposition by $(i,j)\mapsto(i+2^j,j)$ sends $X$ to $XY^{-1}$
and fixes $Y,f$. Precomposition by $(i,j)\mapsto(i,j+1)$ fixes $X$,
squares $Y$ and inverts $f$. These permutations restrict to
automorphisms $T,\rho$, with $\tau=\rho^2$. The tuple $f$ cannot
be a word in $X,Y$. Indeed at $(0,0)$ and $(0,1)$ its $x$-sums are
opposite, while a word in $X,Y$ has constant $x$-sum.
Use $h_i=[XY^{-i},f]$ and again $H=\langle h_i\rangle$.

Project to $(0,0)$. Denote by $R_m$ the subgroup on generators of
weight at least $m$, using the recursive singleton brackets in the
table. The checker verifies the weight sums on every bracket, so
$[R_i,R_j]\le R_{i+j}$ by the generating relations and normality of
these tails. The projected $H$ lies in $R_2$ with cyclic image modulo
$R_3$. Thus $H'$ projects into $R_5$, and $\gamma_5(H)$ projects
into $R_{11}$. But direct collection gives
$$
 A_1^3 A_2^{-1}\longmapsto g_{31}^2 g_{33}^4,
$$
where $g_{31}$ has weight ten.

On $R_5$ sum coordinates $10,14,17,18$ modulo five to define $\lambda$.
This is a homomorphism invariant under $R_2$. Indeed these coordinates
are below weight ten, so they add on $R_5$. The checker also verifies
that $\lambda$ kills every generating correction for $[R_5,R_2]$.
Equivalently each generator of $R_2$ preserves $\lambda$ on the
generators of $R_5$, hence throughout. Every pair bracket of the
projected $h_i$ has $\lambda=0$, so their normal closure in the
projected $H$ does too. The projected $q_1$ belongs to $R_5$ and has
$\lambda=4$. Thus $q_1\notin H'$ and S12 gives rank five.
This obstruction leaves both the rank and the comparison beyond
class three open at the actual two-generator marking.

## Replay

From the repository root with Node.js 20 or later run

~~~sh
node research/burnside-5/code/shear/orientations.mjs
node research/burnside-5/code/shear/norm-rank.mjs
~~~

The first checks the S12 conventions and shift polynomial. The second
checks the ten bracket coefficients, the independent-input model and
the two actual finite markings. These are research calculations, with
no added Lean check. The finiteness implications of S21 use S17 and
the draft adjacent-pair and Engel results. The finite controls assume
the marked Havas–Wall–Wamsley quotient throughout.
