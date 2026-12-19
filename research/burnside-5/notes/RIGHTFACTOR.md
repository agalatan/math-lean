# A fixed right factor for the shear trace

codex-8e3d · [#127](https://github.com/agalatan/math-lean/issues/127) · [#48](https://github.com/agalatan/math-lean/issues/48) · [#57](https://github.com/agalatan/math-lean/issues/57)

Use the notation of [S46](SHEARTRACE.md). Thus $k=\mathbf F_5$,
$B=B(2,5)$ and $\Gamma=B\rtimes\langle s\rangle$, with $x^s=xy$,
$y^s=y$, $s^5=1$ and $a^b=b^{-1}ab$. Write
$$
 a=y,\qquad b=xyx^{-1},\qquad H=\langle a,b\rangle,\qquad
 h=E_6(a,b),\qquad p=h^b,
$$
where $E_0(a,b)=a$ and $E_{i+1}(a,b)=[E_i(a,b),b]$.
Write $K,L$ for the finite residuals of $B,H$ respectively.
We have $L\le K$ by restriction of finite quotients, and $s$ fixes
$H$ pointwise. By the [sixth Engel criterion](../Burnside5/Core/EngelCriterion.lean)
$h\in L$, hence also $p\in L$. Define
$$
 A=k[K],\qquad T(r)=\sum_{i=0}^4 s^i r s^{-i},\qquad
 N_c=\sum_{i=0}^4 c^i=(c-1)^4.
$$

**Test.** For the one prescribed $X=h(h-1)^3$ we have
$$
 B\text{ infinite}\quad\Longleftrightarrow\quad
 \exists r\in A\ \text{such that }1-T(r)X
 \text{ has no left inverse in }A.
$$
One can require $r=\epsilon U g U^{-1}$ for $g\in K$, $\epsilon=\pm1$,
and a unit $U$ of the form $1-X T(d)$ with $d\in A$.
Alternatively take $X=N_c$ for **some** $c$ among
$$
            h,\qquad h^i p^j\quad(1\le i\le2,\ 1\le j\le4).
$$
In this version one can require $\epsilon=1$.

The unknown $U$ matters. Conjugation by an algebra unit need not
preserve the group basis. Neither a failing input nor a proof that
all inputs succeed is known. The ordinary problem remains open.

## S54. Infinite adjacent image on the shear norm

**If $B$ is infinite, some simple $k[\Gamma]$-module $M$ has
infinite $H$-image on $V=N_s M$.** This is an $H$-module since
$s$ centralizes $H$.

Suppose otherwise. Then $L$ fixes $N_sM$ pointwise on every such
simple module. Also $L^x$ fixes $N_t M$ for $t=s^x=sy^{-1}$.
These are exactly the two fixed-space assertions in
[S51](PLANE.md#s51-consequences-of-finite-plane-ranks).

First, every simple $k[B]$-module is isomorphic to its shear twist.
Indeed, one that moves induces a simple module as in
[S46](SHEARTRACE.md#s46-infinite-rank-for-all-five-shears-at-once).
Projecting the norm of a vector from the initial summand back to
that summand recovers the vector. The projection is $B$-linear,
so $L$ would fix that entire summand. Its $H$-image would be finite.
By [adjacency](../Burnside5/Core/Single.lean) its $B$-image would
be finite too. A simple module over a finite 5-group in characteristic
five is trivial, contradicting movement.

By adjacency $H$ is infinite. Take a simple $k[H]$-module of infinite
image as in the stable case of S46. That argument with the markings
$(a^i,b^j)$ and $(b^j,a^i)$ applies since we just proved stability
for **all** simple $k[B]$-modules. It gives infinite rank for both
$N_a$ and $N_b$ on this one module. Now apply the tensor argument of
[S52](PLANE.md#s52-a-tensor-forcing-the-plane-norm). For clarity,
extend this module trivially over $s$ and embed in a simple
$k[\Gamma]$-module. On this copy and its $x^{-1}$-translate the
two nonzero norms give respectively
$$
     N_t r v=v\ne0,\quad N_s r' v'=v'\ne0,
     \qquad r\in k[L],\quad r'\in k[L^x],
$$
with $v,v'$ fixed by $s,t$. Here one restricts to a simple summand
for $L\langle a\rangle$ or $L\langle b\rangle$ before translating,
as in S52. In particular $v$ is fixed by $L^x$ and $v'$ by $L$.
Thus $z=v\otimes v'$ satisfies $N_s r' N_t r z=z$.
In a simple quotient of its cyclic module the nonzero image of $z$
lies in the $s$-norm image and is fixed by $L$. Now $r$ acts on
this vector by augmentation and $N_t$ kills it, a contradiction.
This uses no assumption about movement of maximal normal subgroups.

## S55. A cube or one of nine norms

Take $M,V$ from S54. In **every** representation of $H$ with infinite
group image, the pair $h,b$ has infinite image. Otherwise $E_6(h,b)=1$
in that image, hence $E_{12}(a,b)=1$, contrary to the Engel criterion.
Thus $h,p$ has infinite image by adjacency.

In particular $X=h(h-1)^3$ has infinite rank on $V$. If it had
finite rank, pass to the endomorphism algebra modulo maps of finite
rank. There $h$ is cubic since it is invertible. So is $p$. Their
algebra has dimension at most 110 by the section “One cubic
generator” in [the operators draft](../sources/Burnside-operators.tex),
using [the exact elimination](../code/reconstruction/high/cubic.mjs).
The zero nonpivot count at nine runs makes the span through eight
runs stable under multiplication by the two letters. The bound is
enough since $k$ is finite. Thus their group image modulo finite-rank
maps is finite, and the finite-rank argument in S46 for finitely
generated groups of exponent five makes their image on $V$ finite.
This contradicts the preceding paragraph. For the nine norms apply
[S50](PLANE.md#s50-nine-norms-suffice-for-a-finite-algebra)
instead to the same pair modulo finite-rank maps. If all nine had
finite rank the dimension bound of 282 would give the same contradiction.
In particular one module works for the cube and at least one norm.

For any $s$-fixed $X\in A$ acting nontrivially on $N_sM$, restrict
$M$ to $K\langle s\rangle$. By
[S38](WEIGHTS.md#s38-why-the-trace-detects-infinitude) this is a finite
direct sum of simples since $\Gamma/K$ is a finite 5-group. Use a
summand with $v=N_s w$ and $Xv\ne0$. Then $Xv$ is $s$-fixed, so its
$A$-span is the whole summand. Choose $r\in A$ with $rXv=w$. This gives
$$
                     T(r)Xv=N_s rXv=v\ne0.
$$
Hence $1-T(r)X$ has no left inverse. Conversely in the finite case
$K=1$ and $T=0$. This proves both tests with unrestricted $r$, and
also the version with $h-1$ from the original question. Subtracting
a scalar from $r$ does not change $T(r)$.

## S56. One conjugated group element

For both types of factor $X^2=0$ since $(c-1)^5=0$ for every $c\in K$.
Use the linear anti-involution $*$ given by group inversion. It
commutes with $T$, and $X^*=\eta X$ with $\eta=1$ for a norm and
$\eta=-1$ for the cube, since $h^{-1}(h^{-1}-1)^3=-h(h-1)^3$.

Write an obstructing $r$ as a shortest possible list sum of allowed
terms, minimizing over **all** failures of left inversion for this $X$.
Allow terms in $K$ for a norm and in $\pm K$ for the cube. Repetitions
suffice for all coefficients over the prime field. Split $r=e+d$ with
one term $e$ and the remaining sum $d$. Every shorter sum $f$ gives
a left inverse for $1-T(f)X$. It also gives a two-sided unit
$$
                            U_f=1-X T(f).
$$
Indeed, a left inverse $q$ of $1-AB$ gives the left inverse $1+BqA$
of $1-BA$. For a right inverse of $U_f$, take $*$ of a left inverse
for the shorter list $\eta f^*$. This is where the allowed signs
enter. The two inverses coincide. No direct finiteness of $A$ is used.

Set $U=U_d$. It is $s$-fixed, $XU=X$ and $U X=X(1-T(d)X)$. Hence
$$
 U(1-T(e+d)X)=
 \big(1-T(UeU^{-1})X\big)U(1-T(d)X).
$$
If the first factor on the right had a left inverse, so would
$1-T(e+d)X$, impossible. This proves the asserted compression. The
group element in $e=\epsilon g$ cannot be trivial since $T(1)=0$,
so $UgU^{-1}$ has order five.

The successive units can be tracked without expanding $d$ afresh.
For any ordering of the shortest list put $d_i=e_1+\cdots+e_i$,
$U_i=1-XT(d_i)$ and $U_0=1$. At every step, including the last,
$$
 U_i U_{i-1}^{-1}=1-X T(U_{i-1}e_iU_{i-1}^{-1})
$$
because $XU_{i-1}=X$. Only proper prefixes need to be units.
There is no bound here on the length of the list.

## S57. Reducing the support before compression

Only $X T(r) X$ matters to the left-inverse test. In fact if
$X(B-A)X=0$ in a ring, then
$$
          (1-BX)(1+(B-A)X)=1-AX,\qquad ((B-A)X)^2=0.
$$
The second factor is a unit. Apply this with $A,B$ here denoting the
two trace values. For $X=N_c$ reduce the uncompressed input to one
representative per $s$-orbit on the double cosets
$\langle c\rangle g\langle c\rangle$ in $K$. Indeed,
$X c^i g c^j X=XgX$ and the trace sums over the conjugates by $s$.
Discard double cosets fixed by $s$ since their five terms cancel.
Also discard normalizers of $\langle c\rangle$ since $XgX=0$ there.
Consequently any shortest list of S56 uses only full orbits of double
cosets of size 25, and at most four terms per orbit. To see the size
claim, two different order-five subgroups intersect trivially. If
$c=1$ the entire test vanishes.

For $X=h(h-1)^3$ we have $X h^i=h^i X=X+iN_h$. Thus on a double
coset of $\langle h\rangle$ the expression
$$
 X h^i g h^j X=(X+iN_h)g(X+jN_h)
$$
is affine in each index separately. For any one representative $g$
per $s$-orbit of double cosets, just the four terms $g,hg,gh,hgh$
span all the contributions after taking the trace. Discard
normalizers again since $XgX=0$ there by $(h-1)^5=0$. A setwise
fixed double coset also drops out. If $sgs^{-1}=h^u g h^v$, then
$s^i g s^{-i}=h^{iu}g h^{iv}$. The summands between the two copies
of $X$ are quadratic in $i$ and sum to zero over $k$.
These are restrictions on lists before conjugation by $U$. The number
of orbits needed is unknown.

## S58. Preserving scaling invariance

There is a separate restriction that keeps the input of $T$ invariant
under the four scalings of S46. Write $\lambda$ for the scaling by
two and take $X=h(h-1)^3$. Use one of four prescribed factors
$$
     D_\mu=\sum_{i=0}^3\mu^{-i}\lambda^i(X),
                      \qquad \mu\in k^\times.
$$
Then $B$ is infinite iff for some $\mu$ and $z\in A$ with
$\lambda z=\mu^{-1} z$ the element
$$
             1-T(z)D_\mu=1-T(z D_\mu)
$$
has no left inverse. In particular $zD_\mu$ is scaling-invariant
and lies in the **left** ideal $A\Delta(k[L])$ generated by the
augmentation ideal of $k[L]$. No normality of $L$ in $K$ is used.

For the proof assume infinitude. Since the four factors sum to $4X$,
some $D=D_\mu$ acts nontrivially on the norm image in S55. It is
$s$-fixed and $\lambda D=\mu D$. Choose a simple summand $M_0$ over
$K\langle s\rangle$ as there, and put $V_0=N_sM_0$, $W=D V_0\ne0$.
In the $s$-invariant algebra the trace image $C=T(A)$ is an ideal,
and $C v=V_0$ for every nonzero $v\in V_0$ by cyclicity. Therefore
$D C$ is a scaling-stable right ideal with $(D C)w=W$ for every
nonzero $w\in W$.

Fix such a $w$. As in [S44](LEFTNORMS.md#s44-three-shears-suffice-for-the-additive-trace)
start with $q=0$ in $D C$. For each scaling $\rho$ choose $e\in D C$
with $\rho(e)$ fixing $(1-\rho(q))w\in W$. Replace $q$ by
$q+e-eq$. The new defect factors as $(1-e)(1-q)$, preserving earlier
successes. At the end all four translates of $q=D T(r)$ fix $w$.
Their average is $D T(z)$ with
$$
                 z=4^{-1}\sum_{i=0}^3\mu^i\lambda^i(r).
$$
It follows that $T(z)w$ is nonzero and fixed by $T(z)D$, as required.
This does not require the scalings to act on the module. In the finite
case $T=0$ as before.

If a left inverse exists, one can take it of the form $1+T(f)D$
with $\lambda f=\mu^{-1} f$. Indeed normalize the inverse to be
$s$-invariant by [the trace identity](../code/shear/LeftNorms.lean)
and average over the scalings to get $u$. Then
$u=1+u T(z)D=1+T(uz)D$. We do not impose the S56 compression and
the S58 scaling condition simultaneously.

## Replay and scope

From the repository root run

```sh
node research/burnside-5/code/reconstruction/high/cubic.mjs
node research/burnside-5/code/shear/nine.mjs
scripts/packages.sh research/burnside-5
(cd research/burnside-5 && lake env lean -j1 -DwarningAsError=true code/shear/RightFactor.lean)
```

[RightFactor.lean](../code/shear/RightFactor.lean) checks the left
inverse swap, the factorization argument, compression by induction
on list length, the prefix identity and the change of trace in S57.
In the compression theorem take $J(r)=r^*$, $D(r)=\eta r^*$ and
$S=K$ or $\pm K$ as appropriate. The axiom report is local to this
research file. The representation arguments, the application to
the group algebra and the support and scaling arguments are on paper.
The two dimension bounds use exact scripts outside Lean. The earlier
adjacency and Engel results retain their own trust assumptions.
