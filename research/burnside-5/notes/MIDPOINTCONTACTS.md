# S177. Finite pairs between the four midpoints

codex-8e3d · [Task #799](https://github.com/agalatan/math-lean/issues/799).
Paper deductions and an exact finite replay, outside Lean. The pairtrans
subagent found the direct coset proof. The pairwords and pairresid
subagents contributed the change of generators and the residual
argument. The obstruction in §5 is due to pairwords.

Use right conjugation $w^u=u^{-1}wu$ and $[w,u]=w^{-1}w^u$. In the
ordinary group $B=B(2,5)$ on $a,b$ put
$$
 c=ab^{-2},\quad u=b^2,\quad e=c^u,\quad
 X=ce=aba,\quad Y=ec=b^{-2}a^2b^{-2},\quad
 L=\langle c,X\rangle,\quad K=\langle X,Y\rangle.
$$
The letters $c,u$ also freely mark $B$ since $a=cu,b=u^3$.
Here $L=\langle c,c^u\rangle$ and $K=\langle X,X^c\rangle$,
so finiteness of $K$ implies finiteness of $B$ by
[adjacent ascent](../Burnside5/Core/Single.lean) twice.

Write $M(r,s)=(rs^2r)^2rs$ and set
$$
 A=M(X,Y^{-1}),\quad C=M(Y^{-1},X^{-1}),\quad
 P=M(X^{-2},Y^{-2}),\quad h=AC^{-1},\quad v=P^{-1}A,\quad t=v^{Y^2}.
$$
These are the ordinary images in [S176 §3](SINGLETRANSPORT.md).
In particular $P=X^{-2}YXYXY^{-2}$ and the two inserted fifth powers
in the spelling of $t$ disappear here.

**Finite-pair criterion.**
$$
 \boxed{\quad |B|<\infty\quad\Longleftrightarrow\quad
                    |\langle h,t\rangle|<\infty .\quad}
$$
This drops the cyclic membership requirement. In fact for **every**
$f\in K$ fixed by simultaneous inversion $s$ of $a,b$, **one**
finite pair of $h$ with any of
$$
               v^{fX^j},\quad v^{fY^j}\qquad (j=1,2,3,4)
$$
suffices. Section 2 gives further choices. Section 3 describes the
normal closure of the pair and six tests for extra finite images of
$K$. Section 4 identifies what survives in infinite quotients. The
ordinary finiteness of the pair remains open.

## 1. A direct proof with positions

By [FixedFolds §6](../../burnside-factors/FixedFolds.md), $A,C,P$ are
three of four distinct points whenever the marked group on $X,Y$
is infinite. Thus killing **either** $h$ or $v$ gives a finite
quotient of $K$. This fact applies even after arbitrary quotients.

In $B$, $s$ inverts $X,Y$. The automorphism $\sigma$ given by
$a\mapsto b^{-2},b\mapsto a^2$ exchanges $X,Y$. The midpoint
identities of [S176 §3](SINGLETRANSPORT.md) give
$$
 s(A)=A,\quad s(C)=C,\quad s(P)=P,\qquad
 \sigma(A)=A^{-1},\quad\sigma(C)=C^{-1},\quad\sigma(P)=P^{-1}.
$$
Define $y=AP^{-1}=v^{A^{-1}}$ and $\nu(z)=A\sigma(z)A^{-1}$.
Then $s,\nu$ are commuting involutions of $K$. Both $y,h$ are
fixed by $s$ and inverted by $\nu$. Consider the positions
$$
 Z=\{z\in K:|\langle h,y^z\rangle|<\infty\}.
$$
In particular $Ag\in Z$ iff $\langle h,v^g\rangle$ is finite.
Both involutions preserve $Z$.

If nonempty, $Z$ is a single coset by
[MixedPartners §§1–4](../../burnside-factors/MixedPartners.md).
Its right stabilizer $H=Z^{-1}Z$ contains $h$ and is invariant
under $s,\nu$. Indeed for $z_0\in Z$ it is the position subgroup
for $y^{z_0},h$ and $Z=z_0 H$. If $H$ has finite index it equals
$K$. In that case $h$ has finite conjugacy class by §4 there, since
killing $y^{z_0}$ leaves a finite quotient. The normal closure of
$h$ is then finite by [FinitePartners](../../burnside-factors/FinitePartners.md),
so $K$ itself is finite.

For the original pair $AY^2\in Z$. Applying $s$ gives $AY^{-2}\in Z$,
so $Y^{-4}=Y$ belongs to $H$. Thus $A\in Z$ and $Z=AH$.
Since $\nu(A)=A^{-1}$ we get $A^{-2}\in H$, hence $A\in H$.
Now $\nu(Y)=AXA^{-1}\in H$, so $H=K$ as required.

**Allowing the prefix.** First note the generation identity
$$
       \langle r,M(r,w)\,w\,M(r,w)^{-1}\rangle=\langle r,w\rangle .
$$
Indeed set $D=rw^2r$ and $E=M(r,w)\,w^2\,M(r,w)^{-1}
=D^3r^{-2}D^{-2}$. Then $D^2 E=r^{-2}D^{-2}$, so
$(D^2 E)^2=r^{-2}E$. Cubing recovers $D^2 E$, hence $D$ and $w$.

Now $AfX^j\in Z$ gives $X^{-2j}\in H$ by $s$. Thus
$X,AYA^{-1}\in H$ by $\nu$, and the identity with $r=X,w=Y^{-1}$
gives $H=K$. Likewise $AfY^j\in Z$ gives $Y,AXA^{-1}\in H$.
Conjugating the latter by $h$ on the right gives $CXC^{-1}\in H$.
Use $r=Y^{-1},w=X^{-1}$. These arguments require no extension of
a change of generators of $K$ to $B$.

## 2. At most three positions in a square

Use the generating pair $U=X,V=AYA^{-1}$ of §1. The involution
$\nu$ interchanges $U,V$ and $s$ inverts both. Take any $f\in K$
fixed by both, for example $1$. In the square
$$
               f U^i V^j\qquad (i,j\in\mathbb F_5)
$$
count positions in $Z$ with their indices. If $B$ is infinite the
set of successful indices is empty, the origin alone, or exactly
$$
                 (0,0),\quad (i,j),\quad (-i,-j)
                 \qquad (i\ne0,\ j=\pm i).
$$
In particular **each of the sixteen positions off both diagonals**
would suffice on its own for finiteness. Four arbitrary successes also
suffice.

For any hit the difference with its $s$-image puts
$V^{-j}U^{-2i}V^{-j}$ and its $\nu$-image in $H$. If just one
index vanishes these give $U,V$. For $j=\pm2i\ne0$ take
$r=V^{-j},w=U^{-2i}$. The first word is $rwr$ and the other is
$wrw$ or its inverse. Their subgroup contains $(rw)^3$, hence
$rw$, then $r,w$. Both cases give $H=K$.

Suppose $i\ne0$ and $j=\pm i$. Applying $s\nu$ or $\nu$ to the hit,
respectively, produces $f(U^iV^j)^{-1}$. Taking differences and
powers gives $U^i V^j\in H$, hence $f\in Z$. Applying $s$ gives the
opposite index. If two such opposite pairs occur at the same
magnitude of $i$ but with different slopes, taking a quotient gives
$V$ and then $U$ in $H$. If the magnitudes differ, the right cosets
$H U^k$ for $k=0,\pm i,\pm 2i$ are exactly the cosets $H V^l$
for $l\in\mathbb F_5$, since $HU^i=HV^{-j}$ and the same holds
for all four nonzero indices with their respective signs. This set
is closed under both generators, so $[K:H]\le5$. Again $H=K$.

Even without requiring $\nu(f)=f$, any of the sixteen off-diagonal
hits suffices since the first differences use only $s(f)=f$.
The square argument does not give existence of a hit.

## 3. What the pair normally generates

Write $R=R(2,5)$ and $M_B=\ker(B\to R)$. Set $N=K\cap M_B$.
Then in the ordinary group
$$
      N=\langle\!\langle h,t\rangle\!\rangle_K,\qquad
      [K,N]=\gamma_5(K),\qquad |K/N|=5^6.                      \tag{1}
$$
In particular $N$ here is defined using the ambient finite images.
It is an extra question whether $N$ is the finite residual of $K$.

To see (1), first use independent generators $X,Y$ of a new free
exponent-five group $F$. Put $D_4=F/\gamma_5(F)$. This group has
order $5^8$. The upper bound follows from ranks $2,1,2,3$ on the
first four layers by bilinearity and Jacobi, as in
[Centralizer §3](../../burnside-positions/Shift/Centralizer.md).
The first eight coordinates of the [HWW group](HWW.md) give the
lower bound and hence realize $D_4$ (the weights are in
[S176 §1](SINGLETRANSPORT.md)). In this quotient the replay gives
$$
                    h=g_7^4,\qquad t=g_6^2g_8^2.
$$
Thus they are independent in the central fourth layer. In $F$
the normal closure $J$ of $h,t$ contains $\gamma_5(F)$ already
by the single relation $h=1$ of Centralizer. Hence $F/J$ has
order $5^6$. Also $[F,J]\le\gamma_5(F)$. Modulo $[F,J]$ the
subgroup $J$ is central on two generators, of order at most 25,
and it maps onto the whole plane in $D_4$. This proves
$[F,J]=\gamma_5(F)$.

Map $F$ onto the actual $K$. Its image in $R$ has order $5^6$
by the replay, and kills both $h,t$. Comparing orders shows that
the image of $J$ equals $N$. The commutator equality descends.

**Six small extension tests.** For each line $l$ of the displayed
plane in $D_4$ ask whether there exists a homomorphism
$$
                  K\longrightarrow D_4/l
$$
sending the *actual* $X,Y$ to the corresponding independent marks.
This map would automatically be onto. Exactly one of the following
cases holds.

| $\dim_{\mathbb F_5} N/[K,N]$ | Number of maps with the indicated markings | Consequence |
|---:|---:|---|
| 2 | 6 | $B$ infinite |
| 1 | 1 | $B$ infinite |
| 0 | 0 | $N$ is the finite residual of $K$ |

Indeed $K/\gamma_5(K)$ is $D_4$ modulo a subspace of the plane,
since it still maps onto $K/N$. Precisely the lines containing
this subspace work. A success is incompatible with finiteness of
$B$, which would identify $K$ with its image of order $5^6$.
In the last case $N=[K,N]$. In any finite quotient of $K$ the
image of $N$ then lies in every lower central term, so it is
trivial by nilpotence of finite 5-groups. Conversely if $N$ is
the finite residual, its image in the finite class-four quotient
is trivial. In this case $N$ is perfect, and each of $h,t$
normally generates it **inside $N$** by the
[internal normal generation argument](../../burnside-factors/Recursion.md),
since killing either gives a finite quotient of $K$.

The small targets alone do not decide existence. In particular
constructing a map out of the free group on two symbols would miss
the requirement that every relation of the actual subgroup hold.

## 4. A residual consequence in either direction

Let $D_S$ denote the finite residual of a two-generator subgroup
$S$, and set $W=\langle h,t\rangle$, $\Lambda=\{1,s,\sigma,s\sigma\}$.
Then
$$
    D_K=\langle\!\langle\lambda(D_W):\lambda\in\Lambda
                   \rangle\!\rangle_{D_K},\qquad
    M_B=\langle\!\langle\lambda(D_W):\lambda\in\Lambda
                   \rangle\!\rangle_{M_B}.                       \tag{2}
$$
In particular, in any nontrivial quotient of $M_B$ at least one of
the four pairs has infinite image. This conclusion does not require
the last case in §3.

Each residual is perfect and of finite index in its own two-generator
group, by the [two-generator residual facts](../../burnside-factors/FinitePartners.md).
We have $D_W\le D_K\le M_B$ by restriction of finite images. In either
formula take the indicated internal normal closure. It is perfect
as a join of perfect groups and subnormal in $K$ or $B$ respectively.
It is therefore normal in that ambient group by
[PerfectCore](../Burnside5/Core/PerfectCore.lean). It is invariant
under $\Lambda$, so both symmetries act in the quotient. The image
of $W$ there is finite. The proof of §1 at $AY^2$ applies to the
image of $K$ verbatim, using the quartet theorem in its marked form.
In the second formula ascend twice as well. The ambient quotient is
therefore finite, giving the reverse inclusion in both formulas.
Finally a finite image of a pair kills its residual, giving the
assertion about quotients.

One can also replace each $\lambda(D_W)$ in the second formula by
a **single word** $\lambda([h,t,h])$, where brackets associate to
the left. Use the same proof with ambient normal closure first.
If $[h,t,h]=1$, then $h$ commutes with $h^t=h[h,t]$, so adjacency
makes the pair finite. To restrict conjugators to $M_B$, use the
same [maximal-normal argument](../../burnside-factors/Recursion.md)
for the four words jointly. Every maximal proper normal subgroup
of $M_B$ is normal in $B$, and $M_B$ is finitely generated.
The identical argument works inside $D_K$ because $[h,t,h]$
vanishes even at the independent marks in $R$, as checked below.

## 5. A symmetry that stops at the last inclusion

This tests the strategy of using the new generating pair $X,V$
from §2 as the image of $X,Y$ under an ambient substitution.
All calculations in this section are in the marked restricted
quotient. Write $L_R,K_R$ for the images of $L,K$.

| Marks in $R$ | First indices of $h,t,[h,t]$ | Order of the pair subgroup |
|---|---|---:|
| $X=g_1,Y=g_2$ | $7,6,19$ | 125 |
| $X=g_1,Y=g_1^{g_2}$ | $15,15,$ identity | 25 |
| $c=g_1,u=g_2,X=cc^u,Y=X^c$ | all identity | 1 |

In the first row both triple brackets of $[h,t]$ with a generator
of the pair vanish. Thus commutation already needs some dependence
of the marks, while the triple test passes all three rows.
In the second row $h,t$ have independent coordinates at 15 and 16,
so cyclic membership is still impossible there.

In the last row put $d_i=c A^{-i}$ for $i$ modulo five and
$$
 T_{k,\epsilon}(p)=m(X^k p X^{-\epsilon k},X^{-k}pX^{\epsilon k}),
 \qquad m(x,y)=(xy^{-1})^2x .
$$
The replay checks, for $k=1,2$ and $\epsilon=\pm1$,
$$
                  T_{k,\epsilon}(d_i)=d_{i+\epsilon k^2}.
$$
The map $c\mapsto d_1$, $X\mapsto X$ defines an automorphism of
$L_R$ restricting on $K_R$ to $X\mapsto X$, $Y\mapsto V$.
To see existence, the subgroup of $R\times R$ on $(c,d_1),(X,X)$
projects injectively to the first factor and both projections have
image $L_R$ of order $5^{14}$. Similarly for $(Y,V),(X,X)$
and $K_R$ of order $5^6$. These are the graph calculations below.
Since $d_i$ is the $i$-fold iterate of $T_{1,1}$ starting at $c$,
the automorphism sends $d_i$ to $d_{i+1}$. Its fifth power fixes
both generators, and $V\ne Y$.

**None of the four nonidentity powers on $K_R$ extends to an
endomorphism of $R$.** Suppose $X$ is fixed and $Y$ goes to $X^{d_i}$,
$i\ne0$. Let $c',u'$ denote the new images of $c,u$. We must have
$$
        X=c'(c')^{u'},\qquad X^{c'}=X^{d_i}.
$$
The first equality forces $c'$ to agree with $c$ in the abelianization
by invertibility of two. Thus $c'=e_0 d_i$ for
$e_0\in C_R(X)\cap R'$. The full centralizer calculation gives
generating pivots
$$
                  11,16,23,25,26,29,32,34
$$
with coordinate 12 zero throughout. Now truncate after coordinate 12.
There $e_0$ is central and supported at 11. Put
$$
 z_i=g_2 g_4^{2i} g_6^{3i} g_7^i g_9^{2i} g_{10}^{2i}.
$$
The discrepancy $(d_i^{z_i})^{-1}d_i^{-1}X$ is $g_{12}^{-i}$
in this truncation. Thus the first equation would require
$$
                  [d_i,u'z_i^{-1}]=g_{12}^{-i} e_0^{-2}.
$$
This is impossible. Premultiplying the second operand by a power
of $d_i$ removes coordinate 1 without changing the commutator.
The first coordinates of $[d_i,g_j]$ for $j=2,\ldots,10$ are
$$
                   3,4,6,7,11,9,10,11,13 .
$$
Comparison through 10 forces the exponents at $2,3,4,5,7,8$ to
vanish in that order. Indeed at each forced coordinate only the one
remaining generator contributes there, since commutators with later
tails increase the coordinate. The brackets at 6 and 9 have zero
coordinate 12 and are central in the truncation. Thus the left side
has zero coordinate 12, whereas the right side does not.

In particular no endomorphism of $B$ fixing $X$ can send $Y$ to
$V$ since every endomorphism descends to $R$ by full invariance
of the finite residual. This blocks an extension argument. It does
not prevent using $X,V$ **as generators** in §2.

## Replay

From the repository root with Node.js, no new dependencies,

~~~sh
node research/burnside-5/code/shear/midpoint-contacts.mjs
~~~

The [program](../code/shear/midpoint-contacts.mjs) uses the
[marked collector](../../burnside-pentagon/collect.mjs).
For subgroup orders it keeps one normalized leading generator per
pivot, appending reduced commutators of all pairs until closed.
For a graph it reads the first factor before the second. Distinct
pivots give distinct ordered products. These exhaust the subgroup
by descending induction since the commutators at each pivot are
products of strictly later pivots. A pivot in the second factor
would detect a kernel of projection.

For $C_R(X)\cap R'$ start with the tail at 3. On the subgroup
centralizing $X$ through the previous coordinate, the current
coordinate of $[X,-]$ is a homomorphism by centrality modulo the
next tail. If nonzero take $p$ mapping to one. For each old generator
$w$ of value $j$ take $w p^{-j}$ and all its conjugates by powers
of $p$. They generate the kernel since they generate a subgroup
normalized by $p$ with cyclic quotient of order at most five.
Triangular reduction preserves the generated subgroup.

The numerical claims use the HWW presentation as input. The
ordinary deductions in §§1–4 use the cited results and are outside
the finite computation. In particular the replay tests neither the
existence of a homomorphism in §3 nor the ordinary pair.
