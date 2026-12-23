# A first loss kills at least four fifths of the old space

Use [Four](Four.md), with $J_n=\langle Q_n,H\rangle$,
$L_n=\langle H^5,H^j Q_n H^{-j}:0\le j<5\rangle$,
$V(L)=H_1(L;\mathbb F_2)/(1+s)$ and $V_n=V(L_n)$.
Here $s$ inverts the two marks, $T$ is conjugation by $H$ and $n\ge11$.
All statements below are on paper.

Suppose the single comparison has rank four at $n$. Then for **every**
finite $m\ge n$ a sufficient condition for rank four at $m$ is
$$
      5\,\operatorname{rank}(V_n\longrightarrow V_m)>\dim V_n .
$$
No prescribed label has to extend. Arbitrarily many old classes may
be lost. In particular this strict inequality on every successive
transition starting from a verified rank-four stage would prove infinitude.
Section 4 replaces the right-hand comparison by the exact transition
on the base. No uniform strict inequality has been established.

## 1. The five-sheeted cover

For any of these subgroups $L$ write $r(L)$ for its free rank and
$f(L)$ for the number of fixed points of $s$ on $L\backslash D$.
Use only finite radii. Each $Q_n$ has finitely many displayed generators,
hence so do $L_n,J_n$. They are contained in $J=\ker\pi$
for the projection $\pi:D\to R$ since $\pi(H)=1$. No membership of
$H$ in $D^5$ is assumed. The kernel $J$ acts freely on the incidence
tree because $\pi$ is injective on each cyclic factor, hence also
on its conjugates. Thus all these groups
are free of finite rank, even if the associated coset graphs are infinite.
The [fixed-point theorem](../burnside-factors/FixedFolds.md#1-recovering-a-set-of-cosets-from-integral-cycles)
applies here as in [Matrix §2](Matrix.md). Its proof uses only a
free action on the incidence tree and stability under $s$. Both
hold for our subgroups of $J$. Thus it gives
$$
                  2\dim V(L)=r(L)+f(L)-1 .
$$
Indeed, on integral homology the Tate quotient of the invariant part
is zero and that of the anti-invariant part has binary dimension
$f(L)-1$. In particular $f(L)$ is finite as well, since these are
subquotients of a finite-rank free abelian group. Reducing the integral
two-periodic complex modulo two gives binary homology of dimension
$f(L)-1$ at either parity by the long exact sequence for multiplication
by two, since both integral Tate quotients are killed by two.
Equivalently the square-zero endomorphism $1+s$ on a space of dimension
$r(L)$ has kernel modulo image of dimension $f(L)-1$.
This gives the formula.

At the old stage $[J_n:L_n]=5$ and
$r(L_n)=5r(J_n)-4$ by Nielsen–Schreier. Further
$f(L_n)=5f(J_n)$. Indeed $s$ acts trivially on $J_n/L_n$.
On a fiber of a fixed point it commutes with the regular cyclic
shift and has order dividing two, hence fixes all five points.
It follows that
$$
                    \dim V_n=5\dim V(J_n).
$$

On mod-two homology the projection and transfer of the cover commute
with $s$, so induce maps between the two spaces modulo norms.
Projection after transfer is multiplication by five, the identity.
Transfer after projection is $E=1+T+\cdots+T^4$. These identities
also follow by summing all lifts of each edge in the incidence graph.
The projector $E$ has image the $T$-fixed space and kernel
$(T-1)V_n$. Thus the fixed space has dimension $\dim V_n/5$.

If the rank drops at $m$, then $H\in L_m$ and $T$ acts trivially on
$V_m$. The transition therefore kills $(T-1)V_n$, a space of
dimension $4\dim V_n/5$, proving the criterion.
Even more directly, the transition factors through $V(J_n)$ since
$J_n\le L_m$ upon such a loss.

A parallel test uses ordinary homology without reflection. At a loss
the transition factors through the free group $J_n$, so over any
field its rank is at most $r(J_n)=(r(L_n)+4)/5$.

## 2. A concrete finite subspace

Choose one palindrome fifth per nonidentity restricted midpoint image
seen by the stage and include the identity when counting these images.
Let their number including the identity be $b$. Choose $\alpha$ for
the distinguished image $g$, and add $\beta$ as an extra fifth.
Take all five translates of this list by $T$.

The old span has dimension $5b-1$. Indeed the five base points
$L_n H^j$ and the five lifts $L_n H^j\mu$ for each chosen midpoint
$\mu$ form $5b$ distinct fixed points. In the fixed-point theorem
each translated fifth represents an edge from a base point to the
corresponding lift. The extra five edges for $C$ join the base at
$j$ to the lift of $A$ at $j-1$ since $HC=A$. The graph is connected,
so its edge span is the augmentation kernel on all $5b$ vertices.
At a later rank-four stage the same proof gives the same dimension.
At a rank-zero stage only $b$ distinct points survive, one per
restricted image, and the rank is $b-1$. In particular the loss
on this explicit list alone is $4b$.

The marked counts at eleven in [Fixed folds](../burnside-factors/FixedFolds.md)
give $b=4865$, so this is already a loss of 19460 dimensions.
With the [diameter bound](Diameter.md) every fixed point of $s$ on
$R$ is a midpoint by radius 1315. Choose a representative $t$ of
length at most 658. Then $t s(t)^{-1}$ has length at most 1315
and its midpoint $(t s(t)^{-1})^2t$ has the required image.

The HWW weights give sixteen even-weight coordinates. On each lower
central layer $s$ acts by the parity sign of the weight. Fixed
points lift through successive layers. If $x$ is fixed modulo the
next central layer, write $s(x)=x z$. Then $s(z)=z^{-1}$ and $x z^3$
is fixed in this quotient since $z^5=1$. The number of choices
multiplies by the size of the fixed part of the central layer.
Consequently $b=5^{16}$ by that radius, and the simultaneous loss
would be at least $610351562500$.

## 3. Upper bounds on loss

Let $a$ be the number of images in $J_m\backslash D$ of the fixed
points of $J_n\backslash D$. Write $e=[J_m:L_m]$, so $e=1$ or $5$.
Then exactly $ea$ of the $5 f(J_n)$ old fixed points have distinct
images at $L_m$. Indeed each point contributes a full fiber, since
its five lifts at $n$ are translates by the powers of $H$, which
still act transitively on the fiber at $m$. Therefore the kernel
dimension on the fixed-point augmentation spaces alone is
$$
      5 f(J_n)-ea=5(f(J_n)-a)+(5-e)a.
$$
This bounds the loss above by $5 f(J_n)-b$ without information on
the later rank, because distinct restricted images stay apart.
The fixed-point dimension loss is a lower bound for loss on $V_n$.
In the other direction, the loss on $V_n$ is at most the fixed-point
loss **plus** the kernel dimension on the ordinary binary norm images.
Indeed $[x]\mapsto(1+s)x$ gives an exact sequence from the fixed-point
augmentation space into $V(L)$ and onto $(1+s)H_1(L;\mathbb F_2)$.
The kernel identification is the same reduction modulo two used
in §1. Apply the sequence at both stages and take kernels.

Here is a separate upper bound that applies to all of $V_n$.
In the incidence graph over $R$ write $B_r$ for the points at syllable
distance at most $r$ from the identity. Take $r\ge1$ with $2r\le n$.
Let $c_r$ count the centers meeting $B_{r-1}$, and $f_r$ the points
in $B_r$ fixed by $s$. Then
$$
 \dim\ker(V_n\to V_m)
       \ \le\ \dim V_n-\frac{4c_r-|B_r|+f_r}{2}.
$$

To see this take the subgraph $Y_r$ consisting of those $c_r$ centers
and all their incidences. Its points are exactly $B_r$.
It is connected and $s$-stable, with $5c_r$ edges and $|B_r|+c_r$
vertices. Each fixed center has its unique fixed neighbor in this
subgraph since it contains the whole star of each center.
Thus the fixed-edge components correspond to the $f_r$ fixed points.
The proof of §1 using graph cycles applies here because after contraction
of the fixed edges all other edges occur in free pairs. The resulting
binary cycles modulo norms have dimension $(4c_r-|B_r|+f_r)/2$.

These cycles modulo norms inject into $V(J)$. Indeed ordinary cycles
inject by inclusion of subgraphs. A class that becomes a norm after
inclusion must be represented by an $s$-invariant binary cycle since
$(1+s)^2=0$. On invariant cycles modulo norms the inclusion is
injective by the fixed-point identification since distinct fixed points
of the subgraph remain distinct in the whole graph. This proves
injectivity on the full spaces modulo norms.

A shortest path tree in $Y_r$ has point distances at most $2r$
and center distances at most $2r-1$ in edges. Thus every non-tree
basis loop is represented by a word $q$ of at most $2r$ syllables.
It lies in $J$, and although it need not lie in $L_n$, its fifth does.
In binary homology of $J$, $[q^5]=5[q]=[q]$. Hence $V_n\to V(J)$
hits the entire embedded space from $Y_r$. This map factors through
$V_m$, giving the upper bound.

In particular, at every $n\ge1317$ the full group $J$ has a generating
list of syllable lengths at most $n$ by [Diameter §3](Diameter.md),
so the same fifth-power argument makes $V_n\to V(J)$ surjective.
The graph over $R$ has $|R|$ points and $2|R|/5$ centers. Thus at
all those stages
$$
       \operatorname{rank}(V_n\to V_m)
           \ \ge\ \dim V(J)=\frac{3\cdot 5^{33}+5^{16}}2 .
$$
This is a fixed finite lower bound on the surviving dimension. It does
not prove the strict relative inequality of §1.

## 4. An exact comparison with the base transition

There is a sharper test when the base also loses classes. Assume the
marked rank is four at $n$ and put
$$
   i:V(L_n)\to V(L_m),\qquad j:V(J_n)\to V(J_m).
$$
Then the marked rank at $m$ is four **if and only if**
$$
               \operatorname{rank}i>\operatorname{rank}j .
$$
More precisely, take $b$ as in §2 and take $c$ elements of $D'$
with distinct restricted images and $2\ell(x)+1\le n$ as in
[Short orbits](ShortOrbits.md). The difference of ranks is either
zero at a loss or at least $4b+16c$ upon survival.

To prove this, project the image of $i$ to $V(J_m)$. Its projected
image is exactly the image of $j$, by commutativity of the square and
surjectivity of the old projection by transfer. At a loss $J_m=L_m$,
so the difference is zero. Otherwise the projection is injective
on the $T$-fixed part of the image of $i$, since transfer after
projection is the projector $E$. It kills the moving part
$(T-1)\operatorname{im} i$. Thus the difference is the dimension
of that moving part.

The augmentation kernel of §2 on $5b$ points contributes $4b$ to
the moving part. Each of its $b$ regular five-point fibers contributes
the even sums on that fiber. The four short roots at each of the $c$
positions contribute another $16c$, by the four copies of the regular
module at each position. To **add** the two bounds one must check
independence. The augmentation classes have invariant representatives
in ordinary binary homology, hence vanish under the map
$[v]\mapsto(1+s)v$ of §3. Every coordinate used in the triangular
proof for the short roots is a single incidence count applied to
$(1+s)v$. Thus that map is injective on the short-root subspace.
The two contributions have zero intersection, as claimed.

For the induction it would suffice to prove the strict inequality
between successive stages starting at 22, without fixing any labels.
