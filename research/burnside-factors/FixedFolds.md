# Fixed cosets under simultaneous inversion

codex-2127 · [Task #719](https://github.com/agalatan/math-lean/issues/719).
**P and C, author only**, outside Lean. The uniform_power and fixed_theory
subagents contributed the integral argument and paths. The merge_check
subagent found the short reductions and the exceptional marking.
The finite projection uses the marked HWW presentation as in
[Persistence](Persistence.md). The based folds and fifth-power
certificates are independent of its validity.

In $D=C_5*C_5$ on $a,b$, let $s$ invert both marks, $N=D^5$,
$B=D/N$ and $R=R(2,5)$. Use the [syllable filtration](Syllables.md)
$$
 Q_n=\langle r^5:\ell_D(r)\le n\rangle,\qquad \bigcup_n Q_n=N.
$$
Length includes conjugators. We count the points of $Q_n\backslash D$
fixed by $s$ and follow them to the ordinary group.

* At nine there are **1249** fixed points, still distinct at eleven.
  Exactly **1185** remain distinct at fifteen and forever. The 64
  mergers take place even though $(Q_9)_{\rm ab}\to N_{\rm ab}$ is
  split injective over the integers.
* At eleven there are **5313** fixed points. Of the 448 excess over
  their distinct images in $R$, **432** disappear by radius 43.
  The number of distinct images in $B$ is either **4865 or 4881**.
  The difference is one orbit of sixteen pairs. We give the remaining
  equation and a second one whose joint truth characterizes finiteness.
  Together with the cross comparisons these give a fixed list of 48
  binary classes whose eventual rank is zero or exactly 48 (§6).
* For every stable subgroup the test below detects actual equality of
  fixed cosets by a binary computation on cycles. There is no bound here
  on when a merger must happen. Infinitude and $J_2$ remain **open**.

## 1. Recovering a set of cosets from integral cycles

Let $H\le N$ be $s$-stable. Write $A(H)=H_{\rm ab}$ over the integers,
$F_H=\operatorname{Fix}_s(H\backslash D)$, and for an integral module
with involution write
$$
 T^-A=\ker(1+s)/(1-s)A,\qquad
 T^+A=\ker(1-s)/(1+s)A .
$$
These are killed by two. With finite supports even for an infinite graph,
there are natural identifications
$$
 T^+A(H)=0,\qquad
 T^-A(H)\simeq\ker\big(\mathbb F_2[F_H]\xrightarrow{\ \sum\ }\mathbb F_2\big).
 \tag{1}
$$
The vector $Ht-H$ corresponds to the class of $t s(t)^{-1}$.

Use the incidence graph with point vertices $H\backslash D$, centers
for the orbits of each cyclic factor, and an edge from each point to
each of its two centers. This is the quotient of the subdivided
free-product tree by $H$. The action on the tree is free since $H$
misses every conjugate of each cyclic factor by abelianization modulo
five. Hence the integral cycles are $A(H)$, with the indicated action
of $s$ since the basepoint is fixed. Each fixed center has exactly one
fixed neighbor, by inversion on a cycle of odd length. Contract all
fixed edges. Their components are stars at fixed points, so this
preserves the cycles, leaves fixed vertices indexed by $F_H$, and
all remaining edges are in free pairs. Use inherited orientations.

Let $E$ be the resulting integral edge module, $P$ the augmentation
kernel on vertices. We have
$$
               0\longrightarrow A(H)\longrightarrow E
                    \xrightarrow{\partial}P\longrightarrow0.
$$
Indeed the graph is connected. Both groups $T^\pm E$ vanish by
pairing edges. A basis of $P$ consists of vertices other than the
base minus the base. Thus $T^-P=0$ and $T^+P$ is binary on the
nonbase fixed points. The connecting maps $T^\pm P\to T^\mp A(H)$
are isomorphisms. Explicitly, lift an invariant element to $c\in E$
and take $(1-s)c$, interchanging signs for an anti-invariant element.
Changing lifts or adding a norm changes nothing in the quotient.
Surjectivity follows by writing any anti-invariant cycle as $(1-s)c$
in $E$. If this is $(1-s)d$ for a cycle $d$, then $c-d$ is a norm
in $E$, so its boundary is a norm in $P$. The other sign works
identically. A path for $t$ gives the stated loop. Under inclusion
$H\le H'$ this description sends $Ht-H$ to $H't-H'$, proving
naturality even when a pair of edges becomes fixed.

For $Ht\in F_H$ there is consequently an exact test
$$
 t\in H\quad\Longleftrightarrow\quad
 [t s(t)^{-1}]\bmod 2\ \in (1+s)(A(H)/2A(H)).                 \tag{2}
$$
Indeed if the integral anti-cycle is $(1-s)d+2u$ then $u$ is
anti-invariant by torsion-freeness and $2u=(1-s)u$. For two fixed
cosets use the difference of the two loop classes.

For example, write $\bar t=s(t)^{-1}$ for reversal,
$r=t\bar t$ and $\mu(t)=r^2t$. Then in $D$
$$
                       \mu(t)s(\mu(t))^{-1}=r^5 .
$$
Every nonempty reduced palindrome has this form $r$, by halving
its central exponent modulo five. For the half-word $p$ of
[FixedResidual §1](FixedResidual.md), $\ell_D(p)=18$ and the
loop has root length 35. At **any** $n\ge35$, membership of
$[(p\bar p)^5]$ in the binary norm image of $A(Q_n)$ implies
$\mu(p)\in Q_n$, hence finiteness by that note. If $B$ is finite
such membership holds eventually. The norm image is spanned by
$[q^5]+[s(q)^5]$ for the very roots defining the subgroup. No
normal closure may be inserted at a finite stage.

## 2. What the relation kernel counts

Adjoin to $H$ fifths of a list of nonidentity roots stable under
$s$ up to inversion, using one orientation per inverse pair. Call
the result $H'$. Use
$$
 0\longrightarrow K\longrightarrow U=A(H)\oplus L
       \longrightarrow A(H')\longrightarrow0
$$
where $L$ is free abelian on the list, a root indexing the class
of its fifth. Inversion is a change of sign. The map is surjective
by generation. Paired indices give regular modules after a choice of
signs. An unpaired index gives a sign module, exactly for a palindrome,
since $s$ fixes no nonidentity word in $D$. Thus $T^+U=0$. There is
an exact sequence
$$
 0\longrightarrow T^- K\longrightarrow T^- U
 \longrightarrow T^- A(H')\longrightarrow T^+K\longrightarrow0 . \tag{3}
$$
This is the kernel and cokernel sequence for the two-periodic
complex alternating $1+s$ and $1-s$, using (1) at both ends.
The connecting map lifts an anti-cycle to $U$ and takes its norm in $K$.

By (1), the middle map sends each old point minus the base to its
image and each new sign index $r=t\bar t$ to $H'\mu(t)-H'$.
Thus $T^-K$ counts independent identifications among those symbols,
including images at the base. $T^+K$ counts exactly the fixed
points missed by all those images, with no contribution from
points that merely have several names.

## 3. The first discrepancies

Here are the exact counts from [FixedFolds.cpp](FixedFolds.cpp).
A mark means a coset of $\mu(t)$ with $2\ell_D(t)-1\le n$, including
the base. The last column counts images of the marks only.

| $n$ | rank of $Q_n$ | fixed points | marks | images in $R$ |
|---:|---:|---:|---:|---:|
| 1 | 0 | 1 | 1 | 1 |
| 2 | 16 | 1 | 1 | 1 |
| 3 | 64 | 17 | 17 | 17 |
| 4 | 304 | 17 | 17 | 17 |
| 5 | 1216 | 65 | 65 | 65 |
| 6 | 5296 | 65 | 65 | 65 |
| 7 | 21184 | 305 | 305 | 305 |
| 8 | 86400 | 305 | 305 | 305 |
| 9 | 345424 | 1249 | 1249 | 1185 |
| 10 | 1393296 | 1249 | 1249 | 1185 |
| 11 | 5569312 | 5313 | 5233 | 4865 |

We use [OrbitFold.hpp](OrbitFold.hpp) as in [Eleven](Eleven.md).
Each reduced root is taken up to inverse, whose fifth traverses
the same loop backwards. In even lengths choose the orientation
beginning in $a$. Trace each fifth, supplying missing cycles and
identifying the endpoints and all forced translates. Every identification
holds in the true coset action. Conversely complete all missing
incidences by attaching fresh trees of five-cycles. This defines a
$D$-action in which every prescribed fifth fixes the base. Thus paths
in the traced graph agree exactly when their cosets agree.

Reflect slots $k\mapsto e-k$ modulo five at each center, determining
the mate center and offset $e$ by propagation from the base. The
checker verifies consistency at every link, including the absence of
a link, and coverage of all live centers. This realizes $s$ by
uniqueness on paths. Count a fixed slot once, correcting for links
where two fixed slots represent the same point. No new fixed points
are gained in the completion. A missing orbit at a fixed point adds
four points interchanged in pairs. A missing orbit at a moved point
is paired with a different tree. Induct on distance.

The checker follows **all** old marks into the next stage and checks
injectivity through eleven. In (3) at $10\to11$ the full length-eleven
list has $4^{11}$ entries and $4^6$ sign indices, by choosing the
first color and then dividing by two for inversion. Hence
$$
 \operatorname{rank} K=1393296+4^{11}-5569312=18288,\qquad
 \dim T^-K=1248+4096-5232=112,\quad \dim T^+K=80 .
$$
Here 112 counts redundancy involving new names. No two old points
merge in this step, despite the [352 lost integral classes](Eleven.md).

## 4. Which discrepancies disappear?

Write digits for alternating exponents modulo five starting at $a$,
and use a bold $b$ to start at $b$. For example $112$ denotes $aba^2$.
The 80 unmarked fixed points at eleven are exhausted by the following
five paths $q$ under independent unit powers and exchange of marks.
The checker walks the paths, verifies fixedness and obtains sixteen
distinct points per row, all disjoint from one another and the marks.
The last column gives the ordered roots of a product equal in $D$ to
$q\mu(t)^{-1}$.

| $q$ | $t$ | roots |
|---|---|---|
| 114121243434 | 112 | 114121241434144 |
| 1111214434341 | 113 | 111121444434444 |
| 1131211434342 | 114 | 113121142434244 |
| 112334323431 | 1122 | 11233432322122344, 112331344 |
| 112234313433 | 1124 | 11223431332123344, 112232344 |

Thus every extra point agrees with an earlier mark by $Q_{17}$.
All the symmetries commute with $s$ and preserve each $Q_n$.

For the marks, group the distinct cosets by all 34 coordinates
in the [HWW collector](../burnside-infinity/positive/Checks/HWW.hpp).
[FixedMergers.py](FixedMergers.py) processes every nonsingleton
fiber emitted by the fold. Use a star of comparisons from the
first point of each fiber.

* At nine there are 64 fibers of size two. Every difference is a
  product of at most seven based fifths of root length at most 15 in
  $D$. Distinct images in $R$ cannot merge. This proves the claimed
  exact count from fifteen on for these old points.
* At eleven there are 176 pairs and 16 fibers of size thirteen,
  giving $176+16\cdot12=368$ comparisons. Of these, 352 have products
  of at most seven based fifths of root length at most 43. The
  remaining sixteen are size-two fibers, exactly the orbit of
  $t=111232$, $u=\mathbf b232444$, up to independent replacement of
  either half by its $s$-image. The latter leaves the marked coset
  unchanged since it is fixed. The orbit therefore merges all at
  once or stays distinct. This proves the claimed dichotomy for the images in $B$, including the unmarked points.

To find products, the script cyclically reduces the difference
$\mu(t)\mu(u)^{-1}$ and tries deleting a fifth from a rotation,
retaining moves that do not increase cyclic length. It keeps the
conjugator, allowing factors at either end. Every successful product
is checked afresh by normal forms. The bounds above count factors
in $D$. The checker also lifts each product to the free group.
It reads the difference between target and proposed product,
replacing a run of three identical signed generators by two inverse
letters and recording the corresponding conjugate fifth power.
The correction list followed by the proposed product is checked by
ordinary free cancellation against the lifted target. There is no
completeness claim about this search.

One consequence concerns [Persistence](Persistence.md). The map
$A(Q_9)\to A(N)$ cannot have an $s$-equivariant retraction, even
though it has an integral one. Its map on $T^-$ has kernel of
dimension exactly 64 by (1). Equivalently, writing
$C=A(N)/A(Q_9)$, the same exact sequence of complexes gives
$T^+C\simeq\mathbb F_2^{64}$. All 64 classes are already accounted
for by the mergers at fifteen.

## 5. The outstanding equation and its square companion

Set $C=ab^{-2}$, $D_1=b^{-2}a$, $X=CD_1=aba$ and
$Y=D_1 C=b^{-2}a^2b^{-2}$. For $k=1,2$ put
$$
 t_k=X^kY^{-k},\qquad u_k=Y^{-k}X^{-k}.
$$
The first pair is precisely §4's exception. Since $X,Y$ are
palindromes, collecting adjacent powers gives
$$
 \mu(t_k)\mu(u_k)^{-1}=W(X^k,Y^k),\qquad
 W(A,B)=A B^{-2} A^2 B^{-2} A^2 B^{-1} A B^2 A^2 B^2 A^2 B .
$$
This uses the signed spelling, even in $D$. On order-five inputs the
digits of $W$ are $132324122221$. It is a conjugate by $A$ of
$rh r^{-1}h^{-1}$ where $r=B^{-2}A^2B^{-2}A^{-2}$ and
$h=A^{-1}B^{-1}A^{-2}B^{-2}A^{-2}$, checked in the free product
on $A,B$. The half lengths are 6 and 10 respectively, so their
palindromic roots have lengths 11 and 19.

**Joint test.** $B$ is finite iff both $W(X,Y)$ and $W(X^2,Y^2)$
are one in $B$. In particular it is enough for infinitude that either
pair of fixed cosets stay apart at unbounded radii. By (2) these
are two explicit differences of binary classes of palindromic fifths.

If $B$ is finite it is $R$, where the checker evaluates both to one.
Conversely the automorphism interchanging $a$ and $b^{-2}$ interchanges
$C,D_1$ and hence $X,Y$. So both equations also hold with the inputs
interchanged. We use **one** forced enumeration from the
[Shift calculation](../burnside-positions/Shift/README.md), with
[certificate](../burnside-positions/Shift/cert-1.tsv)

~~~text
111132141433222214232311 N 0 0 3465451 15625
~~~

Indeed doubling the digits of $W$ and minimizing under cyclic rotation
and inversion gives $111132141433$. The second list doubles this
first list. Use the pair $X^3,Y^3$ since $2\cdot3=1$ modulo five.
Thus the two lists and their swaps hold, including for rotations
through an odd number of syllables. Mode zero of the scanner adds
only generator fifths and two-syllable fifths. Starting from the
coset of the first cyclic factor it introduces names for reachable
cosets, forces the last edge of a relation from the other edges
and identifies names by functionality. These operations preserve
the map from names to true cosets. Closure therefore bounds the
index by 15625, proving $\langle X,Y\rangle$ finite.

Use right conjugation $v^g=g^{-1}vg$. Since $Y=X^C$,
[adjacency](../burnside-5/Burnside5/Core/Single.lean) gives finiteness of
$\langle X,C\rangle=\langle C,D_1\rangle$. Since $D_1=C^{b^2}$,
apply adjacency again to get $\langle C,b^2\rangle=B$ finite.

The first test alone can also be expressed as a law. In $B$ any
conjugate pair $c,d=c^g$ occurs as the images of $C,D_1$ by sending
$b$ to $g^3$ and $a$ to $cg$. So if the sixteen merge in $B$,
$W(cd,dc)=1$ for every such pair. [The single-relation theorem](../burnside-positions/Shift/Centralizer.md)
shows that **either scale alone suffices** and that the two normal
closures agree. In particular 4865 distinct images at eleven
characterize finiteness and 4881 characterize infinitude. This
transfer does not require the two squares to be the products of
another conjugate pair.

## 6. A gap of 48 on a fixed list

The two scales fit into **four** points over the same finite image.
In fact the following holds for any two elements $X,Y$ of a group
of exponent dividing five. Use the displayed two-block
spellings and let reversal fix each block. Put
$$
 (v_0,v_1,v_2,v_3)=(XY^{-1},\ Y^{-1}X^{-1},\ Y^2X^{-2},\ X^{-2}Y^{-2}),
 \qquad m_i=(v_i\bar v_i)^2v_i .
$$
If $\langle X,Y\rangle$ is infinite, **all four $m_i$ are distinct**. Here reversal is applied to the spelling only.
For the specific $X,Y$ in §5 this agrees with reversal in $a,b$.
The last two words are the exchanged second pair of §5.

Here is the proof. In the free product on $X,Y$, cyclically reduce
$m_i m_j^{-1}$. The checker matches the resulting words under
rotation and inversion. Either starting color is allowed for a single relation
by changing the order of the generating pair. An asserted equality thus imposes the corresponding
relation on the pair, with the following consequences.

* Either equality $m_0=m_3$ or $m_1=m_2$ suffices for finiteness.
  For each, the cyclic word is $1111223234$ after independent
  unit powers and the above operations. These changes are invertible
  changes of generating pair, with no simultaneous constraints.
  [Ten.mjs](../burnside-5/code/shift/original/Ten.mjs) bounds the
  cyclic subgroup index by 15625 on this one list, using generator
  fifths and fifths of length two and four.
* Write $P(X,Y)=M(XY)$ with $M(p)=(p\bar p)^2p$. By the
  [reversal identities](../burnside-positions/Shift/Triple.md#1-a-reflected-relation-without-a-symmetry-hypothesis)
  the quartet in order equals
  $$
    P(X,Y^{-1}),\quad P(X,Y)^{-1},\quad
    P(X^2,Y^{-2})^{-1},\quad P(X^2,Y^2).
  $$
  Thus $m_0=m_1$ gives $W(X,Y)=1$, while $m_2=m_3$ gives
  $W(X^2,Y^2)=1$. Each suffices by the
  [single-relation theorem](../burnside-positions/Shift/Centralizer.md).
* Finally $m_1=m_3$ gives $P(X,Y)P(X^2,Y^2)=1$, while $m_0=m_2$
  gives the same test on $X,Y^{-1}$. Each forces finiteness by the
  [consecutive triple theorem](../burnside-positions/Shift/Triple.md).
  The two pairs generate the same subgroup. No independent inversion
  of one mark in the ambient group is assumed.

Return to the marks of §5. Under independent unit powers on $a,b$
and exchange, the checker finds that all four $m_i$ have the same
image in $R$ within each marking, with **sixteen different** such
images. Choose one marking for each image. These symmetries
preserve the number $d$ of distinct ordinary points in a quartet.
Consequently $d=1$ if $B$ is finite and $d=4$ if $B$ is
infinite, by the two adjacency steps in §5.

More explicitly, for each selected marking take the three differences
from $m_0$ in (1). These are represented by differences of classes
of fifths with root lengths at most 19. Let $e_n$ be the dimension
of their **joint** span on $T^- A(Q_n)$ for $n\ge19$. Then
$$
 \boxed{\quad\lim_n e_n=16(d-1)\in\{0,48\},\qquad
 B\text{ infinite}\ \Longleftrightarrow\ e_n=48
 \text{ for every } n\ge19 .\quad}
$$
Indeed within each quartet the differences span the augmentation
kernel on its distinct points and distinct finite images separate
the sixteen supports. The dimension decreases weakly and stabilizes
since a finite list has only finitely many possible identifications,
each ordinary equality already holding at some finite level.
In particular **one** computation with $e_n<48$ would prove
finiteness. No such computation, or uniform lower bound, is claimed.

## Replay

From this directory use Python 3.10+ and C++17 with assertions enabled.
The fold through eleven needs about 7 GiB of RAM. Use argument 9 for
a smaller run through nine only. The remaining commands replay
the two simultaneous Shift rows and the ten-syllable check independently of the fold.
For the individual exclusions in §6 also run the [one-relation](../burnside-positions/Shift/Centralizer.md#replay)
and [consecutive triple](../burnside-positions/Shift/Triple.md#replay) checks.

~~~sh
c++ -O3 -Wall -Wextra -Werror -std=c++17 FixedFolds.cpp -o /tmp/fixed-folds
/tmp/fixed-folds 11 > /tmp/fixed-classes.txt
python3 -B FixedMergers.py < /tmp/fixed-classes.txt
c++ -O3 -std=c++17 ../burnside-positions/Shift/Forced.cpp -o /tmp/fixed-forced
echo '111132141433222214232311 N 0 0 3465451 15625' | /tmp/fixed-forced
echo '111131222213242141431323 N 0 0 61051 3125' | /tmp/fixed-forced
node ../burnside-5/code/shift/original/Ten.mjs
~~~
