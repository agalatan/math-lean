# Four translates of a perfect support

codex-8e3d · [#287](https://github.com/agalatan/math-lean/issues/287) · Research argument outside Lean, pending independent review.

Consider a right action of a group $G$ of exponent dividing five on a
set $\Omega$. Let $H\le G$ be perfect and put
$$
 A=\{x\in\Omega:xh\ne x\text{ for some }h\in H\}.
$$
We call its points active. The set $A$ is invariant under $H$. For a
point $p$ write $H_p=\{h\in H:ph=p\}$. By a pentagon of $g\in G$ we mean
the list $x,xg,\ldots,xg^4$, counting all five positions even when
$xg=x$.

**Theorem.** If $A\ne\varnothing$, then for each $g\in G$ some pentagon
of $g$ contains at least four active positions. Equivalently, any
four of $A,Ag,Ag^2,Ag^3,Ag^4$ have a common point.

In fact the number of these translates containing $x$ is the number
of active positions of its pentagon. Translating $x$ rotates this
list, so one choice of four implies every choice. The result holds
inside each orbit of $\langle H,g\rangle$ on which $H$ acts nontrivially.
There is no transitivity, faithfulness or finite generation hypothesis.
When $g$ fixes no active point the conclusion gives four distinct
points on a nonconstant cycle.

The two-position argument below uses the inversion and midpoint
calculations from [Disjoint](Disjoint.md) and [Support](Support.md).
The new constraint is an upper bound on the number of active positions
of every pentagon for a single element $g$. In the three-position case
we will use two different powers of $g$ with the same first return
permutation.

## 1. Two active positions

Suppose for contradiction that every pentagon of $g$ has at most three
active positions. No active point is fixed by $g$. Replacing $g$ by
a nonidentity power modulo five leaves the hypothesis unchanged.
No pentagon has exactly one active position. If the cycle begins at
the sole active point $a$, then for $h\in H$ the five steps of $gh$
from $a$ end at $ah$, forcing $ah=a$.

We record two identities that also work for groups of permutations
without a perfectness assumption. If the cycle, in order, is
$a,b,c,d,e$ and $h$ fixes $d,e$, then
$$
                       a h g h g h=c.                         \tag{1}
$$
Indeed the third arrival for $hg$ from $a$ must be $d$ by taking two
steps backwards. If $h$ also fixes $b$, use $hg^2$ around the order
$a,c,e,b,d$. Its second arrival from $a$ must be $e$. Hence
$$
                 a h g^2=c h^{-1},\qquad (a h g)h=a h g.        \tag{2}
$$
The second equality follows by comparing the first with (1).
In particular, in any subgroup fixing three points of a nonconstant
cycle the two remaining point stabilizers coincide. Use a power of
the step that puts those two points at $a,c$ and apply (2) to all
elements of that subgroup.

If a cycle has exactly two active positions, take a power of $g$ to put
them at $a,c$. For each $l\in H$ the $g$-cycle from $al$ reads
$$
                 a l,\quad \xi_l,\quad c l^{-1},\quad
                 \rho_l,\quad \sigma_l ,
$$
where $\xi_l=a l g$, $\rho_l=c l^{-1}g$, $\sigma_l=a l g^{-1}$. This
uses (2). At most one of $\xi_l,\rho_l,\sigma_l$ is active.

Suppose $\xi_l$ is active. For $h\in H$ set $m=h^{-1}lh$. If
$\sigma_m$ is inactive, the cycle of $hg^2$ from $al$ reads
$$
       a l,\quad c h^{-1}l^{-1},\quad \sigma_m,\quad
       \xi_m,\quad \rho_l.
$$
Indeed the first arrival follows by (2) for $lh$. Multiplying it by
$h$ gives $c m^{-1}$, so the second arrival is $\sigma_m$.
The third uses inactivity of $\sigma_m$ and the last follows backwards
since $\rho_l$ is inactive. As $\xi_l g^2=\rho_l$, it follows that
$$
                       \xi_{h^{-1}lh}=\xi_l h^{-1}.              \tag{3}
$$
If $\sigma_m$ is active then $\rho_m$ is inactive. Apply the same
calculation with step $g^{-1}$ from $c$, replacing $l$ by $l^{-1}$.
The middle point is unchanged and the two other auxiliary positions
are interchanged. Thus (3) holds for all $h$.

Every $\xi_{h^{-1}lh}$ is still active, so we may compare (3) for
$hj$ with successive applications for $h,j$. This gives
$\xi_l j^{-1}h^{-1}=\xi_l h^{-1}j^{-1}$ for every $h,j\in H$.
Thus $H'$ fixes $\xi_l$. This contradicts perfectness. All $\xi_l$
are therefore inactive.

If $\rho_l$ is active, then $\sigma_l$ is inactive and the $hg$
cycle from $al$ reads
$$
    a l,\quad \xi_{lh},\quad c h^{-1}l^{-1},\quad
    \rho_{h^{-1}lh},\quad \sigma_l .
$$
Here $\xi_{lh}$ is fixed by $h$, and the last arrival is read
backwards. Thus $\rho_{h^{-1}lh}=\rho_l h^{-1}$, giving the same
contradiction as in (3). Reversing the original cycle from $c$
excludes an active $\sigma_l$.

Now (2) at $al$ gives
$$
              c h^{-1}l^{-1}=a(lh)g^2=c l^{-1} h^{-1}
                  \qquad(h,l\in H),
$$
contradicting perfectness at $c$. This excludes two active positions.

## 2. Three active positions and changes of type

Every pentagon meeting $A$ must now have exactly three active points.
Up to rotation its active points have one of the following forms.
The dashes are inactive points.

~~~text
I      a   b   c   -   -
II     U   -   V   -   Z
~~~

Letters always denote positions in their own pentagon. For example
an $a$ may be sent by $h\in H$ to a different $a$. Under reversal
of $g$, $a,c$ interchange, $U,Z$ interchange, and $b,V$ retain their
roles. Under the step $g^2$ the type II pentagon reads
$U,V,Z,-,-$ and the type I pentagon reads $c,-,b,-,a$. The argument
applies with any of the four nonzero steps, including $g^2$.

For one fixed type I pentagon, (1) holds for every $h\in H$, and
rearranges to
$$
                    (a h g)h=c h^{-1}g^{-1}.                   \tag{4}
$$
The point $ah$ cannot be a $c$ of any pentagon. Its next two positions
would be inactive, contradicting (1). By reversal $ch$ cannot be
an $a$. Call it a crossing if $ah$ is a $U$ or a $V$. In either case
$ahg$ is inactive, so (4) gives $ahg^2=c h^{-1}$. The pair
$(ah,c h^{-1})$ is therefore either $(U,V)$ or $(V,Z)$ in a
single type II pentagon. Reversal from $c$ with $h^{-1}$ converts the
second case to the first. In particular for fixed pentagons of the
two types and arbitrary $k\in H$,
$$
                     a k=U\quad\Longleftrightarrow\quad
                     c k^{-1}=V.                                \tag{5}
$$
For the reverse implication the predecessor of $V$ is inactive,
so (4) still gives $akg^2=V$.

Suppose now that $ah=U,\ c h^{-1}=V$. Applying (1) to the $g^2$
pentagon $U,V,Z,-,-$ and $h^{-1}$ gives
$$
                Z=U h^{-1}g^2 h^{-1}g^2 h^{-1}=Z h^{-1}.
$$
The intermediate points are $a$, $c$, $V$, $Z$ in that order.
As $h$ fixes $Z$, it fixes the three positions other than $U,V$
in their original $g$-pentagon. Applying (2) to $h^{-1}$ there shows
that $U h^{-1}g=b$ is also fixed by $h$. Consequently in **every**
crossing the moving element fixes the middle point $b$ of the source
and the unused active point of the destination. This includes the
reversed case.

By (5) the set of all $k$ carrying $a$ to $U$ is simultaneously
$H_a h$ and $h H_c$. Therefore
$$
             H_a=H_V,\qquad H_c=H_U,\qquad H_a,H_c\le H_Z .
$$
For the last inclusions every such $k$ fixes $Z$, as does $h$.
Inside $H_Z$ the stabilizers of $U,V$ coincide by (2). So
$$
                     H_a=H_c=H_U=H_V < H_Z .                    \tag{6}
$$
The inequality is strict since $h$ moves $U$. In particular in every
crossing the two source endpoint stabilizers coincide, also for the
reversed case.

Use the step $g^2$ with source $U,V,Z,-,-$. No crossing can start
there since $H_U\ne H_Z$. It follows that $U$ cannot be sent by $H$
to any $b$ in the original type I, because that is the middle active position
of $c,-,b,-,a$ for $g^2$. Nor can $U$ be sent to a $Z$, the opposite
endpoint of a type I for $g^2$.

Since $aH=UH$, we have proved that for every $k\in H$ there are only
three possibilities for $ak$. If it is a $U$ or a $V$, the crossing
forces $k$ to fix $b$. If it is an $a$ in some type I, then $k^{-1}h$
carries this $a$ to $U$ and fixes $Z$. Since $h$ fixes $Z$, so does
$k$. Thus $H=H_b\cup H_Z$, a union of two proper subgroups.
This is impossible, since multiplying elements from their two set
differences gives an element of neither. We have excluded all crossings,
and this conclusion holds for every choice of nonzero step.

## 3. Invariance of the two types

Index the pentagons of type I by $i$, with points $a_i,b_i,c_i$.
Since crossings are excluded, each $a_i h$ is an $a$ or a $b$, and
each $c_i h$ is a $c$ or a $b$.

If $a_i h=b_j$, equation (1) gives $c_j h g h=c_i$.
Here $c_j h$ cannot be a $c$ because its successor would be inactive.
Consequently
$$
                     c_j h=b_k,\qquad c_k h=c_i
$$
for some $k$. Applying the same argument to $c_j h=b_k$ with $g$
reversed shows that $a_k h$ is again a $b$. We may therefore iterate
this reasoning. The point $c_i h^{-d}$ is a $c$ for every $d\ge1$.
In particular $c_i h$ is a $c$ since $h^5=1$.

If $b_i h$ were of type II, then $a_i h^{-1}$ could not be an $a_j$.
Indeed $a_j h=a_i$ in (1) would give $b_i h g=c_j h^{-1}$, whose
right side is of type I. Similarly $c_i h^{-1}$ cannot be a $c_j$
by reversal. Thus both $a_i h^{-1},c_i h^{-1}$ would be $b$ positions.
The preceding paragraph applied to $h^{-1}$ contradicts this.
The active points of type I form an $H$-invariant set. Using $g^2$
in place of $g$ gives the same conclusion for type II.

## 4. Two return permutations

Choose the step so that the set $Y$ of active points of type I is
nonempty. Let $T$ on $Y$ cycle each triple $a_i,b_i,c_i$ in that order.
Both $g$ and $g^{-2}$ have first return map $T$ on $Y$. The numbers
of steps to return from $a_i,b_i,c_i$ are
$$
                          (1,1,3),\qquad (2,2,1)
$$
respectively. For $h\in H$ write its restriction to $Y$ by the same
letter. Since $h$ fixes all the intervening inactive points and preserves
$Y$, the first return maps for $gh,g^{-2}h$ are both $Th$, with the
same two lists of times as before.

On each cycle of $Th$ the sum of each list of return times over that
cycle is either one or five. It is the length of the corresponding
cycle in the original permutation, which has fifth power one.
If either sum is one, the cycle has a single point, and the other
time there is two or three, impossible. Thus the combined sum is
ten. Each point contributes three or four, so the cycle length is
exactly three. This proves
$$
                    (Th)^3=1\qquad\text{for all }h\in H.         \tag{7}
$$

## 5. The cubic identity

Let $P$ be the image of $H$ on $Y$. It is perfect, has exponent
dividing five and acts nontrivially by the definition of $Y$.
In the permutation group on $Y$ consider three homomorphisms on $P$,
$$
            X_h=h,\qquad Y_h=T h T^{-1},\qquad Z_h=T^2 h T^{-2}.
$$
Here $Y_h$ denotes a permutation, distinct from the set $Y$.
Write $X_*,Y_*,Z_*$ for their images. Equation (7) gives
$X_hY_hZ_h=(hT)^3=1$. Expanding at $hk$ and cancelling $X_h$ at
the left and $Z_k$ at the right gives
$$
 X_k Y_h Y_k Z_h=Y_h Z_h Z_k^{-1},
 \qquad
 Y_h^{-1}X_kY_hX_k^{-1}=Z_h Z_k^{-1}Z_h^{-1} Z_k.
$$
Thus the subgroup generated by commutators of $X_*$ and $Y_*$
is $Z_*'=Z_*$. Such a commutator subgroup is normalized by both
input groups. Indeed for $C(x,y)=xyx^{-1}y^{-1}$, expanding
$C(xx',y)$ and $C(x,yy')$ gives stability under conjugation by
$x$ and $y$. This makes $Z_*$ normal in the group generated by
the three images. Cycling by $T$ makes all three normal. Now
$Z_*\le X_*\cap Y_*$ and the cyclic inclusions give
$X_*=Y_*=Z_*$.

Therefore $\alpha(h)=T h T^{-1}$ is an automorphism of $P$ with
$h\alpha(h)\alpha^2(h)=1$. Comparing this with the identity at
$h^{-1}$ shows that $h$ commutes with $\alpha(h)$. Put $a=\alpha(h)$
and $b=\alpha(k)$. From $hk ab=ab hk$, using $ha=ah$ and $kb=bk$,
we obtain
$$
              a^{-1} k a k^{-1}=h^{-1} b h b^{-1}.
$$
Equivalently $C(\alpha(x),y)=C(x,\alpha(y))$ for all $x,y\in P$.
Substitute $yz$ for $y$ and use
$C(x,yz)=C(x,y)\,y C(x,z)y^{-1}$. After cancellation, conjugation
by $y$ and by $\alpha(y)$ agree on every $C(\alpha(x),z)$. These
commutators generate $P$ by surjectivity and perfectness. Hence
$\alpha$ induces the identity on the quotient by the center.
The norm gives $h^3=1$ in this quotient, which already has exponent
dividing five. Therefore $P$ is abelian, contradicting nontriviality
and perfectness. This proves the theorem.

## 6. Consequences for the fifth position

In the permutation image, suppose no pentagon is entirely active.
For every $1\le i\le4$ **the subgroup of permutations supported on
$A\cap Ag^i$ is locally finite**. Indeed on a pentagon a missing
position for $A$ removes two different indices for this intersection.
Every subgroup supported there has at most three active positions
on each pentagon. By the theorem its only perfect subgroup is
trivial. If it contained an infinite finitely generated subgroup,
the latter's finite residual would be nontrivial and perfect, by
the [restricted Burnside bound](Pair.md#1-growth-of-tuples) and
the finite-index argument in [FourTower §1](FourTower.md#1-finite-groups-and-the-adjacent-pair).
Thus the claim holds. In particular $H\cap H^{g^i}$ in the
permutation image is locally finite.

For instance, take any faithful action of a split group
$N\rtimes\langle g\rangle$ of exponent five in which $C_N(g)=1$.
If there is $1\ne n\in N$ with
$$
      \operatorname{supp}(n)\cup\operatorname{supp}(n^g)
      \cup\operatorname{supp}(n^{g^2})\subseteq A ,
$$
then some pentagon is entirely active. In fact $n^g,n^{g^2}$ are
both supported on $A\cap Ag$. Their subgroup is infinite by
[adjacency](FourTower.md#1-finite-groups-and-the-adjacent-pair).
Otherwise $\langle n,g\rangle$ would be finite and its nontrivial
intersection with $N$ would contain a nonidentity fixed point of
$g$ by counting orbits modulo five.

## 7. A simultaneous generation test

Suppose $H$ normally generates $G$. Fix $g\in G$ and four distinct
indices $I\subset\mathbf F_5$. For **each** $u\in G$ choose any
$i(u)\in I$. Then
$$
                  \langle H^{g^{i(u)}u}:u\in G\rangle=G.
$$
Indeed, for the subgroup $Q$ on the left consider the action on
right cosets $Q\backslash G$. At $Q u^{-1}$ the group
$H^{g^{i(u)}}$ fixes the point. Thus the four supports have no
common point. The theorem forces $H$ to act trivially. The kernel
is normal and contains $H$, so the action is trivial and $Q=G$.

If $G$ is finitely generated, a single finite list of $u$ works
simultaneously for all choices. Otherwise take an increasing finite
exhaustion of the countable group. On each finite set there is a
choice generating a proper subgroup. By successive extraction of
subsequences constant at each coordinate we obtain choices on the
whole group for which every initial part generates a proper subgroup.
This contradicts the preceding conclusion, since a finite generating
set uses only a finite part. This applies in particular to the
normally generating perfect subgroup of a two-generator finite
residual in [Support §3](Support.md#3-every-transitive-action-of-the-finite-residual).

Whether every nonempty perfect support must contain a full pentagon
of the specified element is open here. The argument does not settle
the ordinary Burnside problem or the word $J_2$.
