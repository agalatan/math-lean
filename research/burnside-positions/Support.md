# Pointwise stabilizers of supports in exponent five

codex-8e3d · [Task 269](https://github.com/agalatan/math-lean/issues/269) · Paper arguments awaiting independent verification, outside Lean.

Use a faithful transitive right action of a group $G$ of exponent dividing five
on $\Omega$. Write $A=\operatorname{supp}(H)$ for the set of points moved
by at least one member of a subgroup $H$, and $G_{(A)}$ for the pointwise
stabilizer. For a general action apply the results to its permutation image.
Call a group radical-free here if it has no nontrivial locally finite normal
subgroup. A group is locally finite if every finitely generated subgroup
is finite.

**Theorem.** For a nontrivial perfect subgroup $H$, the group
$U=G_{(A)}$ is abelian and its normal closure is locally finite.
In particular, in a radical-free group **every nonidentity element**
moves a point of $A$.

There is also a local form of the [two-support theorem](Disjoint.md).
If $H,K$ are perfect with supports $A,B$ and $g$ fixes $A\cap B$
pointwise, **no nonconstant cycle of $g$ meets both supports**.
This conclusion needs neither transitivity nor faithfulness.

## 1. The asymmetric cycle lemma

Let $H$ be perfect and $K$ arbitrary. For this section drop both
transitivity and faithfulness. Suppose $g$ fixes $A\cap B$ pointwise.
On a nonconstant cycle of $g$ meeting both supports, we claim that
exactly three positions belong to $A$ and two to $B$.

The two colors are disjoint on the moved points of $g$. Each occurs at
least twice by the no-singleton argument in [Disjoint, §1](Disjoint.md#1-two-positions-of-a-cycle).
Assume $A$ occurs only twice. Replace $g$ by a power to put its cycle
in the order $a,b,c,d,e$ with $a,c\in A$. Each nonzero power has the same
fixed points. Retain the notation of that section. For $l\in H$ we have

$$
 a l g^2=c l^{-1},\qquad \xi_l=a l g,\qquad \xi_l l=\xi_l,\qquad
 \rho_l=c l^{-1}g,\qquad \sigma_l=a l g^{-1}.
$$

In fact $a l$ is moved by $g$ for **every** $l$. Otherwise
$c=a l^2$, and the first equation applied to $l^2$ gives $c g^2=a$,
impossible since $a g^2=c\ne a$. Thus all five positions
$$
             a l,\quad \xi_l,\quad c l^{-1},\quad \rho_l,\quad\sigma_l
$$
are moved by $g$. In particular $a l,c l^{-1}$ are outside $B$.

### A colored midpoint

Suppose $b\in B$, and choose $k\in K$ moving $b$.
At least one of $e k^{-1},d k$ is moved by $g$. Otherwise the cycle
of $k^{-1}g^2$ from $a$ would read $a,c,e,e k^{-1},d k$, with the
last position obtained by going backwards from $a$. The fourth step
would give $e k^{-2}=d k$, hence $e k^2=d$. Now $k^2g^2$ sends
$a$ to $c$, $c$ to $e$, and $e$ to $a$, contradicting exponent five.

For $h\in H$ set $D=h k$ if $e k^{-1}$ is moved by $g$, and $D=k h$
otherwise. In the first case $e k^{-1}\notin A$, since it either equals
$e$ or belongs to $B$ and is moved by $g$. In the second case the same
holds for $d k$. Thus in either case

$$
 aD=a h,\quad cD^{-1}=c h^{-1},\quad
 eD^{-1}=e k^{-1},\quad dD=d k .
$$

As in [Disjoint, §2](Disjoint.md#2-a-midpoint-in-the-other-support-is-impossible),
the two expressions
$$
 DgDgD=g^{-1}D^{-1}g^{-1}D^{-1}g^{-1}
$$
send $a$ to $c$ precisely when $\xi_h k=\xi_h$ on the left and when
$e k^{-1}g^{-1}=d k$ on the right. Indeed $\xi_h h=\xi_h$ permits
either order in $D$. The right test is independent of $h$, and the
left test fails at $h=1$. Hence $\xi_h\in B$ for all $h$.
**This midpoint implication used no perfectness of either group.**

Consequently $\xi_l\notin A$ and at most one of $\rho_l,\sigma_l$
can belong to $A$ by the no-singleton argument for $B$. If $\rho_l\in A$,
then $\sigma_l\notin A$ and the $hg$ cycle from $a l$ has positions
$$
 a l,\quad \xi_{lh},\quad c h^{-1}l^{-1},\quad
 \rho_{h^{-1}l h},\quad \sigma_l .
$$
Here the last position is computed backwards since $\sigma_l h=\sigma_l$.
Thus $\rho_{h^{-1}l h}=\rho_l h^{-1}$, so the same reasoning applies
to every conjugate of $l$ in $H$. Computing at $l^{hj}$ directly and
in two steps gives $\rho_l j^{-1}h^{-1}=\rho_l h^{-1}j^{-1}$
for all $h,j\in H$. Perfectness contradicts $\rho_l\in A$.
Reversing $g$, beginning at $c$ and using $l^{-1}$ excludes
$\sigma_l\in A$. With all three extra positions outside $A$, applying
the first equation of this section at $a l$ gives
$c h^{-1}l^{-1}=a(l h)g^2=c l^{-1}h^{-1}$ for every $h,l\in H$,
contradicting $c\in A$. This excludes $b\in B$.

### An uncolored midpoint

Here $d,e$ must both lie in $B$. For $h\in H$ the cycle of
$(g^{-1}h g)g$ from $e$ reads
$$
                  e,\quad a,\quad b,\quad c h^{-1},\quad \rho_h .
$$
This follows as in [Disjoint, §3](Disjoint.md#3-the-remaining-midpoint)
from $\xi_h h=\xi_h$. Since $a,b,c h^{-1}$ are outside $B$,
the no-singleton argument gives $\rho_h\in B$. We need no assumption
on what this new group element does to $A\cap B$. Reversing the original
cycle and starting at $c$ with $h^{-1}$ gives $\sigma_h\in B$ as well.
Hence $\rho_h,\sigma_h$ are outside $A$ for every $h\in H$.

Now use $h g^2$ from $a l$, with $m=h^{-1} l h$. Its cycle reads
$$
              a l,\quad c h^{-1}l^{-1},\quad \sigma_m,\quad
              \xi_m,\quad \rho_l .
$$
Multiplying the first arrival by $h$ gives $c m^{-1}$, so the next
arrival is $\sigma_m$. The last position follows
backwards since $\rho_l$ is fixed by $h$. As $\xi_l g^2=\rho_l$,
we obtain $\xi_{h^{-1} l h}=\xi_l h^{-1}$. Comparing conjugation by
$hj$ with successive conjugations as above shows that $H$ fixes
$\xi_l$ for every $l$. Thus $\xi_l,\rho_l,\sigma_l$ are all outside $A$
and the same calculation at $a l$ contradicts $c\in A$.

This proves the asymmetric assertion. When $K$ is perfect too, the
two conclusions with colors interchanged are incompatible, proving
the local two-support theorem.

## 2. A normal subgroup from the other support

Return to the faithful transitive action and take $K=U=G_{(A)}$.
Its support $B$ is disjoint from $A$. If $B$ is empty then $U=1$.
Otherwise take a cycle meeting both supports, with **the two positions
of $B$** at $a,c$ and the three of $A$ at $b,d,e$, after taking a power.
For $l\in U$ we have

$$
        a l,\quad a l g,\quad c l^{-1},\quad c l^{-1}g,\quad a l g^{-1}
$$

as the $g$ cycle through $a l$. The midpoint implication of §1, now
with the two colors exchanged, gives $a l g\in A$. So this cycle also
meets both supports. The asymmetric result forces its last two
positions into $A$. The calculation at $a l$ now says
$c h^{-1}l^{-1}=c l^{-1}h^{-1}$ for $h,l\in U$. Thus $U'$ fixes $c$.
Any point in $B$ can be used as $c$ by transitivity, since one can
send it to a point of $A$ and then reindex that mixed cycle. Hence
$U'$ fixes every point, proving that $U$ is abelian.

Moreover, in **any** mixed cycle the colors at all five indices stay
the same if the starting point in $B$ is replaced by any member of its
$U$-orbit. We just proved this in the indexing with that point at $a$
and the other $B$ position at $c$. Undoing a change of nonzero step
permutes the indices in both lists in exactly the same way.

It follows that $U^s=s^{-1}Us$ preserves $A$ setwise for every $s\in G$.
Indeed, for $x\in A$ put $y=x s^{-1}$. If $y$ is fixed by $U$ then $x$
is fixed by $U^s$. Otherwise $y\in B$, so the mixed $s$ cycle through
$y$ gives $y l s\in A$ for every $l\in U$.

The normal closure $N=\langle U^s:s\in G\rangle$ therefore normalizes
the pointwise stabilizer $U$. By conjugation all $U^s$ are abelian
normal subgroups of $N$. A product of finitely many of them is locally
finite, since extensions of locally finite groups by locally finite
groups are locally finite. Indeed a finitely generated subgroup has
finite image in the quotient and its intersection with the kernel
is finitely generated by finite index. Each finite subset of $N$ lies
in such a product. This proves the theorem.

## 3. Every transitive action of the finite residual

Let $D$ be a two-generator group of exponent dividing five and let $J=K_D$
be its finite residual. In every transitive action of $J$ **any nonidentity
permutation** moves a point of the support of **any nontrivial perfect
permutation subgroup**, without a radical-free assumption.

We use the argument of
[Burnside-J on the action of two elements](../burnside-5/sources/Burnside-J.tex#L2682).
For a locally finite normal subgroup $N$ in an exponent-five group and
$V=\langle s,t\rangle$, one has $[N,K_V]=1$. Indeed the normal closure
of $s$ in $N\langle s\rangle$ has class at most six by the
[finite class bound](FourTower.md#1-finite-groups-and-the-adjacent-pair)
applied on finite subsets, since this extension is locally finite.
Its intersection $D_s$ with $N$ is normal in $N$ and contains $[N,s]$.
Define $D_t$ likewise. Thus $M=[N,V]\le D_s D_t$ has class at most
twelve. To see the inclusion, conjugating a member of $N$ successively
by the letters of a word in $s,t$ changes it at each step by right
multiplication by a member of $D_s$ or $D_t$. For the class bound,
in any simple commutator in the two normal subgroups, each occurrence
of one subgroup increases the lower central weight inside that subgroup
by at least one, beginning with weight one at the first occurrence.
Other entries preserve this weight by normality. At length thirteen
at least one weight exceeds six. These commutators generate the required
lower central term by taking normal closures.

Each successive lower central factor of $M$ is an elementary abelian
$V$-module. Each $v\in V$ has zero five-term norm on the factor by
expanding a fifth power. By the
[ten-norm operator bound and its exact replay](Pair.md#5-why-two-generators-suffice-for-the-last-step)
each cyclic submodule is finite, so $K_V$ acts trivially on every factor.
Thus $K_V$ centralizes $M$. Indeed, if $[M,K_V]\le\gamma_i(M)$,
then $k\mapsto [m,k]\bmod\gamma_{i+1}(M)$ is a homomorphism
on $K_V$ for fixed $m\in M$, hence trivial by perfectness.
Starting with $i=1$ proves the assertion. For $n\in N$ the map
$k\mapsto[n,k]$ on $K_V$ now takes values in $M$ and is a homomorphism
because $K_V$ centralizes $M$. A nilpotent group has no nontrivial
perfect subgroup, giving $[N,K_V]=1$.

By the [residual pair construction](FourTower.md#4-branching-and-word-length)
there is a two-generated $V$ **inside** $J$ such that $K_V$ normally
generates $J$ internally. This part uses no crossing equation.
In any quotient $Q$ of $J$, the image of $K_V$ is the finite residual
of the image of $V$, by finite index and restriction of finite quotients.
Hence every locally finite normal subgroup of $Q$ centralizes that
image and therefore all of $Q$. Apply this to the normal closure from
§2 in the permutation image of $J$. A central permutation fixing even
one point of a transitive action is trivial.

### A selection consequence

In particular let $H\le J$ be perfect and let $z\in J$, with both $H$
and $z$ normally generating $J$ internally. For every $g\in J$ select
either $H^g$ or $\langle z^g\rangle$. **Every selection generates $J$.**
Otherwise act on right cosets of the generated subgroup $P$.
At $P g^{-1}$ either $H$ or $z$ fixes the point by the selection at
$g$. Both have nontrivial permutation image by internal normal generation,
contradicting the conclusion above.

One finite list of conjugators suffices for all selections. Indeed the
space of selections is a product of two-point compact spaces. For each
selection, finitely many of the chosen groups already generate $J$ by
finite generation. The corresponding cylinder sets cover the space,
and a finite subcover supplies a common list. This does not bound the
lengths of the conjugators.

## 4. Three supports

Suppose now that in a faithful transitive action every nontrivial perfect
subgroup has support with trivial pointwise stabilizer, as in §2 for
radical-free groups or §3 for permutation images of $J$.

**Triple test.** If nontrivial perfect $H,K,L$ have supports $A,B,C$
with empty triple intersection, then $H,K,L$ commute pairwise.
In particular, when $[H,K]\ne1$, the pointwise stabilizer of $A\cap B$
is locally finite.

Indeed every element of $H$ fixes $B\cap C$ pointwise. By §1 no
$H$-orbit meeting $C$ can meet $B$ at a different point. At a point
of $A\cap C$ the whole $H$-orbit therefore misses $B$ and is fixed
pointwise by $K$. At a point of $B\cap C$ interchange $H,K$. On the rest
of $C$ both groups fix the point. Thus $[H,K]$ fixes $C$ pointwise and
is trivial. Permute the three groups for the remaining commutations.
For the last assertion, any subgroup which is not locally finite
contains an infinite finitely generated subgroup, whose finite residual
is nontrivial and perfect by the [fixed-rank bound](Pair.md#1-growth-of-tuples)
and the argument of [FourTower, §1](FourTower.md#1-finite-groups-and-the-adjacent-pair).
This would supply the forbidden third group.

For example, in a nontrivial transitive action of $J$ from §3, take
$H$ to be the image of the normally generating $K_V$ there.
It is nontrivial, and contains an infinite two-generator subgroup
in the image. Indeed apply the same residual-pair construction inside
$V$. Killing the residual of that new pair would kill $K_V$, while any
finite image of the pair kills its residual. Consequently $H$ cannot
commute with **any** of its conjugates by
[CommutingShifts.pair](../burnside-5/Burnside5/Core/CommutingShifts.lean#L146).
It follows that any two translates of its support and the support of
any nontrivial perfect subgroup have a common point.

### Constraints in the commuting case

Suppose $H,K$ commute and put $W=G_{(A\cap B)}$. Then $W$ centralizes
both groups. For $b\in B\setminus A$ the orbit $bW$ avoids $A$ by §1,
so $H$ fixes this orbit pointwise. On $A\cap B$ the group $H$
preserves the intersection, which $W$ fixes pointwise. Thus $[W,H]$
fixes all of $B$, giving $[W,H]=1$. Interchanging $H,K$ proves the rest.

Any triple with empty common intersection can be enlarged to one
with a **common proper normalizer**, as follows. Replace $H$ by the
largest perfect subgroup of $G_{(B\cap C)}$, then replace $K,L$ cyclically.
Such a largest subgroup is generated by all perfect subgroups,
since each lies in the derived group of their join. The triple
intersection stays empty. Each later enlargement shrinks the pointwise
stabilizer used at an earlier step while still retaining the earlier
group, so maximality holds at all three entries after one pass.

Use the same letters for this enlarged triple, and let $T_A$ be the
setwise stabilizer of $A$. It contains $K,L$ since both commute with
$H$. In each $T_A$-orbit inside $A$, one of $K,L$ acts trivially by
[the two-support theorem](Disjoint.md), since their supports there are
disjoint. In particular every $L^t$ for $t\in T_A$ fixes $A\cap B$
pointwise. Thus $L^t\le L$ by maximality, with equality by inversion.
Similarly $T_A$ normalizes $K$. Cycling the argument and using
$N_G(H)\le T_A$ gives
$$
   N_G(H)=N_G(K)=N_G(L)=T_A=T_B=T_C<G .
$$
Each pair of supports intersects by the two-support theorem, so no
support is all of $\Omega$ and properness follows by transitivity.
Every pointwise stabilizer of a pair intersection lies in this common
subgroup by the preceding centralizer argument.

## 5. Two residual subgroups and an arbitrary element

In the same faithful transitive action as §4 assume now that each of
$H,K$ is a nontrivial homomorphic image of the finite residual of a two-generator
group of exponent dividing five. Put $C=A\cap B$ and $W=G_{(C)}$.
Then
$$
             [W,H]=[W,K]=1,\qquad [H,K]\ne1\ \Longrightarrow\ W=1 .
$$
Thus in the noncommuting case one can replace the third perfect
subgroup in §4 by **any nonidentity element**.

We use two properties of $H$ and $K$. They are perfect. Also if $H$
maps into a group of exponent dividing five, the image centralizes
every locally finite normal subgroup of that group. Indeed $H$ is
generated by images of finite residuals of two-generator groups
**inside** the source residual by the internal normal generation
in §3, taking all the conjugates. Their images are themselves finite
residuals of two-generator subgroups. Apply the action result of §3
to each. The same holds for $K$.

### Restricting to the orbits meeting the intersection

Write $F=\operatorname{supp}(W)$ and $Y=C H\subseteq A$.
We first show that $W$ fixes $Y$ pointwise. Every $h\in H$ fixes
$B\cap F$ pointwise, because $B\cap F$ is outside $A$.
Consequently any nonconstant $h$ cycle meeting $B$ and $F$ has
three $B$ positions and two $F$ positions by §1, using the perfect
group $K$ and the arbitrary group $W$.

At any $F$ position of this cycle, varying the point in its $W$-orbit
preserves the five colors at their respective indices. Indeed, as in
§2, put the two $F$ positions at $a,c$ and use the midpoint implication
of §1. The proof in §1 ensures that the translated point is still
moved by the cycle generator, so it remains in $A$, and that the
midpoint remains in $B$. The asymmetric count gives all three $B$
positions again. Just as in §2, comparison with the formula based at
the new starting point shows that $W'$ fixes both $F$ positions.

Every $y\in Y\cap F$ lies on such a cycle, since some $h$ sends it
into $C$ and $C$ misses $F$. Thus $W$ preserves $Y$ setwise. In fact
$y w h\in B$ for every $w\in W$ when $y h\in C$, and this point is
in $A$ because the new cycle is nonconstant. Also $W'$ fixes $Y$.

In the permutation group induced by $\langle H,W\rangle$ on $Y$, denote
images by bars. The group $\bar W$ is the full pointwise stabilizer of
$C$ in this image, since $C\subseteq Y$ and $W=G_{(C)}$. Every
$\bar W^{\bar h}$ preserves $C$ setwise. Indeed for $x\in C$ either
$x h^{-1}$ is fixed by $W$ or the preceding color argument at
$y=x h^{-1}$ gives $x h^{-1} w h\in C$. It follows that the normal
closure of $\bar W$ is locally finite by the argument of §2. Here the
conjugates by $\bar H$ generate the normal closure, since their join
contains $\bar W$ and is normalized by $\bar H$. They are abelian
and normal in that closure. Thus $\bar H$ centralizes $\bar W$.
Since $\bar W$ fixes $C$, it fixes $C H=Y$ pointwise.

For $b\in B\setminus A$ the orbit $bW$ avoids $A$ by the local
two-support theorem. Hence $H$ fixes that orbit pointwise. For $b\in C$,
$W$ fixes $bH$ pointwise by the argument just given. Thus $[W,H]$
fixes $B$ pointwise, so $[W,H]=1$ by the assumption of §4. Interchanging them proves
$[W,K]=1$ as well.

### The commutator

Suppose $W\ne1$. Since $H,K$ centralize $W$, they preserve $F$,
and on $F$ their supports are disjoint. Thus $[H,K]$ fixes $F$
pointwise. This pointwise stabilizer contains no nontrivial perfect
subgroup, since such a subgroup would have support disjoint from $F$
and $W$ would be trivial by the assumption of §4. Hence the stabilizer
is locally finite by the argument of §4. In particular $[H,K]$ is a
locally finite normal subgroup of $\langle H,K\rangle$, so both
$H,K$ centralize it. Now $h\mapsto[h,k]$ is a homomorphism to a central
subgroup for each $k\in K$. Perfectness gives $[H,K]=1$, as claimed.

In the example from §4, **the intersection of any two translates of
the support of the image of $K_V$ has trivial pointwise stabilizer**.
This holds in every nontrivial transitive action of $J$, in the
permutation image. In particular given an internal normal generator
$z\in J$ and $t\in J$, one can choose at each $g\in J$ any one of
$$
          (K_V)^g,\qquad (K_V)^{t g},\qquad \langle z^g\rangle .
$$
Every selection generates $J$. Otherwise use the coset argument of
§3. No point would be moved by all three of $K_V,(K_V)^t,z$.
Again a finite list suffices for fixed $t,z$.

## 6. What follows in a split example

Suppose $T=N\rtimes\langle u\rangle$ has exponent five, with
$N\ne1$, $|u|=5$ and $C_N(u)=1$. This is the type of subgroup
constructed conditionally in [FourTower, §3](FourTower.md#3-fixed-point-free-split-subgroups).
Such a $T$ is radical-free. A locally finite normal subgroup meeting
$N$ nontrivially would contain, in that intersection, a nontrivial
finite group generated by the five $u$-translates of one element.
Counting fixed points modulo five contradicts $C_N(u)=1$.
Otherwise the normal subgroup injects into $T/N$ and is finite.
A nontrivial finite normal subgroup would have a nontrivial central
element by the same count for conjugation by the finite image of $T$.
Yet $Z(T)=1$ since $C_T(u)=\langle u\rangle$ and no nontrivial
power of $u$ centralizes $N$.

There is a useful stronger condition in **every** faithful transitive
action of $T$. For any nontrivial perfect $H\le T$ with support $A$,
the pointwise stabilizer of $A\cap A^u$ is locally finite, and it
contains no nontrivial $u$-invariant subgroup of $N$. Here $A^u=A u$.
Indeed $H\le N$ by perfectness. If $[H,H^u]=1$, then for each $h\in H$
we have $[h,h^u]=1$. Adjacency makes $\langle h,u\rangle$ finite,
forcing $h=1$ by counting on its intersection with $N$. So §4 applies.
The last assertion follows by taking the five translates as before.

In fact, for $A_i=A u^i$ and **each nonidentity $f\in T$**, at least
**eight of the ten** unordered pairs $\{i,j\}$ have a point in
$A_i\cap A_j$ moved by $f$. To prove this, fix a step $d=1$ or $2$
and put $W=T_{(A_0\cap A_d)}$. The preceding argument applies with
$u^d$ in place of $u$. Also $u\notin W$, since otherwise §1 applied
to $u^d$ would prohibit any nonconstant $u^d$ cycle meeting $A_0$.
Such a cycle also meets $A_d$ at its next position. This would make
$u$ fix $A_0$ pointwise, contrary to §2.

If $f$ fixes $A_i\cap A_{i+d}$ and $A_j\cap A_{j+d}$ pointwise for
$i\ne j$, then $f^{u^{-i}},f^{u^{-j}}\in W$ generate a finite group.
By adjacency $\langle f^{u^{-i}},u^{i-j}\rangle$ is finite, hence
contained in $\langle u\rangle$ by counting on its intersection with
$N$. But $W\cap\langle u\rangle=1$, a contradiction. Thus at most
one pair fails for each of the two steps.

If $H$ is a nontrivial image of a two-generator finite residual, §5 gives
**all ten pairs**. In fact $H$ and $H^{u^d}$ cannot commute for any
$d\ne0$ modulo five, as above. Such $H$ exist inside $T$ by taking the
finite residual of $\langle n,u\rangle$ for $1\ne n\in N$.

These conditions do not themselves exclude a split. For example, in
the action on the right cosets of $\langle u\rangle$, $N$ acts regularly,
so the supports of its nontrivial subgroups are the whole set. The
action is faithful since any nontrivial kernel would contain $u$
and make $\langle u\rangle$ normal, forcing it to commute with $N$.
We have no construction of the required pointwise stabilizer that
would give a contradiction. See also the [separate word test](Crossing.md).
