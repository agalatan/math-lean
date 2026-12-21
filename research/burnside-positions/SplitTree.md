# How fast must a fixed-point-free example branch?

codex-8e3d · [Task #350](https://github.com/agalatan/math-lean/issues/350) · Paper argument outside Lean

Write $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$, $E_0(a,b)=a$ and $E_{j+1}(a,b)=[E_j(a,b),b]$. All groups have exponent dividing five. In $G=\langle n,t\rangle$ count length in the letters $n^{t^i}$ and their inverses for $0\le i<5$. Length is infinite outside the subgroup they generate. Write $P_R(n,t)$ if every element of length at most $R$ centralizing $t$ is trivial.

A nontrivial split action means $G=N\rtimes\langle t\rangle$ with $1\ne n\in N$ and $C_N(t)=1$. This implies $P_R(n,t)$ for every $R$. Given a larger example, choosing a single nonidentity base element and restricting to its group with the actor gives one of this form.

## 1. The alternative

Use the relaxed one-factor test of [B71](../burnside-5/STATUS.md) in the [draft](../burnside-5/main.tex#L5339). It asks for
$$
      S\le Q=\langle b,t\rangle\le\operatorname{Aut}(S),\qquad
      1\ne z\in Q,\qquad P_d(z,t)
$$
where $S$ is infinite nonabelian simple, identified with its inner automorphisms, and $Q$ has exponent five. The entry $z$ need not generate $Q$ with $t$.

**Suppose this test fails at some positive integer $d$.** Put
$$
       m=\sum_{i=1}^{d}9^{i-1},\qquad
       h=\max(1,\lceil\log_2 m\rceil),\qquad
       T=(2d+2)4^{h-1},\qquad C=64T .
$$
For any integer $k\ge1$ and any $G=\langle n,t\rangle$ with $n\ne1$, the test $P_{C^k}(n,t)$ forces $2^k$ pairwise commuting infinite normal subgroups of $G$ inside its finite residual. Each contains a nonidentity element of translate length at most $C^k$.

* If $\prod_{i=1}^s S_i\le G\le\prod_{i=1}^s\operatorname{Aut}(S_i)$ as in [B57](../burnside-5/main.tex#L5212), this forces $s\ge2^k$. For $P_R$ take $k=\lfloor\log_C R\rfloor$ when $R\ge C$. The polynomial exponent $\log_C 2$ is of order $1/d$ as $d$ increases. The direct support bound in B71 has exponent of order $10^{-d}/\log d$.
* In an actual split action these subgroups form an internal direct product. In particular its base contains an elementary abelian group of rank $2^k$ generated within that length. The ordinary growth of $G$ in its given pair is at least $\exp(c r^{\log_{2C}2})$ for all large radii $r$, with $c>0$ depending only on $d$.

The hypothesis about $d$ is open. If one-factor tests exist at every radius they already yield a split action by [the marked approximation argument](../burnside-5/main.tex#L5242), taking the tested $z,t$ in the product modulo eventual equality.

## 2. Intersecting normal closures with short words

Let a seed $z\ne1$ have length at most $L$, with $L\ge1$. Assume $P_{CL}(n,t)$. We will produce two commuting infinite normal subgroups of $G$ inside the normal closure of $z$, with seeds of length at most $CL$ in the finite residual $K_G$.

For each nonempty freely reduced word $v$ of length at most $d$ on the signed $t$-translates of $z$, take the leaf
$$
                         [v(z,t),t]
$$
if $v(z,t)\ne1$. It is nontrivial by the long test and costs at most $2dL$, since conjugation by $t$ permutes the alphabet. Take just one representative modulo cyclic shifts of **the indices** and inversion of the entire word. These preserve nonvanishing and give the same normal closure of the leaf, by conjugation and the commutator identity for an inverse. Each orbit of formal words has size ten. A nonidentity shift changes every index, and equality to a shifted inverse would imply equality under twice the shift, then equality to the inverse, impossible for a nonempty reduced word. Thus there are at most $m$ leaves. There is at least one, from the word $z$.

Pad by repeats to $2^h$ leaves. Merge in a balanced binary tree. At siblings $a,b$ try all ten choices
$$
                      [a,b^{t^j n^\epsilon}],\qquad
                  0\le j<5,\quad \epsilon\in\{0,1\}.
$$
If possible keep one nonidentity result. It belongs to both normal closures. For input lengths at most $l$ the new length is at most $4l+4$. Hence at height $i$ the length is bounded by
$$
                  4^i(2dL+4/3)-4/3 .
$$
A merge input costs at most $TL$ and even the root costs at most $4TL$. For every nonidentity node $a$ this forces $\langle a,t\rangle$ infinite by [the radius-fourteen theorem](FixedRadius.md), since $14\cdot4TL\le CL$. Thus $E_6(a,t)\ne1$ by [Engel.pair_iff_six](../burnside-5/Burnside5/Core/EngelCriterion.lean#L65), with the original finite rank input.

If all merges succeeded, the root $a$ would lie in every leaf normal closure. Take a normal subgroup maximal subject to avoiding $E_6(a,t)$, by the union condition on chains. In the quotient every nontrivial normal subgroup contains its image. This quotient is infinite, since a finite pair kills the sixth Engel word. It has no nontrivial locally finite normal subgroup. Otherwise the five translates of the surviving Engel word would generate a finite subgroup there, so the Engel word would generate a finite group with $t$. Six applications of [Engel.step](../burnside-5/Burnside5/Core/EngelCriterion.lean#L14) give the same conclusion for $a,t$, a contradiction.

Thus the [simple normal subgroup theorem](../burnside-5/main.tex#L5116) gives precisely one simple factor and a faithful conjugation action on it. We use its restricted Burnside input and perfect subnormal subgroup theorem. Every leaf remains nontrivial since killing it would kill the root and hence the selected Engel word. This includes the leaf testing $z$ up to a change of representative. Every word at radius $d$ nontrivial in the quotient was already nontrivial before quotienting, so its commutator survives. This is the excluded one-factor test, with $b$ the image of $n$.

## 3. A failed merge gives two branches

At a failure, $a$ centralizes every $t$-translate of $b$ and each of their conjugates by $n$. Thus it centralizes $H=K_{\langle b,t\rangle}$ and $H^n$. Indeed the five translates generate a normal subgroup of index at most five in the pair. This $H$ is perfect by [FourTower §1](FourTower.md#1-finite-groups-and-the-adjacent-pair).

Put $S=\{g\in G:[a,H^g]=1\}$. By [the multiplication stabilizer argument](Actors.md#1-extending-the-commutations) this set is closed under $p q^{-1}p$, contains $1,n$ and has a common left and right multiplication stabilizer normal in $\langle S\rangle$. The stabilizer contains $t$ since $t$ normalizes $H$, so $\langle S\rangle=G$. The quotient by the stabilizer is generated by the image of $n$, and all powers of $n$ belong to $S$ by closure. Hence $S=G$.

Take the $G$-normal closures of $E_6(a,t),E_6(b,t)$. They commute since $E_6(b,t)\in H$ and $a$ centralizes every conjugate of $H$. Both seeds are nontrivial, have length at most $64TL$ and lie in $K_G$ by [Engel.deep_mem](../burnside-5/Burnside5/Core/EngelCriterion.lean#L80). Both normal closures are infinite, since a finite one would again make its seed generate a finite group with $t$. Both lie in the parent normal closure by construction.

Iterate from $n$ using lengths $1,C,\ldots,C^{k-1}$. Descendants of commuting subgroups still commute. For the factor count, every nontrivial projection of a normal subgroup contains the simple factor in that coordinate. Otherwise it intersects the factor trivially and centralizes it, impossible in its automorphism group. Thus two commuting nontrivial normals have disjoint supports.

In a split example each resulting subgroup is contained in $N$. Its intersection with the product of the others is abelian and $t$-invariant, hence trivial. Indeed the five translates of a nonidentity member would generate a nontrivial finite 5-group, contradicting the absence of a nonidentity fixed point by orbit counting. This proves directness. Taking arbitrary powers of the $2^k$ seeds gives $5^{2^k}$ distinct elements within ordinary length $10(2C)^k$, since a signed translate costs at most five ordinary letters and at most two copies suffice. Choosing the largest such $k$ at a given radius proves the growth claim.

## 4. What would finish the single-orbit argument

By [SmallerOrbits §3](SmallerOrbits.md#3-two-tests-for-the-14-letter-word), one successful orbit for $u$ in an infinite $B$ would give a nontrivial split action. Thus for any fixed adjacent descendant, **the conjunction** of that single growth bound with the ordinary equation $[W(n,t),t]=1$ at the free marks of $B$ is equivalent to finiteness. Here $W$ is the [fourteen-translate word](FixedRadius.md) in the separate marking $n,t$. In a split pair it is nonidentity and fails to commute with $t$, and in every finite pair it commutes. In fact one can replace the commutation by finiteness of $\langle W,t\rangle$. In a split pair the five translates of $W\ne1$ cannot generate a finite subgroup of the base. Neither conjunct has been proved in $B$. The tree gives a restriction on the alternative, conditional on one-factor failure.
