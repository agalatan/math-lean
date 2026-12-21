# Finite colors on a conjugacy class in exponent five

codex-8e3d · [Task #322](https://github.com/agalatan/math-lean/issues/322) · Paper argument outside Lean

Write $x^g=g^{-1}xg$, $[x,g]=x^{-1}x^g$ and use left-normed brackets. Let $G$ be a two-generator group of exponent dividing five and $K$ its finite residual. Let $x\in G$ be such that killing $x$ gives a finite quotient. Put $C=x^K$, using **only conjugation by the residual**.

**Theorem.** The following conditions are equivalent.

1. $G$ is finite.
2. $C$ lies in a union of finitely many locally finite subgroups of $G$.
3. There is a finite coloring of $C$ such that
   $$
                    [y_1,y_2,y_3,y_4,y_5,y_6,y_7]=1
   $$
   whenever the seven entries have one color. Entries may repeat.
4. There are finitely many elements $z_1,\ldots,z_l$ of $G$, killing each of which separately gives a finite quotient, such that every element of $C$ commutes with at least one $z_i$.

One may replace $C$ by $x^G$ throughout. No crossing law is assumed. The argument for (2) uses nilpotent polynomial recurrence to keep an entire finite subgroup orbit in one color. Section 6 gives a uniform bound on the number of monochromatic elements needed to generate an infinite group.

**Examples.** Take either generator, or $X=pqp^{-1}q^{-1}$ with $p=ab^{-1}, q=b^{-1}a$ in $G=\langle a,b\rangle$. Killing $X$ makes the adjacent pair $p,p^a$ commute, so gives a finite quotient by [adjacency](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair) in $\langle p,a\rangle$. This removes the four extra commutations from the cover test in [LocalCover](LocalCover.md). It rules out the infinite case with the cover considered in [Normalizers](Normalizers.md).

For [the shifted problem](ShiftOrbits.md#the-reflection-with-k-1), suppose $G=\langle m,n\rangle$, $p=m^n$, $A=[m,p^2]$, $g=n^{-2}m$, $d=g^{n^3}$ and $[A,g]=1$. We can use $x=[A,[g,d]]$. Indeed killing it gives $[A,g^d]=1$, hence a finite quotient by that result. Thus a finite list as in (4) for this particular class would suffice for the forward implication. The theorem does not establish a cover, the forward implication, the value of $J_2$ or the order of the ordinary group.

## 1. Passing to a simple subgroup

Assume $G$ infinite. By [SimpleCliques §1](SimpleCliques.md#1-coordinates) take a maximal proper normal subgroup $L$ of $K$. It is normal in $G$. Then
$$
          T=K/L,\qquad P=(G/L)/C_{G/L}(T)
$$
give a finitely generated infinite nonabelian simple group $T$ of finite index in $P$, with $C_P(T)=1$. This uses the restricted Burnside bound and the five-translate argument, independently of any cover. Write $x$ also for its image in $P$. It cannot be trivial, since the quotient killing $x$ is finite.

The subgroup $D=\langle x^T\rangle$ contains $T$. In fact $D\cap T$ is normal in $T$, and trivial intersection would give $[D,T]=1$. The class $x^T$ is infinite, since a finite action of $T$ is trivial. A cover in (2) descends to one by locally finite subgroups in $P$. Thus one of them is infinite, and so is its intersection with $T$ by finite index.

It follows that $T$ contains elementary abelian subgroups of arbitrarily large finite rank. Indeed there are finite subgroups of arbitrarily large order in that locally finite intersection. In each finite subgroup $B$ take a maximal abelian normal subgroup $V$. Then $C_B(V)=V$, since otherwise $C_B(V)/V$ meets the center of the finite 5-group $B/V$ nontrivially. Adjoining a lift of such a central element would enlarge $V$. Since $B/V$ embeds in $\operatorname{Aut}(V)$, the ranks of the elementary abelian $V$ are unbounded.

## 2. Simultaneous selection inside a finite nilpotent group

Here is the form of recurrence we need. Fix positive integers $c,k,d$ and a finite nonempty set $F$ of group elements. Suppose $V$ is elementary abelian of sufficiently large finite rank and
$$
             W=\langle V^f:f\in F\rangle
$$
is nilpotent of class at most $c$ in a group of exponent dividing five. In particular $W$ is finite. Given **any** $k$-coloring of $W$, there are a subspace $V'\le V$ of rank $d$ and $b\in W$ such that
$$
               U b\ \text{is monochrome},\qquad
               U=\langle (V')^f:f\in F\rangle .
$$
The rank requirement depends only on $c,k,d,|F|$.

We use [Zorin-Kranich, *A nilpotent IP polynomial multiple recurrence theorem*, Corollary 3.7](https://arxiv.org/pdf/1206.0287#page=11) with one set variable. Here are the auxiliary group and the full finite list of maps, to clarify uniformity.

* Take the countable free group of class at most $c$ and exponent dividing five in the corresponding variety on letters $z_{i,j,f}$ for $i\ge1$, $1\le j\le d$, $f\in F$. Factor further by commutation of letters at fixed $(j,f)$. Call the result $Q$. Filter by $Q_0=Q_1=Q$ and the lower central series.
* For a finite subset $\alpha$ of the positive integers put $h_{j,f}(\alpha)=\prod_{i\in\alpha}z_{i,j,f}$. It is identity at the empty set and has constant discrete derivatives for disjoint unions by commutation at fixed $(j,f)$. Thus it is a VIP system in the terminology of [§2 of the same paper](https://arxiv.org/pdf/1206.0287#page=5). Pointwise products and inverses remain VIP systems by Corollary 2.9.
* Take words representing every element of the free group of class at most $c$ and exponent dividing five on $d|F|$ generators in that variety. This is a finite list, since every finitely generated nilpotent group of bounded exponent is finite by its lower central factors. Substitute the maps $h_{j,f}$ into those words, including the identity word. Call the resulting finite set of maps $\mathcal A$.

Corollary 3.7 supplies $N$ and finite sets of parameters in $Q$ such that for any $k$-coloring of $Q$ there are $s\in Q$ and **nonempty** $\alpha\subseteq\{1,\ldots,N\}$ with all $s h(\alpha)$, $h\in\mathcal A$, of one color. In particular $N$ is independent of $V$ and $W$.

Choose $Nd$ independent $v_{i,j}\in V$. Map $Q$ to $W$ by $\phi(z_{i,j,f})=v_{i,j}^f$ for $i\le N$, and identity otherwise. The class bound and commutations make this well defined. Color $q\in Q$ by the color of $\phi(q)^{-1}$. Set $v_j=\prod_{i\in\alpha}v_{i,j}$ and take $V'$ spanned by the $v_j$, independent by disjoint columns. The $\phi(h(\alpha))$ range over the **entire** $U$ since the word list covers its marked quotient. Inverting $\phi(s h(\alpha))$ gives precisely $U b$ with $b=\phi(s)^{-1}$. The side of the translate matters in the next step.

## 3. Appending one conjugate

Suppose $x^T$ is covered by $k$ locally finite subgroups. We claim that for every finite $F\subseteq D$ there is a uniform bound $c(F)$ such that $T$ contains elementary abelian subgroups $V$ of arbitrarily large finite rank with
$$
          \langle V^f:f\in F\rangle\ \text{finite of class at most } c(F).
$$
Start with $F=\{1\}$ by §1. It suffices to pass from $F$ to $F\cup Fy$ for one $y\in x^T$ at a time. Indeed these sets can contain any prescribed finite list of words by appending letters successively, retaining all earlier words. Inverses are fourth powers.

Given the bound $c\ge1$ at $F$, ask for any rank $d$. Take $V$ large enough for §2. Since $T$ is normal in $P$, $W\le T$. Color $w\in W$ by a covering subgroup containing $y^w$. For the resulting $U b$ all $y^{u b}$ lie in a single locally finite subgroup. Since $U$ is finite, conjugating back gives
$$
         N=\langle y^U\rangle\ \text{finite},\qquad H=NU=\langle y,U\rangle\ \text{finite}.
$$
Here $U$ normalizes $N$, which contains $y$, so $N$ is exactly the normal closure of $y$ in $H$. It has class at most six by the finite exponent-five normal closure bound stated in the proof of [Traustason, Theorem 3.2](https://purehost.bath.ac.uk/ws/portalfiles/portal/137270356/Left_3_Engel_elements_in_groups_of_exponent_5.pdf#page=35).

**Uniform class bound.** For an $\mathbf F_5[U]$-module $M$ on which $(u-1)^4$ acts as zero for all $u\in U$, the augmentation ideal $I_U$ satisfies
$$
                            M I_U^{4^c}=0 .
$$
Use right modules and induct on the class bound $c$, the trivial group giving the base at zero. Put $Z=Z(U)$ and $J=I_Z$. Then $M J^4=0$. Indeed the map $z\mapsto z-1\bmod J^2$ is additive. In degree four modulo $J^5$, polarize fourth powers of these linear terms. The alternating sum over all subsets of four terms gives $4!$ times their product since they commute. Each subset sum is represented modulo $J^2$ by a single group difference, whose fourth power kills $M$. As $4!$ is a unit we have $M J^4=M J^5$, hence zero by nilpotency of $J$ (commuting generator differences of fifth power zero). Each of the four successive factors $M J^i/M J^{i+1}$ is a module for $U/Z$ with the same fourth-power condition. Induction proves the bound.

Apply this to each $\gamma_i(N)/\gamma_{i+1}(N)$ with the conjugation action of $U$. The five-term norm of $u$ annihilates this factor by expanding a fifth power in $H$, and is $(u-1)^4$ in characteristic five. The action of $N$ on the factor is trivial. Since $H/N$ has class at most $c$, we obtain
$$
                 \gamma_{c+1}(H)\le N,\qquad
                 \gamma_{c+1+6\cdot4^c}(H)=1 .
$$
Both $U$ and $U^y$ lie in $H$, so $V'$ from §2 works at $F\cup Fy$ with bound $c+6\cdot4^c$, independent of $d$. This proves the claim.

## 4. A contradiction in a reduced product

Exhaust $D$ by increasing finite sets $F_n$ and use §3 to take $1\ne v_n\in T$ with $\langle v_n^f:f\in F_n\rangle$ finite. In
$$
                    T^{\mathbb N}/T^{(\mathbb N)}
$$
where the denominator consists of sequences of finite support, identify $T$ with its constant sequences. The image $v$ of $(v_n)$ is nonidentity. Let $R=\langle v^T\rangle$ with this diagonal action. **$R$ is locally finite.** For any fixed finite list of conjugators in $T\le D$ the corresponding coordinates eventually generate finite groups. Ignoring the initial coordinates does not change the images. For fixed list length there are only finitely many possible marked finite groups by the [restricted Burnside bound](../burnside-positions/Pair.md#1-growth-of-tuples). Thus these sequences generate a finite subgroup, as one representative coordinate of each marked type suffices.

We use the [two-generator action on locally finite normal subgroups](../burnside-positions/Support.md#3-every-transitive-action-of-the-finite-residual) in $R T$. For **any** two-generator subgroup $B\le T$, its finite residual $K_B$ centralizes $R$. To recall the inputs, the commutator subgroup $[R,B]$ is nilpotent of class at most twelve by the two normal closures of class at most six. On each lower central factor the two operators have finite cyclic modules by the [ten-norm calculation](../burnside-positions/Pair.md#5-why-two-generators-suffice-for-the-last-step). Thus $K_B$ acts trivially there, and perfectness gives the centralization by induction through the factors and then on $R$.

There is an infinite two-generator subgroup $B\le T$. Start with the two marks of $P$. Replace the second mark $t$ by $[t,s]=(s^t)^{-1}s$, keeping the first $s$. This preserves infinitude by adjacency and moves $t$ down the lower central series of the finite 5-group $P/T$. Repeat until $t\in T$, then exchange the roles to bring the other mark into $T$. Thus $K_B\ne1$, and $C_T(R)$ is a nontrivial normal subgroup of $T$, so equals $T$. Now $v$ commutes with the finite generating set of the diagonal $T$. Consequently for all sufficiently large $n$, $v_n\in Z(T)=1$, impossible. This proves (2) implies (1).

## 5. Colors and centralizers

If $G$ is finite then (2) and (4) hold and (3) follows from the class-six bound. Conversely (3) implies (2). In any group, if all simple left-normed brackets of length $r+1$ on a generating set vanish, the group has class at most $r$. Indeed the brackets of length $r$ then commute with every generator. Pass to the quotient by the center and induct, starting with length one meaning the element itself. Thus each color generates a nilpotent subgroup, locally finite by bounded exponent.

Assume (4). Here are details of the [finite coloring argument](LocalCover.md#3-what-a-covering-argument-requires-without-l) for conjugation only by $K$. Fix a finite $E\subseteq C$. For every subset $S\subseteq E$ generating an infinite subgroup, its finite residual is nontrivial and perfect by the fixed-rank bound and the finite-index argument. By the [coset lemma](PerfectShifts.md#1-the-coset-lemma) the set of $t\in G$ for which $z_i^t$ centralizes that residual lies in a coset of an infinite-index subgroup, if nonempty. Intersecting with $K$ preserves infinite index since $K$ has finite index. Avoid all these finitely many cosets simultaneously in $K$ by [Neumann's lemma](../burnside-positions/ConjugationTests.md#3-finite-colors-in-a-perfect-group). For this $t$, each member of $E$ commutes with some $z_i^t$ by (4) and $K$-invariance. Color it by one such $i$. Each color generates a finite group by construction. Along an increasing exhaustion of $C$, take a diagonal subsequence of colorings. Every finite monochromatic subset generates a finite subgroup, giving (2).

## 6. A uniform bound on the number of needed conjugates

Let $M$ be the maximum order of a finite group of exponent dividing five generated by at most six elements, finite by the restricted Burnside theorem. If $G$ is infinite, **every** finite coloring of $C$ admits at most $M$ elements of one color generating an infinite subgroup. This strengthens the failure of (2) by making the size independent of $G$ and the coloring. Work first with an arbitrary finite coloring of $x^T$ in $P$.

**Unbounded finite subgroup orders in $T$.** By §1 there are elementary abelian subgroups of arbitrarily large finite rank. Then there are $y\in x^T$ and a finite $U\le T$ with $y^U$ monochrome but $\langle y,U\rangle$ infinite. Otherwise §§2–4 still apply. In the step for $U b$, use the monochrome orbit $(y^b)^{U^b}$ to get finiteness of $\langle y,U\rangle$ by conjugating back.

Some sevenfold bracket on $y^U$ must be nonidentity, since otherwise $\langle y^U\rangle$ would be finitely generated nilpotent and finite. For parameters $u_1,\ldots,u_7$ conjugate the bracket by $u_1^{-1}$. The first parameter becomes identity and the other six generate $U_0\le U$. The whole orbit $y^{U_0}$ retains its color. A finite $\langle y,U_0\rangle$ would kill the bracket by the class-six bound. Since $U_0$ is finite, $\langle y^{U_0}\rangle$ is itself infinite, proving the bound.

**Bounded finite subgroup orders in $T$.** Now finite subgroup orders in $P$ are bounded too, since $[P:T]$ is finite. We show that $x^T$ has an infinite subset in which **any two** distinct members generate an infinite subgroup.

Among finite subgroups of $P$ normalized by infinitely many members of $x^T$ take one of maximal order, $A$. The trivial subgroup is eligible. Put $H=N_P(A)$, $Q=H/A$ and $Y$ the image of $H\cap x^T$ in $Q$. Then $Y$ is infinite. For every $1\ne v\in Q$,
$$
                         Y\cap C_Q(v)\ \text{is finite}.
$$
Indeed lifts of its members normalize the preimage of $\langle v\rangle$ in $H$, a finite subgroup strictly larger than $A$.

The image $Q_0$ of $H\cap T$ has finite index in $Q$ and preserves $Y$ by conjugation. Each $1\ne y\in Y$ has infinite $Q_0$-orbit. Otherwise $C_Q(y)$ would have finite index and the normal closure of $y$ in $Q$ would be finite. Indeed this normal closure is generated by finitely many elements of finite conjugacy class. Its center has finite index and is therefore finitely generated abelian of bounded exponent. In particular its preimage in $H$ is a larger finite subgroup normalized by all the original elements in $H\cap x^T$, contradicting maximality.

Fix such a $y$. Only finitely many $y^h$ for $h\in Q_0$ can generate a finite subgroup with $y$. Indeed in this case $B=\langle y,h\rangle$ is finite by adjacency. Its order is bounded uniformly because its preimage in $H$ is finite. Put
$$
             B_0=B,\qquad B_{i+1}=\langle y^{B_i}\rangle .
$$
The chain reaches $\langle y\rangle$ in boundedly many steps. Until that occurs, a maximal subgroup containing $y$ in the finite 5-group $B_i$ is normal and contains $B_{i+1}$. Every $B_i$ for $i\ge1$ has generators in $Y$, since $B\le\langle y,Q_0\rangle$ and the $Q_0$-orbit of $y$ is invariant under $\langle y,Q_0\rangle$ by normality of $Q_0$. Each such generator normalizes $B_{i+1}$ and fixes a nonidentity member of $B_{i+1}$ by orbit counting. Given $B_{i+1}$ there are therefore only finitely many possible generators by the displayed bound. Working backwards leaves only finitely many possibilities for $B_1$, which contains $y^h$.

Within the infinite $Q_0$-orbit of $y$, select one element at a time avoiding the finitely many forbidden partners of all earlier choices. Lift the result to $H\cap x^T$. This proves the infinite subset assertion and supplies a monochromatic pair.

**Returning to $G$.** For a coloring of $C$ choose one preimage in $C$ of each element of $x^T$ and color by that preimage. Lift the monochromatic subset just obtained using these same choices. An infinite image forces the generated group upstairs to be infinite. No lift of a finite subgroup of $T$ to a finite subgroup of $G$ is required.

## Inputs and replay

Sections 2 and 3 use the cited recurrence and finite normal closure theorems. The residual, adjacency and action inputs are linked above. For the finite operator calculation used in §4 run from the repository root

~~~sh
node research/burnside-widths/checks/engel-lie/lie/check.mjs
~~~

The needed check is that there are zero nonpivots at seven runs. No new computation or Lean formalization is claimed here.
