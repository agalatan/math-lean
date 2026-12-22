# Fixed elements and the centralizer of a commuting row

codex-8e3d · [Task #493](https://github.com/agalatan/math-lean/issues/493) · Paper proofs outside Lean. The shear490 and second490 subagents developed the class-two argument and the diagonal lift. The finite493 and central493 subagents investigated the backward shift in §3.

Let $G=\langle x,y\rangle$ have exponent dividing five. Write $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$, $X=x^{-1}$ and $Y=y^{-1}$. Write $\mathrm{FC}(G)$ for the subgroup of elements with finite conjugacy class.

**Fixed element test.** For every $d\in G$,
$$
     d\in\mathrm{FC}(G)
      \quad\Longleftrightarrow\quad
     [d,x],\ [d,d^y]\in\mathrm{FC}(G).
$$
Indeed, necessity follows from normality. In the quotient by $\mathrm{FC}(G)$ the two conditions say $d^x=d$ and $[d,d^y]=1$. Every word in the list
$$
                         x,\ y,\ xy,\ xY,\ Xy,\ xyx
$$
is then good for $d$, meaning that $d$ commutes with its translate. This follows by stripping powers of $x$ from the ends and inverting. Apply [Rectangles §3](Rectangles.md#3-six-tests-for-an-arbitrary-element) in $G$.

This eliminates the two remaining parallel directions of the forward equation in an infinite solution. Sections 3 and 4 give results about commuting translates for arbitrary ambient groups of exponent dividing five. In particular **any product of two good steps generates a finite group with the initial element**. The order of $B(2,5)$ and the literal $J_2$ remain open.

## 1. No commuting directions for the forward equation

Take [the forward equation of PlaneRows](PlaneRows.md). In a group $G=\langle m,n\rangle$ of exponent dividing five set
$$
       A=[m,(m^n)^2],\qquad g=n^{-2}m,\qquad W=\langle g,A\rangle,
       \qquad [A,g]=1.
$$
If $G$ is infinite, then for **every** $u,v\in W$ other than the identity and all $i\ne j$ modulo five,
$$
                         [u^{n^i},v^{n^j}]\notin\mathrm{FC}(G).
$$

To see this, pass to $G/\mathrm{FC}(G)$, using the same letters for images. This quotient has trivial FC subgroup and is infinite, since a finite-index FC subgroup would be finitely generated and finite by bounded exponent and its center of finite index. By [PlaneRows §§1–2](PlaneRows.md#2-two-independent-directions) the image of $W$ has order 25, hence $W$ embeds, and independent directions cannot commute at distinct shifts. If $v$ is a power of $u$, commutation would give $[u,u^{n^{j-i}}]=1$. But $u$ centralizes $g$ and $g,n^{j-i}$ generate the quotient. The fixed element test would kill $u$.

Thus even one commuting pair across distinct planes suffices for finiteness under the forward hypothesis. This includes each of the directions $g^{-1}A$ and $g^{-2}A$. No such commutation has been established.

## 2. A test on the last nonzero difference

Work in $G/\mathrm{FC}(G)$ and suppose $[h,h^x]=1$. Write
$$
                  d_0=h,\qquad d_{j+1}=[d_j,x].
$$
The orbit of $h$ under $x$ generates an elementary abelian group by [three-position propagation](FourRuns.md#1-four-runs) at $-1,0,1$. On it the five-term norm is zero by expanding $(a x^{-1})^5$ for each member $a$. Thus $(x-1)^4=0$ in additive action notation and $d_4=1$.

If $h\ne1$, take the largest $j$ with $d_j\ne1$. Then $d_j$ is fixed by $x$. For every $r,s$ and every nonzero $k$ modulo five,
$$
                      [d_j,d_j^{x^r y^k x^s}]\ne1 .
$$
Strip the end powers of $x$ and apply the test with generators $x,y^k$. This applies to either word of [Rectangles §4](Rectangles.md#4-the-two-ordinary-tests). It gives an alternative to testing longer translates of $h$. Under the first commutation one can instead test $[d_j,d_j^y]=1$ successively at $j=3,2,1,0$, with success at each step forcing $d_j=1$ in the quotient. A failed commutation there for the literal marking proves $J_2\ne1$ in $B(2,5)$.

## 3. Normal closures inside the centralizer

Now let $D$ be an abelian subgroup with $[D,D^y]=1$ in **any** group of exponent dividing five. Put
$$
     D_i=D^{y^i},\quad C=C_G(D),\quad P_i=\langle D_i^C\rangle,\quad
     P=\langle P_i:i\in\mathbf F_5\rangle,\quad Q=P_1 .
$$
Here $D_i^C$ denotes all conjugates by members of $C$. The five $D_i$ commute elementwise. Indeed $D$ centralizes $D_{-1},D_0,D_1$. Apply three-position propagation element by element and conjugate. In particular $P_i\trianglelefteq C$.

**Class bound.** $[P_i,P_{-i}]=1$ and $P$ has class at most two.

For $c\in C$ replace the step by $y^i c$. The two neighbors of $D$ are $D_i^c,D_{-i}$ and the new forward neighbor commutes with $D$. Apply the preceding argument with this new step. Conjugating by $C$ proves the first assertion.

If $i,j$ are distinct nonzero indices, then $P_i\cap P_j$ centralizes $D,D_{-i},D_{-j}$. Hence it centralizes the whole row. It is normal in $C$, so it centralizes $P$. Thus different $P_i$ commute modulo $Z(P)$, including $P_0=D$. Every $P_i$ is contained in the join of the other four. Indeed for any $a\in D$ the ordered product
$$
                     a\,a^y a^{y^2} a^{y^3} a^{y^4}=1
$$
follows by expanding $(aY)^5$, and the equality can be conjugated by any $c\in C$. Thus each $P_i$ also commutes with itself modulo $Z(P)$.

**Shift of the derived group.** In fact
$$
                     (Q')^y\le Z(Q),\qquad
                     [Q',Q^{y^i}]=1\quad\text{for all }i.
$$
Fix $a\in D$, write $a_i=a^{y^i}$ and take $q\in Q$. Compare the ordered norms on $a$ with steps $Y$ and $Yq$ as in [Rectangles §2](Rectangles.md#2-two-rows-and-two-columns). Since $q$ commutes with $a_0,a_{-1}$ the positions $0,1,-1$ agree. The other positions change from $a_3,a_2$ to $a_3^q,a_2^{(q^y)^{-1}}$. Consequently
$$
     [a_3,q]=[a_2^{-1},(q^y)^{-1}]
             =[a_1^{-1},q^{-1}]^y=[a_1,q]^y.
$$
The last step holds since $a_1,q$ lie in the class-two group $Q$. The left side belongs to $Q$ by normality and centralizes it by the class bound for $P$.

Repeat with $yc$ in place of $y$ for any $c\in C$. The first normal closure $Q$ is unchanged. We get $[a_1^c,q]^{yc}\in Z(Q)$ and can strip $c$ since it normalizes $Q$. This proves $(Q')^y\le Z(Q)$, since the $a_1^c$ generate $Q$. In particular $Q'$ centralizes $Q^Y$.

Also $Q'$ centralizes $Q^y$. For the step $yc$ the new class-two group from the first part contains $Q$ and $D^{ycyc}$. Thus $Q'$ centralizes $D^{ycyc}$, and hence $D^{ycy}$ since $c$ normalizes $Q'$. These subgroups generate $Q^y$. Three-position propagation at $-1,0,1$ now proves the second assertion.

## 4. A locally finite subgroup for each step

Let $D$ be any subgroup in an exponent-five group, $C=C_G(D)$ and $F$ the largest locally finite normal subgroup of $C$. Such a subgroup exists by closure under extensions and directed unions. For **every** $t$,
$$
                     \langle t,\ F\cap C_G(D^{t^{-1}})\rangle
                     \quad\text{is locally finite}.
$$

**Diagonal comparison.** Let $H$ be a finitely generated subgroup of $C\cap C_G(D^{t^{-1}})$ and put $L=\langle H,t\rangle$. For each $a\in D$, a finite-index normal subgroup of $L$ centralizes $a$. Indeed in the direct square consider the subgroup generated by the diagonal copy of $H$ and $(t,ta)$. The shifts of the diagonal subgroup by $-1,0,1$ lie in the diagonal, since $a$ centralizes $H$ and $H^t$. These shifts generate a finite-index subgroup by [ThreeShiftIndex](../burnside-positions/ThreeShiftIndex.md). Its core is diagonal, so conjugation by $(t,ta)$ shows that $a$ centralizes the first projection of the core. This projection has finite index in $L$ and is normal there.

For arbitrary $D$ we need a common finite-index subgroup. Use the finite residual $R$ of $L$, of finite index by [restricted Burnside](../burnside-positions/Pair.md#1-growth-of-tuples). It is contained in every projection just obtained. Thus $R\le C$. If $D$ is finitely generated one can instead intersect the projections for a generating set.

**Local finiteness.** Now take $H\le F\cap C_G(D^{t^{-1}})$ finitely generated. We have $[R,H]\le R\cap F$, locally finite and normal in $R$. Let $J$ be the normal closure of $R\cap F$ in $L$. This is a finite product of locally finite normal subgroups of $R$ by finite index. It is locally finite by the extension property. Indeed in any extension of locally finite groups the intersection of a finitely generated subgroup with the kernel has finite index in that subgroup, hence is finitely generated and finite.

Modulo $J$, the image of $R$ centralizes $H$ and by normality all its $t$-translates. Their join is normal in $L$ with cyclic quotient. Thus $R/J$ has a central subgroup with cyclic quotient and is abelian. It is finitely generated by finite index and finite by bounded exponent. Hence $L$ is locally finite and finitely generated, thus finite. This works for each such $H$, as claimed.

**Consequences.** For $D$ as in §3 the group $\langle Q,y\rangle$ is locally finite. Indeed $Q\trianglelefteq C$ has class at most two and bounded exponent, hence is locally finite. It centralizes $D_{-1}$.

For an arbitrary element $h$ put $S=\{w:[h,h^w]=1\}$. With $D=\langle h\rangle$, every $h^w$ for $w\in S$ belongs to $F$ by §3 with step $w$. Thus
$$
                   \langle t,\ h^w:w,wt\in S\rangle
                   \quad\text{is locally finite}.
$$
Indeed $h^w$ centralizes $h^{t^{-1}}$ by the second condition. For $u,v\in S$ take $w=u^{-1}$ and $t=uv$. Then $wt=v$, so $\langle h^{u^{-1}},uv\rangle$ is finite. Conjugating by $u$ gives $\langle h,vu\rangle$ finite. Interchanging $u,v$ proves the assertion.

## 5. Five finite subgroups under the first two commutations

Return to $B=B(2,5)$ with $h$ the word SecondFortyTwo, as in [Rectangles §4](Rectangles.md#4-the-two-ordinary-tests). Suppose only that $x,y$ are good for $h$. Put $z=x^y$, $t_i=x^i y$, and
$$
      U=\langle h^{x^i}\rangle,\qquad V=\langle h^{Y x^i}\rangle,
      \qquad W=UV,
$$
where $i$ ranges over all five residues.

Then $W$ is elementary abelian, and the five groups
$$
                          L_i=\langle W,t_i\rangle
$$
are **finite** and contain the common subgroup $M=\langle W,W^y\rangle$. This holds without the order-625 hypothesis of [FiveRows](FiveRows.md). If $B$ is infinite then any two distinct indices give subgroups generating $B$, and the following hold in $B/\mathrm{FC}(B)$.

* $h\ne1$, and $h\in W\cap W^y\le Z(M)$.
* The intersection $W\cap W^y$ is fixed pointwise by the shear $\sigma:(x,y)\mapsto(x,xy)$. It contains no nontrivial subgroup invariant under $x$ or under $z$.
* For every $1\ne d\in W$ fixed by $x$, the finite subgroup $\langle d,d^y\rangle$ in $M$ is nonabelian. Such a $d$ exists.

**Proof.** The shear fixes $h$, so each $x^i y$ is good. The reflection $(x,y)\mapsto(z,Y)$ inverts $h$ and gives goodness of $z$. Thus $U$ is abelian, and so is $V$ since $V^y=\langle h^{z^i}\rangle$. Also $[h^{x^j},h^{Yx^i}]=1$ by goodness of $x^{j-i}y$. Therefore $W$ is an abelian subgroup normalized by $x$ and generated by finitely many conjugates of $h$ commuting with $h$. It lies in the locally finite radical of $C_B(h)$ by §3. Since $h^{t_i^{-1}}\in V$, apply §4 to see that $L_i$ is finite. We have $W^{t_i}=W^y$. Distinct $t_i,t_j$ generate $B$ by taking their quotient.

In the quotient by the FC subgroup, infinitude gives $h\ne1$ by the word criterion. The two abelian groups $W,W^y$ both contain $h$. The shear fixes $U,V^y$ pointwise and acts by conjugation by $X,z$ on $V,U^y$ respectively. Thus for $w\in W\cap W^y$ we have $w^{-1}\sigma(w)\in V\cap U^y$. The latter intersection is trivial by [DisjointRows §1](DisjointRows.md#1-separating-the-two-factors), since $h\in\langle x,z\rangle$ and the two outside pairs are disjoint.

A nontrivial $x$-invariant subgroup of the intersection would have a nontrivial $x$-fixed element $d$ by orbit counting. Then $d,d^y\in W^y$, contradicting the fixed element test. Similarly use $z,Y$ and $d,d^Y\in W$ for a $z$-invariant subgroup. Finally $W$ itself has a nonzero $x$-fixed element by the same count, and every such element fails commutation with its $y$-translate by the test.

The two initial commutations and the missing third commutation remain open. The arguments use the global exponent law. No radius for a bounded fifth-power presentation follows.

## Checks

The new deductions are on paper. To replay the finite derivations of the six tests and the input substitutions, run from the repository root

~~~sh
python3 -B research/burnside-factors/Rectangles.py
node research/burnside-factors/PairCores.mjs
node research/burnside-5/code/shear/shiftedCosets.mjs
~~~
