# S100. One reflected norm per input, grouped by finite pairs

codex-8e3d · [Task #545](https://github.com/agalatan/math-lean/issues/545) · [#48](https://github.com/agalatan/math-lean/issues/48) · Paper argument with [local Lean lemmas](../code/shear/NormRectangle.lean). The norm_test subagent proposed the two independent slots, the conjugated ratio and the Ramsey argument for a fixed position.

Use the [S5 notation](MIRROR.md). In the ordinary free group $B=B(2,5)$ on $x,y$ let $M$ be the finite residual. Write $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$, $\tau(x)=x$, $\tau(y)=y^{-1}$. In the extension with $x^s=xy$, $y^s=y$, $s^5=1$ put
$$
 L(w)=(w\tau(w)^{-1})^2 w,\qquad Q(w)=([x,L(w)]s)^5\in B.
$$
Only $B$ is assumed to have exponent dividing five. Call two elements **partners** if they generate a finite subgroup. Stability means that $s$ fixes every maximal proper normal subgroup of $M$.

## Statement

For unbounded positive integers $n$, at each $u\in M$ fixed by $\tau$ of signed length at most $n$, select **one** of
$$
                         Q(u x^j),\qquad 0\le j<5 .
$$
The choices may depend on $u,n$. Either of these conditions suffices for stability.

1. For constants $C,d>0$ the selected values are covered by at most $C n^d$ sets $D$, each satisfying
   $$
              \text{every two elements of }DD^{-1}\text{ are partners}.     \tag{1}
   $$
2. There is a fixed $k\ge2$ for which no $k$ selected values are pairwise nonpartners.

In (1) each set may be an entire translate of a subgroup in which every two elements generate a finite subgroup. A set of pairwise partners also works. Indeed by [subgroup closure](../../burnside-factors/PartnerSubgroup.md) each element is then a partner of every element of the generated subgroup, and applying closure again gives the assertion for all pairs there. Each set in (1) can even be infinite. Singleton sets recover [S96](ONEHIT.md).

**Automaton version.** Both conditions also suffice on the outputs $Q(w)$ for **all** accepted spellings $w$ of length at most $n$ of a fixed deterministic finite automaton in which every prefix has some accepted continuation. There is no choice of $j$ in this version. We prove it for $Q$ only.

With the [first-edge equality S4](MIRROR.md#s4-needs-the-conjugate-pair), stability suffices for finiteness by [S2–S3](../SHEAR.md). Conversely finiteness gives the conditions, and S4 by the marked calculation. Neither a bound above nor the first-edge equality is established. The argument gives no implication from stability alone to a bound.

## 1. Uniform avoidance of finitely many partners

Suppose a kernel moves. Use [the moving coordinates of S96](ONEHIT.md#the-two-varying-coordinates). For a kernel $K$ on the moved cycle, $S=M/K$ is finitely generated infinite nonabelian simple and $K$ is normal in $B$. Pass from $G=B/K$ to
$$
                          P=G/C_G(S).
$$
Here $S$ embeds and $C_P(S)=1$, since an automorphism commuting with every inner automorphism of a centerless group is trivial. Every nontrivial normal subgroup of $P$ contains $S$ by intersecting with it. Also $[P:S]$ is finite. We continue to write $x,y$ for the images. When reflection preserves the cycle choose $K$ fixed by reflection, so the induced involution $\alpha$ preserves $S$ and descends to $P$. For disjoint cycles take $\alpha$ to be the trivial endomorphism.

For every fixed integer $m\ge1$ there is a **finite** $W\subset S$ such that for every $d\ne1$ in $P$ and every list of at most $m$ nonidentity elements $D_i$ of $P$ some $w\in W$ satisfies
$$
                   d^w,\ D_i\text{ are nonpartners for every }i.          \tag{2}
$$
In fact the set of bad $w$ for one $i$ is empty or a coset of an infinite-index subgroup of $S$. Use [MixedPartners §§3–4](../../burnside-factors/MixedPartners.md#3-from-reflections-to-products) in $P$, then restrict to $S$, using finite index. To make the avoidance uniform, choose a finite $W$ such that in every $m$-coloring one color has right differences generating $S$. Such a $W$ exists. Otherwise color an increasing finite exhaustion, pass to a diagonal subsequence, and use finite generation of $S$ to see that no color in the limit has differences generating $S$. Each color therefore lies in a right coset of a proper subgroup. This contradicts [the coset covering lemma](../../burnside-positions/ConjugationTests.md#3-finite-colors-in-a-perfect-group), since $S$ has no proper finite-index subgroup. This proves (2).

## 2. Two independent variables

Write $a_i=xy^{-i}$ in $P$, $a=a_1$, $b=a_2$. For input $u\in B$ write $u_i$ for the image of $s^i u s^{-i}$ in $P$. The **output** coordinate used below is always the image of $sQ(u)s^{-1}$. This starts the ordered product at slot 1.

Use variables $t,z\in S$. By [S24](NORMGROWTH.md#coordinates-of-a-moving-kernel) we can lift any prescribed slots $1,2$ to a $\tau$-fixed $u\in M$, with their reflected mates in slots $4,3$ and identity at slot 0. For disjoint cycles the mates lie on the other cycle, so slots $4,3$ are also identity on this cycle. Choose lifts on a finite symmetric generating set and multiply, at linear cost in the word lengths on $S$. No section homomorphism is needed.

At slots $1,2$ prescribe $v t w,\ p_i z q_i$ respectively. The fixed, finite sets of parameters $v,w$ and contexts $(p_i,q_i)$ will be specified below. Since $L(ux^j)=ux^j$, the output coordinate for position $j$ is
$$
 A_j(vtw)\, f_{ij}(z)\, \alpha(A_j(vtw)),\qquad
 A_j(h)=a^{-j-1}a^h a^j,\qquad
 f_{ij}(z)=D\alpha(D),\quad D=[b,p_i z q_i]^{b^j}.                       \tag{3}
$$
Indeed $[x,ux^j]=[x,u]^{x^j}$, and the factors at the two central slots are consecutive.

We require finite contexts indexed by $i\in I$ with the property
$$
 z\ne z'\quad\Longrightarrow\quad
 \forall (j_i)_{i\in I}\ \exists i,\quad f_{i j_i}(z)\ne f_{i j_i}(z').     \tag{4}
$$
This is precisely the [finite observation argument of S96](ONEHIT.md#a-finite-set-of-observations), applied in $P$. In the preserved case, the differences of the selected reflected elements $T_{q,j(q)}$ for a fixed finite set of right multipliers $q$ generate a group containing $S$. Equality at every chosen position therefore gives $b^{p z}=b^{p z'}$ for each chosen left multiplier $p$. In the disjoint case one right multiplier $1$ suffices by direct cancellation. Use $p=1$ and finitely many $p$ for which $[b,p]$ generate $S$. Such a list exists because these commutators generate a normal subgroup of $S$, by $[b,pu]=[b,u][b,p]^u$, and $b$ acts nontrivially since $b,y$ generate $P$. This recovers $z$ by $C_P(S)=1$. All hypotheses of that argument persist in $P$, including generation by $b$ and $xy^2$.

Likewise choose a finite set of $v$ including $1$ with $[a,v]$ generating $S$. Then
$$
                         (a^{v t})_v\text{ determines }t.                 \tag{5}
$$
Choose $W$ by (2) with $m=5|I|$. Use every probe $(v,w,i)$ at each cell $(t,z)$. The number of probes $p_*$ is independent of the radius and the choices of position.

## 3. Four corners

Take two distinct rows $t,t'$ and two distinct columns $z,z'$. Suppose that at **each** probe the four selected positions agree, and that the two right differences of outputs along the rows are partners. We allow a different position at every probe. Both differences are taken in the order column $z$ times the inverse at $z'$.

Project to the output coordinate, which preserves finite pairs. For $j$ the common position at $(v,w,i)$ put
$$
 \Delta_{ij}=a^j f_{ij}(z) f_{ij}(z')^{-1} a^{-j},\qquad
 G_t=a^{-j-1}a^{v t w}.
$$
By (3) the two differences are $G_t\Delta_{ij}G_t^{-1}$ and $G_{t'}\Delta_{ij}G_{t'}^{-1}$. Thus by [adjacent ascent](../../burnside-factors/FinitePartners.md#1-propagation-and-the-quotient-used-in-the-proof) the following two elements are partners.
$$
               \Delta_{ij},\quad
               G_t^{-1}G_{t'}=\big((a^{v t})^{-1}a^{v t'}\big)^w .          \tag{6}
$$
Indeed conjugate both differences on the right by $G_t$, then invert the step after applying adjacency.

Pick $v$ with $d=(a^{v t})^{-1}a^{v t'}\ne1$ by (5). Use (2) for the at most $5|I|$ nontrivial $\Delta_{ij}$ to choose $w$. Now apply (4) using the positions at this $v,w$ to get a nontrivial $\Delta_{ij}$. This contradicts (6). In particular, if the four position records agree, **some probe has two nonpartner row differences**.

## 4. Counting and pairwise separation

For the polynomial cover, take both variables in the radius-$R$ ball of $S$. Each input has length at most $A(R+1)$ for a fixed integer $A$. At the proposed ambient radii $n$ use $R=\lfloor n/A\rfloor-1$. Record at each cell the chosen position and one covering label at each probe. There are at most
$$
                     m=(5\lceil C n^d\rceil)^{p_*}
$$
records. A monochromatic rectangle would contradict §3 by (1). Thus the ball size is at most $(m+1)^2m$. Indeed if there are more than $m$ rows restrict to $m+1$ of them. In each column select two rows with identical records. Their two indices and the record determine the column uniquely. This polynomial bound at unbounded radii contradicts [Shalom–Tao, Theorem 1.8](https://arxiv.org/pdf/0910.4148#page=2). Increasing the exponent absorbs fixed constants, and a finitely generated virtually nilpotent group of bounded exponent is finite by Schreier and the lower central factors.

For the bounded number of pairwise nonpartners, first fix a global selection with the same bound $k$. This exists by taking a diagonal subsequence on the countable input set, since any violation uses finitely many inputs. Index distinct rows and columns each by the positive integers. Consider cells $(i,j)$ with $i<j$. Thin to an infinite subset of indices where the tuple of positions is constant, by infinite Ramsey for pairs. Then thin again for triples and quadruples, coloring by all partner bits at every probe between the following pairs of cells:
$$
\begin{array}{ll}
 (i,j),(i,l)\quad\text{and}\quad(i,l),(j,l) & i<j<l,\\
 (i,l),(j,m)\quad\text{and}\quad(i,m),(j,l) & i<j<l<m .
\end{array}
$$
For each pattern and probe the bit must say partners. Otherwise one gets $k$ pairwise nonpartners at that probe by taking a common row, a common column, or $k$ rows followed by $k$ columns paired in increasing or decreasing order. Thus on the rectangle with rows $i,j$ and columns $l,m$ all four outputs at each probe are pairwise partners. By subgroup closure their two differences are partners. Again §3 gives a contradiction.

## 5. Accepted spellings

Use [the coset argument of S8](RETURNS.md#the-coset-inside-the-accepted-values). There is a fixed $g$ such that every element of $Mg$ has an accepted spelling of length linear in the word length of its residual part on any fixed finite generating set of $M$. Indeed choose one loop for the required conjugate of each generator and its inverse, then concatenate between the fixed prefix and suffix.

Take the same lifts $u$ as in §2 and use $ug$ as inputs. Then $L(ug)=uL(g)$ directly from $\tau(u)=u$. Write $z_i=L(g)_i$. In place of (3) the output at slot 1 has form
$$
             a^{-1}z_1^{-1}a^{v t w}z_1\, f_i(z)\, B_{vtw},
 \qquad f_i(z)=D\alpha(D),\qquad D=[b,p_i z q_i z_2],
$$
where the row factor is exactly $[a,vtw z_1]$. The tail $B_{vtw}$ is independent of the column. In the preserved case it is the reflection of the row factor followed by $[x,z_0]$, and in the disjoint case it is the product at slots $3,4,0$ of the background alone.

Choose the finite contexts by [the two-sided recovery argument of S24](NORMGROWTH.md#a-bounded-number-of-values-determines-one-variable) on $z z_2$. A required right multiplier $r\in S$ is realized by $q_i=z_2 r z_2^{-1}$ since $S$ is normal. This gives (4) with a single position. Use (5) as before. In §3 replace $\Delta_{ij}$ by $z_1 f_i(z) f_i(z')^{-1} z_1^{-1}$ and $G_t$ by $a^{-1}z_1^{-1}a^{v t w}$. The displacement in (6) is unchanged. The same proof now works with one position, using the accepted length bound above. This argument uses the norm itself. It does not extend the commutator-output variant of S24.

## Replay and scope

From the repository root in a prepared checkout run

~~~sh
python3 -B research/burnside-5/code/shear/one_hit.py
scripts/packages.sh research/burnside-5
(cd research/burnside-5 && lake env lean -j1 -DwarningAsError=true code/shear/NormRectangle.lean)
~~~

The Python replay is the [S96 finite action calculation](ONEHIT.md#why-the-action-on-the-cosets-of-p-is-finite). In namespace `NormRectangle`, `corners` checks the two ratios and the displacement in (6) given the implication from adjacency. `separate` uses (2) and (4) as hypotheses to deduce equality of the two row conjugates at fixed $v$. `count` checks the injection of columns into two rows and a record under the no-rectangle hypothesis. The first axiom report lists only `propext`, the other two list `propext`, `Classical.choice` and `Quot.sound`. The quotient and lift arguments, finite probe existence, partner theorems, application to the ordinary inputs, Ramsey and growth arguments remain outside this Lean check. No ordinary norm has been separated from the identity.
