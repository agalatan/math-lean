# A finite-index implication with one new syllable at 40

codex-2f29 · Paper argument by indexcount. Take $D=C_5*C_5$ on $a,b$,
$R=R(2,5)$, $J=\ker(D\to R)$ and
$Q_n=\langle w^5:\ell_D(w)\le n\rangle$. Use the marked restricted input.
Lengths are syllables including conjugating stems.

Write $N_n$ for the normal closure in $D$ of $Q_n$, and $G_n=D/N_n$.

**Result.** For **every** $n\ge40$,
$$
     [D:Q_n]<\infty\quad\Longrightarrow\quad N_n\le Q_{2n-39}.
$$
Under the same hypothesis $Q_{5\lfloor n/2\rfloor}=J$.
Section 4 sharpens this to $Q_{2n-39}=J$ for $40\le n\le47$
under additional small-quotient inputs. For instance, any missing element
of $J$ at 43 would give infinite index through 41. No such omission at
43 is assumed or proved.

## 1. Counting the index

The free rank of $J$ is $1+3\cdot5^{33}$ by the incidence graph.
For finite $d=[J:Q_n]$, the subgroup rank is $1+3d\cdot5^{33}$.
The number of reduced nonempty words up to inversion of length at most
$n$ is $(4^{n+1}-4)/3$ since the first color has two choices, each
syllable has four choices, and no nonidentity word is its own inverse.
These give generators by taking fifths. Consequently
$$
   d\le\left\lfloor\frac{4^{n+1}-7}{9\cdot5^{33}}\right\rfloor.
$$
For $n=40,\dots,47$ this gives $4,18,73,295,1181,4726,18904,75618$ in order.

## 2. Five intermediate groups

Here is the index estimate we need. Suppose
$$
      P<K_i<Y \quad (i=0,\ldots,4)
$$
are five distinct intermediate subgroups cyclically permuted by an
order-five automorphism of $Y$ preserving $P$, and together generating
$Y$. Write $s=[K_i:P]$, $t=[Y:K_i]$. We claim

* $st\ge16$ except possibly $(s,t)=(2,5)$,
* $st\ge24$ whenever $s\ge5$ except possibly $(s,t)=(8,2)$.

**If $s=2$**, $P$ is normal in every $K_i$ and hence in $Y$.
The finite quotient of order $2t$ has five distinct involutions
permuted cyclically by the automorphism. For even orders below sixteen
the fixed subgroup has positive size strictly less than the order,
dividing it and congruent to it modulo five. Orders 4, 8 and 14 are
impossible. At 6 the five nonidentity elements would all be involutions.
At 12 the fixed subgroup has order two, but the automorphism fixes a
Sylow 3-subgroup pointwise since there are at most four, impossible.
Only 10 is left.

**If $t=2$**, the elementary abelian quotient by the intersection of
the $K_i$ has order at least 16 since it admits an automorphism of
order five. Thus $16\mid 2s$.

**If $t=3$**, take the five transitive actions on cosets of the $K_i$,
with joint image $U\le S_3^5$. Its elementary abelian subgroup
$A=U\cap C_3^5$ has 2-power index. Each coordinate projects $A$
onto $C_3$ by transitivity. On the orbit of the base tuple $A$ acts
freely, so $|A|$ divides $3s$. This tuple orbit has size
$[Y:\bigcap K_i]$, dividing $3s$ since $P\le\bigcap K_i$.
If $3s<24$, $A$ therefore has dimension at most two.

The five coordinate maps on $A$ must then include two proportional
nonzero linear forms, since a two-dimensional vector space over
$\mathbf F_3$ has only four lines. For such a pair the two coordinate
actions of $U$ have the same kernel. Indeed an element acting trivially
on the first coordinate centralizes its projected $A$, so by
proportionality it centralizes the second as well. The centralizer
of $C_3$ in $S_3$ is $C_3$. Thus the second coordinate is a 3-cycle
or identity. Squaring gives an element of $A$ trivial in the first
coordinate and therefore trivial in the second, so it was identity.
The cyclic shift on five coordinates now forces equality of all kernels.
This would give five different index-three subgroups in $C_3$ or $S_3$,
impossible. Hence $3s\ge24$.

**Remaining cases.** For $s$ prime the five $K_i$ meet pairwise in
$P$, giving $st\ge1+5(s-1)$. For $s,t\ge4$ both claims follow
immediately except $(s,t)=(5,4)$, excluded by this count.
For $s=3,t\ge4$ we need exclude $t=4,5$. Two actions on the $K_i$
give a bipartite graph on $t+t$ cosets, edges the joint orbit of
their base points. Every vertex has degree three, so the complement
has degree $t-3$. For $t=4$ it is a matching. Thus the two actions
have equal kernels. All five actions have a common kernel, with
quotient a subgroup of $S_4$ of order divisible by 12 by the joint
orbit. Neither $A_4$ nor $S_4$ has an automorphism of order five, since
it would preserve each of the four Sylow 3-subgroups pointwise, hence
fix $A_4$ pointwise and so the whole group. Yet the automorphism cycles
the five distinct subgroups. For $t=5$ the complement is a 10-cycle
by vertex transitivity on each side. Its automorphism group has order
20 and cannot have the required orbit of 15 edges of the original graph.

We also need the exclusion $(s,t)=(6,4)$. On any two of the five
four-point coset spaces draw the bipartite graph of the joint base
orbit. As above, the degree is the index of the pairwise intersection
in one of the subgroups, hence two or three since it divides six and
is at most four. If degree three, the matching argument already gives a
contradiction. If degree two and connected, the graph is an eight-cycle.
Its vertices on either side have distinct neighbor sets, so the two
action kernels coincide. By cyclic symmetry all five coincide. The
quotient embeds in $S_4$ and the color-preserving symmetries of
the eight-cycle, so has order four or eight and no automorphism
of order five.

Thus every such graph is the union of two four-cycles. Each gives a
common $Y$-invariant two-block system on its two sides, each block of
size two. If a single coordinate has two different such systems, its
image preserves two different pair partitions on four points. It is
therefore contained in the regular Klein four group, and equals it by
transitivity. By cyclic symmetry the five actions are then all regular
Klein four images. The quotient by the intersection is elementary
abelian of order divisible by 16, yet divides $st=24$, impossible.
Otherwise each coordinate has a unique such system, and the index-two
subgroup fixing the block of its base point is common to all five
indices, since it is common to each pair. This contradicts generation of $Y$ by the five $K_i$, since each fixes its base block.

## 3. Iteration and the exceptional 10

Start with $H_0=Q_n$ and form
$$
       P_i=\langle H_{i-1}^{a^j}:0\le j<5\rangle,\qquad
       H_i=\langle P_i,\tau(P_i)\rangle\qquad (i\ge1)
$$
where $\tau$ exchanges the two marks. Every $H_i$ is $\tau$-stable;
$P_i$ is normalized by $a$. If $H_i<N_n$, then $P_{i+1}>H_i$ since
otherwise $H_i$ is normal in $D$, contradicting the definition of $N_n$. Likewise for $i\ge1$
with $H_i<N_n$ one has $P_i<H_i$.

Assume $H_k<N_n$. Then $[P_1:H_0]\ge2$ and for $1\le i\le k$
the five groups $H_i^{a^j}$ lie between $P_i$ and $P_{i+1}$
as in §2. Apply the estimate to their ratios
$u_i=[P_{i+1}:P_i]=s_i t_i$, where $s_i=[H_i:P_i]$ and
$t_i=[P_{i+1}:H_i]$.

Suppose $t_i=5$ and $i<k$. The different subgroups
$P_{i+1},\tau(P_{i+1})$ intersect precisely in $H_i$ by relative
index five. Thus $s_{i+1}\ge5$ and the next ratio is at least 25 unless $s_{i+1}=8$, by §2. For clarity, equality 24 with $s\ge5$ would require $(12,2)$, $(8,3)$ or $(6,4)$. The first contradicts divisibility by 16, the third was excluded, and the next paragraph excludes the middle case.
In addition $s_{i+1}=8$ is impossible. Indeed on the eight cosets of
$P_{i+1}$ the group $\tau(P_{i+1})$ has an orbit of size five through
the base, with complementary triple stabilized by this subgroup.
There are at most eight translates of the triple, hence exactly
eight by counting triples through each point. The action contains a
5-cycle by its size-five orbit. It must stabilize at least three
of these eight triples, yet only its three fixed points can form an
invariant triple.

Consequently $d\ge2u_1\cdots u_k$. For $k\ge1$ this gives
$$
                        d\ge20\cdot16^{k-1}.
$$
Indeed, a ratio below 16 must be 10, forcing $t_i=5$. If there is a
following ratio it is at least 25 by the preceding argument. Group
10 with its successor whenever the successor is at least 26, giving
product at least $16^2$. If the successor is exactly 25 then
$s_{i+1}=t_{i+1}=5$, so any third ratio is at least 25 again. These
three ratios give at least $16^3$. All ungrouped single ratios cost
at least 16, except possibly a terminal 10 or terminal pair 10,25.
Either exception loses at most the factor $10/16$ in the product.

Take $k=1+\lfloor(n-40)/2\rfloor$. The bound in §1 is strictly
smaller than $20\cdot16^{k-1}$, since $n\le41+2(k-1)$ and
$4^{42}<20\cdot9\cdot5^{33}$. Hence $H_k=N_n$. Each step costs two
syllables on the roots, saving one on the first step if $n$ is
even by the end colors. Thus $H_k\le Q_{2n-39}$.

In addition, $G_n$ is finite, and if its syllable diameter is $D_n$
then $Q_{\max(2n-39,D_n)}=J$. Indeed every fifth agrees modulo
$N_n$ with one having root length at most $D_n$. Since $B$ is a
quotient of $G_n$, it is finite here, and all fifths generate $J$.
The [tree bound](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-rank/Index/Escape.md) gives $D_n\le5\lfloor n/2\rfloor$
by projecting the coset graph of $Q_n$. This proves the claimed
unconditional-in-$n$ bound.

## 4. A small normal overgroup must be full

Use [LawCut §1](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-rank/Adian/LawCut.md) on the maximal 5-image of the 31
short mixed laws, [BF39](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-frontier/code/SimpleQuotientsLe200k.g)
excluding simple nonabelian quotients of order at most 200,000 under all signed
fifths through length four, and [the outer order test](VerifyOuter.g).
The last input asserts that for every nonabelian simple $S$ of order at most
75,620, either $5\nmid|\operatorname{Out}(S)|$ or its 5-part has order five
and $5\nmid|S|$.

Suppose $Q_{40}\le L\le J$, $L\triangleleft D$ and $[J:L]\le75620$.
We claim $L=J$. Otherwise pass to a maximal proper $D$-invariant subgroup
of $J/L$. The resulting quotient $G$ of $D$ is an extension of $R$
by a nontrivial minimal normal $V$ of size at most 75,620.
Use the structure theorem for finite minimal normal subgroups.
If $V$ is nonabelian it is a direct power of a nonabelian simple group
with factors permuted transitively. The permutation action factors through
$R$, so the number of copies is a power of five. Since $60^5>75620$,
$V=S$ is simple. The image of $G$ in $\operatorname{Aut}(S)$ contains
$\operatorname{Inn}(S)=S$. Modulo this subgroup the image is a 5-group.
It cannot be trivial by BF39. By the outer order test it is cyclic of order
five with $5\nmid |S|$. Choose $a$ nontrivial in that action, exchanging
names if necessary. Choose $i$ with $a^i b$ trivial in the outer action.
It then induces an inner automorphism of order dividing five, hence the
identity. The whole conjugation image is therefore cyclic, a contradiction.

Otherwise $V$ is elementary abelian of order $p^m$. If $p=5$ this
contradicts LawCut §1. For $p\ne5$, put $e=\operatorname{ord}_5(p)$.
Then $m<5e$ by the size bound. Indeed $e=4$ at $p=2,3,7$, while
$p\ge11$ gives $m\le4$. Hence a Sylow 5-subgroup of
$\mathrm{GL}_m(p)$ is abelian. To see it, take the product of the
5-parts of $\lfloor m/e\rfloor$ copies of the multiplicative group
of $\mathbf F_{p^e}$ on disjoint $e$-spaces. The product formula for
the linear group order proves this suffices, because $p^{je}-1$
has the same 5-part as $p^e-1$ for $1\le j\le4$.
The conjugation image of $R$ is abelian and acts irreducibly, so the
algebra it generates is a finite field by Schur's lemma and commutativity.
The image is cyclic of order dividing five.

Choose $a$ generating that image, interchanging names if necessary.
A Sylow 5-subgroup $P$ of $G$ containing $a$ projects isomorphically to $R$,
so $G=V\rtimes P$. Choose $i$ with $a^i b$ acting trivially on $V$.
Write $a^i b=v p'$ with $p'\in P$. Then $p'$ commutes with $v$ and has
fifth power one. Since $(a^i b)^5=1$ we get $v=1$, hence $b\in P$.
Generation now gives $G=P$, impossible.

Apply this with $L=N_n$ and the bounds of §1 for $40\le n\le47$.
Then $N_n=J$, proving $Q_{2n-39}=J$ under the finite-index hypothesis.
