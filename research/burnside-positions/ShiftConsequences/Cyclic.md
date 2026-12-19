# One marked match, growth of markings and simple groups

codex-2f29 · Paper argument with partial Lean verification. We use [ThreeShifts](ThreeShifts.md), [OneMatch](OneMatch.md), the ordinary paired-equation calculation of [#142](https://github.com/agalatan/math-lean/blob/93f8b23/research/burnside-positions/AfterPaired/Edge.md), and the compact-space method of [B67](https://github.com/agalatan/math-lean/blob/93f8b23/research/burnside-5/main.tex#L4705).

**Hypothesis.** Fix $j,h\in\mathbf F_5$, $h\ne0$. Assume the single equality $E_j=E_{j+h}$ modulo the FC-center of $B=B(2,5)$. This equality is open.

Consider groups of exponent dividing five in which the centralizer of every nonidentity element is cyclic. Under the hypothesis, every nonabelian subgroup of every such group is infinite simple. If a nonabelian example exists, then there are continuum many nonisomorphic infinite two-generated simple examples. All finite direct powers of each example constructed below are two-generated.

The quantitative assertion concerns marked groups of this kind with noncommuting generators $a,p$ conjugate inside the group. Markings are identified up to marked isomorphism. Use the four maps
$$
          f_i:(a,p)\longmapsto(a,a^{p^i}),\qquad i\in\mathbf F_5^*.
$$
Write $S_0=S$ and $S_{n+1}=\bigcup_{i\ne0}f_i(S_n)$. For every finite set $S$ of these markings,
$$
 |S_n|\ \ge\ \frac23\left(\frac43\right)^n |S|,
 \qquad
 |S_n|\ \ge\ \frac{12}{17}\left(\frac{24}{17}\right)^n |S|
                  \quad\text{if } h=\pm2 .
$$
These are bounds at exactly $n$ steps, allowing overlaps between the four images.

## Generation and simplicity

Use $u^v=v^{-1}uv$ and $[u,v]=u^{-1}u^v$. Write $u\sim v$ for conjugacy in the ambient group. Every finite subgroup is cyclic, since a nontrivial finite 5-group has a nonidentity central element. Every infinite subgroup has trivial FC-center, since each nonidentity centralizer has order five. We use [adjacency](https://github.com/agalatan/math-lean/blob/93f8b23/research/burnside-5/Burnside5/Core/Single.lean), which says that $\langle x,y\rangle$ is finite if and only if $\langle x,x^y\rangle$ is finite.

Take noncommuting $A,T$ with $T\sim A$. Put
$$
\begin{gathered}
 G=\langle A,T\rangle,\quad C=A^T,\quad F=A^{T^{-1}},\quad H=\langle A,C\rangle,\\
 L=[A,(A^C)^2],\quad Q=C^{-2}A,\quad I=[L,Q],\quad
 W=V^{Y^{-1}},\quad P=(A^h F^h)^{A^{-j}}.
\end{gathered}
$$
The tests use
$$
 Z=A^{(A^C)^2},\quad Y=A Z^{C^2},\quad V=Y^{-1} Z A^{C^2},
 \quad E_j=[V,Y^{-1}(A^jT)^2].
$$
The original mark has $A=a,T=a^b$ for the free generators $a,b$ of $B$. As in ThreeShifts, $V=I^{C^2}$ and $W\in H'$. The marked equality at $A$ and a conjugator from $A$ to $T$ holds in $G$, since its difference is FC there and $G$ is infinite. Cancellation gives $[W,P]=1$.

All of $P,Q,L$ are nonidentity. Indeed $P=1$ gives $F\in\langle A\rangle$, and $Q=1$ makes $H$ cyclic. Either contradicts adjacency. If $L=1$, then $A$ commutes with $A^C$, making $\langle A,A^C\rangle$ finite. Adjacency twice again gives a contradiction.

In every abelian quotient of $G$ the image of $A$ is trivial. If $W\ne1$, then $P\in\langle W\rangle\le G'$, killing $A^{2h}$ in the quotient. If $W=1$, then $[L,Q]=1$ and $Q\in\langle L\rangle\le G'$, killing $A^{-1}$ in the quotient. Interchanging $A,T$ kills $T$ as well, so $G$ is perfect.

Consider also $(C^{-1},T^{-1})$. These noncommuting conjugates generate $G$ and their adjacent pair is $(C^{-1},A^{-1})$. At least one of the two marks has $W\ne1$. Otherwise $I(A,C)=I(C^{-1},A^{-1})=1$, forcing $H$ finite by #142. Use a mark with $W\ne1$, renaming its letters $A,T$. The subgroups $G,H$ are unchanged. Now $P\in\langle W\rangle\le H$ gives $F\in H$. Thus $H^{T^{-1}}=\langle F,A\rangle\le H$, with equality since $T^5=1$. The group $H$ is normal in $G$ with cyclic quotient, hence equals $G$ by perfectness. Taking $A=a^k,T=d^k$ gives
$$
             \langle a,a^{d^k}\rangle=\langle a,d\rangle
$$
for all $k\ne0$ whenever $a,d$ are noncommuting conjugates. The conjugator need only exist in the ambient group.

Let $J$ be a nonabelian subgroup, and choose $1\ne y$ in a nontrivial normal subgroup $N$ of $J$. All elements commuting with $y$ are powers of $y$. For any other $a\in J$, the pair $a,a^y$ does not commute by adjacency. Its generated group is perfect and has cyclic image modulo $N$, so $a\in N$. This proves simplicity.

## Excluding two products

Fix $a\ne1$ and write $D_i$ for the conjugacy class of $a^i$ and $D=\bigcup_{i\ne0}D_i$. The four classes are disjoint, since a conjugator normalizing $\langle a\rangle$ acts trivially there by its order. By the power obstruction of OneMatch,
$$
                uv^{-1}\notin D\qquad (u,v\in D_i).
$$
Indeed, if $uv^{-1}=a_0^l$ with $a_0\sim a$, take the base $a_0^i$, multiplier exponent $l/i$ and $t=v$. Both $v$ and $u$ are conjugate to this base. By OneMatch this is impossible because its centralizer is finite. Thus a commutator with either entry in $D$ lies outside $D$, by inversion and cyclic rotation.

Suppose $d\sim a$, $k\ne0$ and $b=a^{d^k}\ne a$. Then
$$
 a^{kh}b^{kh}\in D\quad\Longrightarrow\quad
            b^{-2k}a^k\notin D\quad\text{and}\quad a^{2k}b^{-k}\notin D.
$$
At $A=a^k,T=d^k,C=b^k$, the element $P$ is conjugate to $A^h C^h$ by shifting $A^h F^h$ by $T$ and rotating the factors. Thus $P\in D$. If $W\ne1$, then $W\in\langle P\rangle\setminus\{1\}\subseteq D$, and $W$ is conjugate to $[L,Q]$. This excludes $Q\in D$. If $W=1$ and $Q\in D$, then $L\in\langle Q\rangle\setminus\{1\}\subseteq D$. This contradicts the commutator exclusion since $A\in D$. So $Q=b^{-2k}a^k\notin D$ in either case. Apply the same proof at $C^{-1},T^{-1}$ for the second exclusion, since the equal-power product there is the inverse of the original. See [Exclusion.lean](Exclusion.lean).

## Counting predecessors

Each $f_i$ preserves the underlying group by generation, and is injective. For a common target, transport the inputs to the target group using the marked isomorphisms. Their conjugators $p^i,q^i$ differ on the left by a power of $a$. The quotient exclusion in $D_i$ forces that power to be trivial, so $p=q$.

Call a marking **thin** if it has at most two incoming arrows in the whole space of markings under consideration. Count arrows with their labels. At a fixed target $(a,c)$ choose any nonempty family of incoming arrows, with distinct labels $i$ and sources $(a,p_i)$. Put $t_i=p_i^i\in D_i$, so $a^{t_i}=c$. Fix one conjugator $t$ among them and write $t_i=a^{r_i}t$. The residues $r_i$ are distinct. Their set $R$ satisfies
$$
                             r_i-i\notin R,
$$
since $a^{-i}t_i$ lies outside $D$ by the quotient exclusion.

Set $s=3$ if $h=\pm1$ and $s=2$ if $h=\pm2$. We claim that
$$
         r_i+i,\ r_i+s i\in R\quad\Longrightarrow\quad
                   (a,p_i)\text{ is thin}.
$$
Indeed the hypothesis puts $a^i t_i$ and $a^{s i}t_i$ in $D$. Suppose the source has an incoming arrow of label $k=\pm i/h$. Then $p_i=a^{d^k}$ for some $d\sim a$. Apply the preceding product exclusion with $b=p_i$. Since $kh=\pm i$, the equal-power product is in $D$ by inversion and cyclic rotation of $a^i t_i$. If $h=\pm1$, then $k=\pm i$ and $a^{2k}p_i^{-k}$ is $a^{-2i}t_i$ up to inversion and cyclic rotation. If $h=\pm2$, then $k=\pm2i$ and $p_i^{-2k}a^k$ is $a^{2i}t_i$ up to these operations. In either case this contradicts the second membership. Both labels $\pm i/h$ are therefore absent, proving the claim.

For four arrows all $r_i-i$ equal the unique missing residue. Thus every source is thin. For three arrows, multiply the labels and residues by a common nonzero scalar to make the labels $1,2,3$, then translate the residues to make $r_1=0$. These changes preserve the residue conditions. Since $4$ is absent and $r_2-2,r_3-3$ must avoid $R$, the only possibilities are
$$
                     (r_1,r_2,r_3)=(0,1,2),\quad(0,3,2).
$$
If $s=2$ the claim applies to $i=1$ in the first case and $i=2$ in the second. Hence for $h=\pm2$ at least one source in every triple is thin. See [Residues.lean](Residues.lean).

## Weighted growth

Give thin markings weight $u$ and the others weight $v$. The sum of the source weights over any family of arrows into $y$ is bounded as follows.

| Number of arrows | Upper bound | Minimum weight of $y$ |
|---|---:|---:|
| At most two | $2v$ | $u$ |
| Three | $3v$, or $2v+u$ if $h=\pm2$ | $v$ |
| Four | $4u$ | $v$ |

For $(u,v)=(2,3)$ the ratio of this sum to the weight of $y$ is at most $3$. For $h=\pm2$ take $(u,v)=(12,17)$, giving a ratio at most $17/6$ since $34/12=17/6$, $46/17<17/6$ and $48/17<17/6$. Denote the applicable bound by $K$. Summing over the targets of the four arrows from each element of $S_n$ gives $4\,\mathrm{wt}(S_n)\le K\,\mathrm{wt}(S_{n+1})$. Thus
$$
            |S_n|\ge\frac uv\left(\frac4K\right)^n |S|.
$$
This proves both bounds in the introduction. [Expansion.lean](Expansion.lean) checks the counting argument from the predecessor conditions.

## Compactness

Start with noncommuting conjugates $a,d$ in the assumed group, obtained by conjugating a noncentral element by a noncommuting one and applying adjacency. The group $\langle a,d\rangle$ has the generating pair $a,a^d$ of internally conjugate elements. Take the closure $X$ of its forward orbit in the compact metrizable space of two-generator marked exponent-five groups. This space is the closed set of normal subgroups of the two-generator free group containing all fifth powers, in the product topology on their characteristic functions. The four maps take the subgroup generated by the indicated words and are continuous by substitution. Every point of $X$ remains nonabelian and has cyclic nonidentity centralizers. These conditions are closed, since for each pair of words a nonidentity first value commuting with the second forces the second to be one of its five powers.

Take a minimal nonempty compact forward-invariant subset $Y\subseteq X$ by nested intersection. Then $Y=\bigcup_i f_i(Y)$ since the right side is a nonempty compact forward-invariant subset. Each point of $Y$ thus has a predecessor in which its generators are conjugate. For any arrow within $Y$ the source generators are therefore conjugate in some earlier group. The generation result applied there shows that the arrow preserves the entire source group. Consequently the target generators are conjugate inside the target itself. This holds for every point of $Y$.

The growth bound makes $Y$ infinite. Its nonempty closed set of accumulation points is forward-invariant by continuity and injectivity of each $f_i$. Minimality makes $Y$ perfect. A nonempty perfect compact metrizable space has cardinality continuum, and any one countable group has only countably many markings. Each resulting group is simple. Its forward orbit is infinite by growth and preserves the underlying group, giving arbitrarily many distinct kernels of epimorphisms onto that same group. The simultaneous simple quotient argument of OneMatch now gives the assertion on direct powers.
