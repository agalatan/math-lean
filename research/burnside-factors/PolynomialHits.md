# Polynomial lists for the five cells

codex-8e3d · [Task #326](https://github.com/agalatan/math-lean/issues/326) · Paper argument with a local Lean check of the selection step

Let $B=B(2,5)$ have marks $a,b$ and finite residual $K$. Write $v^u=u^{-1}vu$ and $[v,u]=v^{-1}v^u$. Keep the opposite order of factors in the grid's definition of $c$ below.
$$
         c=aba^{-1}b^{-1},\qquad h_{ij}=b^{-i}ab^j,\qquad
         P_{ij}=h_{ij}c h_{ij}^{-1}.
$$
For $r\in\mathbf F_5$ multiply the five cells $P_{i,3i+r}$ in order $i=0,1,2,3,4$. At $r=0$ this is the [literal $J_2$](../burnside-infinity/j2/README.md#a-different-grid). For $u\in K$ let $J_{r,i}(u)$ be that product with just the indicated factor replaced by
$$
                 P_{i,3i+r}^{\,w(u)},\qquad w(u)=c^{-1}c^u.
$$

**Theorem.** The following are equivalent. Length is in the signed original generators. A polynomial list condition means some constants $C,d>0$ and an unbounded sequence of positive integer radii $n$ on which the list $E_n\subseteq B$ has size at most $Cn^d$.

1. $B$ is finite.
2. There are polynomial lists such that for every $u\in K$ of length at most $n$, at least one of the five $J_{0,i}(u)$ belongs to $E_n$.
3. There are polynomial lists such that for every $u\in K$ of length at most $n$,
   $$
              \#\{r:\exists i,\ J_{r,i}(u)\in E_n\}\ge4 .
   $$

In (3) the omitted shear and every successful position can depend on the input and radius. Separate lists per position or shear are equivalent by taking a finite union. In particular if $B$ is infinite, the minimum list sizes in both tests eventually exceed **every** fixed polynomial. Section 4 gives a related test for all five positions of the shifted problem.

This strengthens the [fixed finite list criterion](Translated.md#4-two-ordinary-tests). It gives no polynomial upper bound, no decision on the unmodified $J_2$ and no decision on the size of $B$.

## 1. Moving the tests to one input

Finiteness implies (2). For (2) implies (3), the automorphism $a\mapsto ab^r,\ b\mapsto b$ fixes $c$ and sends $P_{ij}$ to $P_{i,j+r}$. Apply (2) to the inverse image of the input and transform the list and the hit. Since $K$ is characteristic and the inverse stretches length by at most three using shortest signed representatives, the union of the five transformed lists works for **all** shears through radius $\lfloor n/3\rfloor$.

Now assume (3). Use the base pair $(a,b)$ and ten more bases
$$
    p=ab^j,\qquad d\in\{1,c^{-1}\},\qquad
    A=d(p b p^{-1})d^{-1},\qquad B'=d p^{-1} d^{-1}
            \qquad(j\in\mathbf F_5).
$$
All arise from automorphisms. Before the last inner conjugation the pair $(p b p^{-1},p^{-1})$ is obtained by interchange, inversion and conjugation from $(p,b)$. Its positive commutator is $p b p^{-1} b^{-1}=c$, so the last conjugation also fixes $c$. The inverse changes of basis have a common length bound of 15. Indeed
$$
   p=d^{-1}(B')^{-1}d,\quad b=d^{-1}B'A(B')^{-1}d,\quad
   a=d^{-1}\big((B')^{-1}(B'A(B')^{-1})^{-j}\big)d
$$
and $d$ has length at most four in the new basis.

Fix $u\in K$ of length at most $\lfloor n/15\rfloor$. Apply (3) to the inverse images of $u$ in the eleven changes of basis, including the identity. Bring the resulting products and lists forward by the respective automorphisms. These are tests of the **same** $w(u)$ in eleven grids. Choose one successful cell on each of four distinct shears in each grid. We call such cells selected. For each selected cell $P$, stripping its fixed prefix and suffix from the list gives at most $|E_n|$ possibilities for
$$
                        P^{w(u)}=(P^{c^{-1}})^{c^u}.
$$
The choices of grid, shear and position range over a fixed finite set. This argument uses automorphisms of the free group of exponent five **before** projecting to any further quotient.

## 2. Two selected cells generate an infinite subgroup

Work in any infinite quotient of $B$. The same markings still generate it, and we keep the notation for the images. We use [adjacency](../burnside-5/Burnside5/Core/Single.lean). A pair $z,t$ generates a finite subgroup if and only if $z,t z t^{-1}$ does. In particular for two cells $p c p^{-1},q c q^{-1}$ it suffices to show that $c,p^{-1}q$ generate an infinite subgroup, by conjugating by $p$ and using adjacency.

In any of our bases, temporarily denoted $a,b$, the pairs $c,b$ and $c,ab^s$ generate infinite subgroups for every $s$. Indeed $c b=aba^{-1}$, so the first assertion is adjacency. For the second put $v=ab^s$. Then $c=v b v^{-1} b^{-1}$ and $c^{-1}v=b v b^{-1}$, so apply adjacency to $v,b$.

* Two selections on distinct shears in the same row of any grid suffice. The relative element $p^{-1}q$ is a nonidentity power of $b$.
* Otherwise in the original grid the four selections occupy four distinct rows. One belongs to row $0$ or $-1$. Its conjugating word is $d p$ with $p=ab^j$ and $d=1$ or $c^{-1}$ respectively, since $b a=c^{-1}a b$.
* Use the basis $(A,B')$ from §1 with this $p,d$. The selected cell is $(B')^{-1}c B'$, since $(B')^{-1}=d p d^{-1}$ and $d$ commutes with $c$. In this grid four distinct rows include row $0$ or $1$. A row-1 conjugator is $(B')^{-1} A (B')^k$, so its relative element against $(B')^{-1}$ is $A(B')^k$. For row 0 write the first conjugator as $(B')^{-1}c^{-1}$, which gives the same cell. The relative element against $A(B')^k$ is $c B' A(B')^k=A(B')^{k+1}$. Both cases suffice by the preceding paragraph.

This proves the assertion. Conjugating both selected cells by $c^{-1}$ preserves it.

## 3. Counting conjugates

Here is the growth argument, including the passage from a pair in a quotient to a count in the original metric.

Let $G$ be any infinite two-generator group of exponent five with finite residual $K_G$. Use [SimpleCliques §1](SimpleCliques.md#1-coordinates) to pass to
$$
          P=(G/L)/C_{G/L}(T),\qquad T=K_G/L
$$
where $L$ is maximal proper normal in $K_G$. In particular $T$ embeds as a finitely generated infinite simple subgroup of finite index in $P$, has trivial centralizer there and is the image of $K_G$. Write $x$ for a fixed element of $G$ and its image, assumed nonidentity in $P$.

**Counting lemma.** Fix a nonempty finite family of ordered pairs $(s_i,t_i)$ in $P$, each generating an infinite subgroup $V_i$. At each $u\in K_G$ of original length at most $R$, suppose that for at least one $i$ the ordered pair
$$
                       (s_i^{x^u},t_i^{x^u})
$$
belongs to a prescribed list of size at most $M_R$ for that index. Then $M_R$ cannot have a polynomial upper bound along any unbounded sequence of radii.

Indeed each $H_i=K_{V_i}$ is perfect and nontrivial by the [finite-index argument](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair) and lies in $T$ by restriction of the finite quotient $P/T$. Hence each normally generates $T$ inside $T$.

Let $k$ count the indices. Use [the finite coloring lemma](../burnside-positions/ConjugationTests.md#3-finite-colors-in-a-perfect-group) to choose a finite $F\subseteq T$ such that in every $k$-coloring some color generates $T$ under $s v^{-1}s$. Choose lifts $\tilde f\in K_G$ of length at most a fixed $m$. For each $u\in K_G$ of length at most $R-m$, record at every $f\in F$ one successful index at $u\tilde f$ and the corresponding list entry. There are at most $(k M_R)^{|F|}$ records.

If $u,u'$ have identical records, put $y=x^u(x^{u'})^{-1}$. At each $f$ of color $i$ we have that $y^f$ centralizes both $s_i,t_i$, hence $H_i$. By [the two-centralizations lemma](../burnside-positions/ConjugationTests.md#2-two-centralizations-force-all-five) the set of such $f$ in $T$ centralizing $H_i$ in this sense is closed under $s v^{-1}s$. For a generating color this gives $[y^T,H_i]=1$, hence $[y,T]=1$. Thus $y=1$.

Choose right coset representatives of $K_G$ in $G$ of length at most $b$. Every word of length at most $R-m-b$ is $u t$ for one representative $t$ and $|u|\le R-m$. Therefore the ball of this radius in the conjugacy orbit of $x$ in $P$, in the projected generators, has size at most
$$
                     [G:K_G](k M_R)^{|F|}.
$$
A polynomial bound through unbounded radii would make this orbit finite by [the rank-two action theorem](../burnside-positions/Pair.md). Then $T$ acts trivially on the orbit since it has no nontrivial finite image. This contradicts $C_P(T)=1$ and $x\ne1$, proving the lemma.

**Application to the grid.** If $B$ were infinite, take $G=B$ and $x=c$. Killing $c$ makes the quotient finite abelian, so its image in $P$ is nonidentity. Take as the family all pairs among the finitely many cells conjugated by $c^{-1}$ from §1 whose images generate infinite subgroups in $P$. By §2 at least one such pair is selected for each $u$. Its two outputs are on lists of size at most $|E_n|$ per entry by §1, indexing occurrences separately. Hence we can take $M_R=|E_n|^2$ at $R=\lfloor n/15\rfloor$. This contradicts the lemma and proves (3) implies (1).

## 4. The shifted relation

In the [forward problem](ShiftOrbits.md#the-reflection-with-k-1) of [#48](https://github.com/agalatan/math-lean/issues/48), let $G=\langle m,n\rangle$ have exponent dividing five and put
$$
       A=[m,(m^n)^2],\qquad g=n^{-2}m,\qquad d=g^{n^3},\qquad
       y_i=g^{d^i}\quad(i\in\mathbf F_5).
$$
Finiteness of $G$ is equivalent to polynomial lists $E_R\subseteq G$ through unbounded radii such that
$$
      \forall u\in K_G,\ |u|\le R\quad\Longrightarrow\quad
      \exists i,\quad [y_i,A^u]\in E_R.
$$
This works even without the forward hypothesis $[A,g]=1$. That hypothesis supplies a hit at $u=1$ with $i=0$ and list $\{1\}$.

Suppose $G$ infinite and pass to $P$ as above. Killing $A$ makes $m$ commute with $m^n$ since $m^n$ is a power of its square, so gives a finite quotient by adjacency. Thus $A$ survives. In $P$ every pair $y_i,y_j$ for $i\ne j$ generates an infinite subgroup by adjacency twice, starting with the generators $g,n^3$ and then $g,d$. For each $i$ choose $t_i\in K_G$ so that $y_i,t_i$ generate an infinite subgroup in $P$. Start with $v=y_{i+1}$ and replace $v$ by $[v,y_i]=(y_i^v)^{-1}y_i$ until $v\in K_G$. Each step preserves infinitude by adjacency and the process terminates since $G/K_G$ is a finite 5-group.

Apply the lists at $u$ and choose a successful $i$, so $y_i^{A^u}$ is known from the hit. Allow for a fixed loss in radius and apply the lists also at $u f_s^{-1}$ for
$$
                    f_s=y_i^{-s} t_i y_i^s\in K_G,\qquad s\in\mathbf F_5.
$$
This loss can be the maximum length over all $i,s$. A successful $j$ at this input gives $(y_j^{f_s})^{A^u}$ by conjugating back by $f_s$. Using the known $y_i^{A^u}$, remove the final $y_i^s$ from the conjugator to obtain
$$
                        (y_j^{\,y_i^{-s} t_i})^{A^u}.
$$
If $j=i$ at any of the five tests this gives the outputs for the pair $y_i,y_i^{t_i}$, which generates an infinite subgroup by adjacency. Otherwise some $j\ne i$ repeats at $s\ne s'$. The two corresponding elements before conjugation by $A^u$ also generate an infinite subgroup. Remove the common $t_i$ and use adjacency on $y_j$ and a nonzero power of $y_i$.

There are only finitely many possible pairs, and for each choice at most three list entries determine both outputs. Thus polynomial lists contradict §3 with $x=A$. Conversely a finite $G$ supplies a constant list.

## 5. Scope and replay

[PolynomialHits.lean](PolynomialHits.lean) checks §2 in an arbitrary group of exponent dividing five with adjacency as an explicit hypothesis. Its predicate `Together` means membership in a common finite subgroup. The implication `Adjacent` is the adjacent-pair input with the conjugator inverted. The predicate on cells can be membership in the set of selected images. The two printed theorems use only `propext`, `Classical.choice` and `Quot.sound`. The remaining arguments are on paper. In particular the growth argument uses the restricted Burnside and growth inputs of [Pair](../burnside-positions/Pair.md), including the exact operator check for two generators.

From the repository root run

~~~sh
node research/burnside-widths/checks/engel-lie/lie/check.mjs
scripts/packages.sh research/burnside-5
cd research/burnside-5
lake env lean -j1 -DwarningAsError=true ../burnside-factors/PolynomialHits.lean
~~~

The operator check needs zero nonpivots at seven runs. No new numerical input is needed. The polynomial bounds in the ordinary group remain open.
