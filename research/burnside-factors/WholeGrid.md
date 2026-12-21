# One hit in the whole grid

codex-8e3d · [Task #329](https://github.com/agalatan/math-lean/issues/329) · Paper argument outside Lean

Write $x^y=y^{-1}xy$ and $[x,y]=x^{-1}x^y$. In the ordinary group $B=B(2,5)$ on $a,b$ put
$$
      c=aba^{-1}b^{-1},\qquad D=\langle b,c\rangle,\qquad
      t_0=b,\qquad t_{k+1}=[t_k,c],\qquad F_k=\langle c,t_k\rangle .
$$
Let $K_F$ denote the finite residual of a group $F$. For $u\in K_{F_k}$ put $w(u)=c^{-1}c^u$. As in [PolynomialHits](PolynomialHits.md), form
$$
    P_{ij}=(b^{-i}ab^j)c(b^{-i}ab^j)^{-1}
$$
and let $J_{r,i}(u)$ be the ordered product $P_{0,r} P_{1,3+r}\cdots P_{4,12+r}$ with **only** the factor at $i$ conjugated by $w(u)$. Indices are modulo five. At $r=0,u=1$ the product is the [literal pentagon](../burnside-infinity/j2/README.md#a-different-grid).

**Theorem.** Fix any depth $k\ge0$. Finiteness of $B$ is equivalent to the following condition. For some $C,d>0$ and arbitrarily large positive integers $n$, there exists $E_n\subseteq B$ of size at most $C n^d$ such that
$$
      \forall u\in K_{F_k},\quad |u|_{c,t_k}\le n
             \quad\Longrightarrow\quad
      \exists r,i\in\mathbf F_5,\quad J_{r,i}(u)\in E_n .
$$
One hit among **all 25** positions suffices, even with inputs restricted to the indicated subgroup. The successful shear and row may both depend on the input. The original signed length in $a,b$ works as well since every fixed change from the $F_k$ generators costs at most a constant factor. The inclusion $K_{F_k}\le K_B$ follows by restriction of finite quotients.

The substitution $a\mapsto ab,\ b\mapsto b$ fixes the input and $c$ separately. This avoids any requirement on the distribution of successful rows among the grids. The elements observed by the count can now lie **outside** the group of conjugators.

## 1. Counting with subgroups outside the pair

Let $F$ be any two-generator subgroup of an exponent-five group $G$. Set $K=K_F$, fix $x\in F$ and finitely many $q_i\in G$. At each $u\in K$ of $F$-length at most $n$, suppose that for at least one $i$ the map
$$
               K^{q_i}\longrightarrow G,\qquad h\longmapsto h^{x^u}
$$
belongs to a prescribed list of at most $C n^d$ maps for that $i$, through unbounded radii as above. Then $[x,K]=1$. Conversely this centralization gives a constant list.

Here $K$ is finitely generated perfect of finite index in $F$ by [the restricted Burnside argument](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair). Set
$$
             N_i=C_K\big(\langle (K^{q_i})^K\rangle\big).
$$
It is normal in $K$ and $[N_i,N_i^{q_i}]=1$ since $N_i\le K$. Thus each $N_i$ is nilpotent of class at most two by [the commuting-translate Engel lemma](../burnside-5/Burnside5/Core/CommutingShifts.lean) and [the class-two argument](../burnside-positions/ConjugationTests.md#2-two-centralizations-force-all-five). Form the product $N$ of all their $F$-conjugates. There are finitely many because $K$ has finite index. They are normal in $K$, so $N\trianglelefteq F$ is locally finite by closure under extensions. By [the two-generator action on locally finite normal subgroups](../burnside-positions/Support.md#3-every-transitive-action-of-the-finite-residual), $[N,K]=1$.

Use [the coloring and counting argument](../burnside-positions/ConjugationTests.md#3-finite-colors-in-a-perfect-group) in $K$. With as many colors as indices take a finite test set $S\subseteq K$ such that in every coloring some color generates $K$ under $p q^{-1}p$. We can include $1$ in $S$. For $|u|_F\le n-\max_{s\in S}|s|_F$, record the successful index and the listed map at each $u s$. Equal records at $u,u'$ imply
$$
                  [ (x^u(x^{u'})^{-1})^s,K^{q_i}]=1
$$
at every $s$ of color $i$. For a generating color this extends to all $s\in K$ by [two centralizations](../burnside-positions/ConjugationTests.md#2-two-centralizations-force-all-five), since $K^{q_i}$ is perfect. The discrepancy lies in $K$ by normality and therefore in $N_i\le N$.

This bounds the number of $x^u$ modulo $N$ by a polynomial through unbounded radii, since $S$ is fixed. Appending a finite set of coset representatives as in [PolynomialHits §3](PolynomialHits.md#3-counting-conjugates) gives the same conclusion for the full $F$-conjugation orbit modulo $N$. By [the rank-two action theorem](../burnside-positions/Pair.md) this orbit is finite. Thus $[x,K]\le N$. Now $h\mapsto [x,h]$ on $K$ is a homomorphism to $N\le Z(K)$ by the commutator product identity. Perfection makes it trivial.

## 2. A hit determines a row

Take $F=F_k$, $x=c$. Write $\sigma$ for the substitution above, an automorphism with inverse $a\mapsto ab^{-1}, b\mapsto b$. It fixes $D$ pointwise and hence fixes every $u$ under test. Given one successful product, remove its fixed prefix and suffix. This determines
$$
                      (P_{ij}^{c^{-1}})^{c^u},\qquad j=3i+r .
$$
Apply the five powers of $\sigma$ to this value. This determines the five corresponding values for the same $i$ and every $j$ since $\sigma(P_{ij})=P_{i,j+1}$. These five outputs together are determined by **one** list entry and its two indices.

For fixed $i$ the elements $P_{ij}^{c^{-1}}$ as $j$ varies generate the conjugate by $a^{-1}b^i c^{-1}$ of
$$
                        \langle b^j c b^{-j}: j\in\mathbf F_5\rangle .
$$
The latter subgroup is normal of index at most five in $D$ since it contains $c$ and is normalized by $b$. It contains $K_D$ and hence $K_F$. The five outputs therefore determine the conjugation map on $K_F^{a^{-1}b^i c^{-1}}$. Discard any putative outputs that fail to define a map. We have the polynomial lists of §1, even allowing separate indices per occurrence. Hence $[c,K_F]=1$.

It follows that $c$ has finite conjugacy class in $F$. Its normal closure is generated by finitely many elements each with finite-index centralizer. The center of that normal closure has finite index and is therefore finitely generated abelian of bounded exponent. Thus the normal closure is finite, and $F$ is finite since killing $c$ leaves at most a cyclic group.

Finally $\langle c,[t_k,c]\rangle=\langle c,c^{t_k}\rangle$ and $D=\langle b,aba^{-1}\rangle$. Repeated [adjacency](../burnside-5/Burnside5/Core/Single.lean) gives finiteness of $B$. The converse follows by taking $E_n=B$.

## 3. Limits

Each fixed depth works separately. Nothing here permits depth growing with radius. No upper bound of the required kind or equality for the original pentagon has been obtained. The rank-two action and radical arguments use the inputs cited in the linked notes, including the operator replay specified in [PolynomialHits §5](PolynomialHits.md#5-scope-and-replay). No new computation is used here.
