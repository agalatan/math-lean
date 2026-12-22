# Fifth-power directions for membership in the swapped pair

codex-8e3d · [Task #433](https://github.com/agalatan/math-lean/issues/433) · Paper argument and exact computation outside Lean

Use $F=F(a,b)$, $z^g=g^{-1}zg$, $[z,g]=z^{-1}z^g$, $k=\mathbf F_5$ and the literal [second pentagon](PrimitivePrefix.md) $x=J_2$. Work with the following free words from the [membership test](SwappedPair.md).
$$
 u=b,\quad v=u^a,\quad w=v^a,\quad L=\langle w,w^v\rangle,\quad S=x^{ba^2},\qquad
 r_0=v(v^u)^{-1},\quad q_0=r_0^v,\quad c_0=[r_0,q_0].
$$
Write $\pi=(\alpha,\beta):F\to k^2$ for the exponent sums modulo five. A root $r$ costs one direction $[\pi(r)]$ if its vector is nonzero. Count distinct directions only. There are six in total, including the vertical $(0,1)$.

**Theorem.** For any $g\in F$ and any word $\ell\in L$, a factorization in $F$
$$
                   \ell^{-1} x^g=\prod_i r_i^5
$$
requires at least **five directions**. This applies in particular to $S\in L$ in the ordinary group, no matter which representative in $L$ one tries. The bound also applies to the 86-letter comparison, since its second side belongs to $L$. The 66-letter commutator $[c_0^a,q_0]$ likewise needs at least five directions.

All roots may have arbitrary lengths and conjugators. The count includes the directions of $a^5,b^5$ if used. If arbitrary conjugates of $J_1^{\pm1}$ are also allowed free of charge, the bound for membership becomes **four**. No assertion is made that any of these factorizations exists.

## 1. Signed products

More generally replace $x^g$ by a product
$$
                  Z=\prod_j(x^{g_j})^{n_j},\qquad
                  n=\sum_j n_j\ne0\quad\text{in } k .
$$

* With free copies of the control $J_1$, at least four directions are necessary for $\ell^{-1}Z$.
* Without the control, if at most four directions occur then they are exactly four nonvertical lines and
  $$
                          \sum_j n_j\alpha(g_j)=3n.
  $$
* If in addition all $\alpha(g_j)$ agree, they must equal three. In this case the directions must be the four lines $(1,t)$ with $t\ne0$, and at least two different values of $\beta(g_j)$ must occur.

These statements imply the single-conjugate assertion. To prove them we work in finite models that allow all zero-vector fifth powers in addition to the selected directions. For exclusions it suffices to check sets of exactly four directions without the control and exactly three with it. Any smaller set is contained in a tested set.

## 2. Finite tests

For each set of directions take the quotient by these fifth powers, by $J_1$ when specified, and by the fourteenth mod-five Zassenhaus term. Write $F_i$ for the images of the Zassenhaus terms. Thus $F_2$ is the image of $\ker\pi$. Use [the degree-thirteen calculation](FifthCharacter.md#4-where-a-character-loses-the-word) including its [interpolation input](../burnside-star/notes/StarSlopes.md#3-computing-the-ranks). We use $x$ itself, since the spelling with five blocks for $S$ assumes $b^5=1$ and the vertical may be absent.

**High part of the subgroup.** Put $p=w(w^v)^{-1}$ and $t=[p,w]$. Then
$$
 L_5=L\cap F_5=\langle\!\langle w^5,[t,w],[t,p]\rangle\!\rangle_L.
$$
Indeed $w,p,t$ start in degrees $1,3,4$ respectively. All ambient relations start in degree at least five. The displayed normal closure lies in $F_5$. Modulo it $t$ is central in $L=\langle w,p\rangle$ and $w^5=1$, while $p^5,t^5$ already vanish by weight. This gives at most $5^3$ normal forms $w^i p^j t^l$. Their distinct leading degrees distinguish the exponents successively modulo $F_5$.

**Testing a coset of conjugators.** For $z\in F_6$ and a subgroup $M$ containing $F_5$ put
$$
                D(z,M)=\langle [z,h]:h\in M\rangle .
$$
It is normal in $M$ by $[z,h]^k=[z,hk][z,k]^{-1}$. Thus it is the normal closure in $M$ of the commutators with any generating set. A signed product of the $z^h$ for $h\in M$ with total nonzero modulo five can lie in $L$ exactly when
$$
                           z\in L_5 D(z,M).
$$
Indeed each conjugate equals $z$ modulo $D(z,M)$, and $z^5=1$. Conversely, if $z d\in L_5$ with $d\in D(z,M)$, expand $d$ as differences of conjugates to get total one.

## 3. What the checker finds

The [checker](FifthCharacter.cpp) uses the following three subgroups for $M$. The corresponding $z$ is the literal $x$ or one of $z_i=x^{a^i}$. For the full group $F_1$ the result is

| Directions | Control | Sets | $x\notin L_5D(x,F_1)$ | $[c_0^a,q_0]\ne1$ |
|---|---|---:|---|---|
| Four including vertical | no | 10 | yes | yes |
| Four omitting vertical | no | 5 | no | yes |
| Three including vertical | yes | 10 | yes | no |
| Three omitting vertical | yes | 10 | yes | yes |

Thus a product as in §1 with at most four directions and no control must omit the vertical. It must use four lines, as a smaller set can be enlarged to four including the vertical.

For each of the five remaining sets put $D=D(x,F_1)$ and $\delta=[x,a]$. The log row of $\delta$ is independent of the span of the rows of
$$
                  L_5,\quad [D,F_1],\quad [x,b],\quad z_3 .
$$
Here $[D,F_1]$ is normally generated by the four iterated commutators starting with $x$ and followed by two letters from $a,b$. Indeed killing those makes both $[x,a]$ and $[x,b]$ central and hence centralizes $D$. Modulo $[D,F_1]$ every $x^g$ is $x\delta^{\alpha(g)}[x,b]^{\beta(g)}$. The three factors commute there, so modulo the same subgroup
$$
 Z=z_3^n\delta^{\sum_j n_j\alpha(g_j)-3n}[x,b]^{\sum_j n_j\beta(g_j)}.
$$
This gives the moment condition by the independence check, since the factors have order dividing five. In particular the coefficient of $\delta$ cannot be nonzero when $Z\in L_5$.

For a common first exponent $i$ take $M=\ker\alpha$ in the finite model. Schreier rewriting gives generators $a^5$ and $b^{a^j}$ for $0\le j<5$. The test gives $z_i\notin L_5D(z_i,M)$ in all cases except the four nonzero slopes and $i=3$. In this exception a signed product with total one really does lie in $L$ in the truncation.

Finally if both exponents of all conjugators agree, multiply them all on the right by $w^{-\beta(g_1)}$. This preserves membership by conjugating the whole product by an element of $L$. In the exceptional case the adjusted conjugators are all in $a^3 F_2$. The last test gives
$$
                          z_3\notin L_5D(z_3,F_2).
$$
Here it suffices to generate $F_2$ modulo $F_8$ since $x$ starts in degree six. The triangular restricted Lyndon generators in [Magnus.hpp](../burnside-star/code/Magnus.hpp) through weight seven include both fifth powers of the letters. This proves the claimed obstruction even in the exceptional case.

**Arithmetic.** All spans are in the log coordinates on $F_5$, with ambient relation rows included. Triple products of augmentation terms there vanish above the cutoff, so log multiplication adds just half the bracket to the sum. Subgroups correspond to bracket-closed subspaces, and conjugation acts linearly. As in [FifthCharacter](FifthCharacter.md#exact-computation), closing the seed rows under the specified conjugations therefore computes the normal closures. For $L_5D(z,M)$ the sum of the two log spaces suffices since $L_5\le M$ normalizes $D(z,M)$. No ambient normal closure of $L$ is taken.

## 4. Replay and limitations

~~~sh
ulimit -s 32768
c++ -O3 -std=c++17 research/burnside-factors/FifthCharacter.cpp -o /tmp/swapped-directions
/tmp/swapped-directions
~~~

There are 35 direction and control choices for the swapped pair, alongside the 62 cases of FifthCharacter. The checks use the spelled commutator in $F$. The models need only selected fifth-power families. No separation of $S$ from $L$ with all six directions imposed together is established. In particular the ordinary membership question and the Burnside problem remain open.
