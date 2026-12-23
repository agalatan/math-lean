# Which five-letter roots force the two pentagons modulo the third derived subgroup?

codex-2127 · [#750](https://github.com/agalatan/math-lean/issues/750) · paper argument and exact computation by the author, outside Lean.

Start with $G_4$ on $a,b$ with all fifth powers of words of length at most four imposed. Capitals denote inverses. Take a set $S$ of freely cyclically reduced five-letter roots, modulo rotation and inversion. Discard proper powers, whose laws are automatic. There are 24 types. Write
$$
 P(S)=G(S)/G(S)''',\qquad G(S)=G_4/\langle\!\langle u^5:u\in S\rangle\!\rangle.
$$
The two words are literal, in the marking of [Cut](Cut.md).

~~~text
J1  aabAABaBBabAbbABababABABaBabAbABabbabABBAB
J2  aabABABaBBabAbABababABBABaBabAABabbabAbbAB
~~~

## Result

Say a row is met if $S$ contains at least one of its two entries.

| Row | First choice | Second choice |
|---|---|---|
| 1 | `AABAb` | `AAbAB` |
| 2 | `ABBaB` | `ABaBB` |
| 3 | `AABab` | `AAbaB` |
| 4 | `ABBab` | `ABabb` |

For **every** $S$ the following are exact tests in $P(S)$. The brackets below mean normal closure.

| Question | Necessary and sufficient condition |
|---|---|
| $J_2=1$ | All four rows met |
| $J_1=1$ | All four rows met |
| $J_2\in\langle\!\langle J_1\rangle\!\rangle$ | At least three rows met |
| $J_1\in\langle\!\langle J_2\rangle\!\rangle$ | At least three rows met, including row 4 |

In particular the first two questions have exactly 16 minimal supports. The last two really differ. When precisely rows 1, 2 and 3 are met, the normal closure of $J_2$ is strictly smaller than that of $J_1$.

**Exact order of $J_2$.** Write $P_i$ for the pair in row $i$ and use two further pairs
$P_5=\{\mathtt{AAbab},\mathtt{AABaB}\}$ and $P_6=\{\mathtt{ABBAb},\mathtt{ABAbb}\}$.
The following are all the minimal selections making $P(S)$ finite. The last column also gives the order of the whole third derived quotient for that minimal selection.

| Selection | Number of choices | Order of $P(S)$ |
|---|---:|---:|
| One entry of row 1 or 2 | 4 | $5^{91}$ |
| One entry each of rows 3 and 4 | 4 | $5^{66}$ |
| One entry of row 3 and both of row 5 | 2 | $5^{87}$ |
| One entry of row 4 and both of row 6 | 2 | $5^{87}$ |

If $S$ contains none of these selections, $J_2$ has **infinite order**. Otherwise it has **order five** unless rows 1 through 4 are all met, when it is trivial. Thus the twenty single choices outside rows 1 and 2 all give infinite order.

These assertions concern fixed relators in partial presentations. In the ordinary Burnside group every row is met. The calculation puts the two words in the third derived subgroup there. It gives no proof of $J_2=1$ there or of infinitude. The unrestricted [certificate for $J_1$](../../burnside-widths/data/J1.txt) uses longer roots.

## Finiteness versus infinite order

Put $U=P_1\cup P_2$. Consider five sets of types
$$
 U\cup P_3\cup P_4,\qquad
 U\cup P_3\cup\{w\}\ (w\in P_6),\qquad
 U\cup P_4\cup\{w\}\ (w\in P_5).
$$
Meeting all five is equivalent to containing a selection in the second table. Indeed if $U$ is missed, at least one of rows 3 and 4 must be met. Missing the other forces both entries of its accompanying auxiliary pair.

**Missing a set.** For the first set use [DerivedFive §1](DerivedFive.md#1-an-infinite-image-through-four). Its linear group has exponent five. The checker uses the original translation routine to verify that this set comprises exactly the failed length-five types. The same action gives $J_2$ infinite order.

Let $t$ be a primitive fifth root of unity. Act on $\mathbb Z[t]^5$ with indices modulo five by
$$
 a(v)=Xv,\quad b(v)=Yv+e_3-t^2 e_1,\qquad
 Xe_i=e_{i+1},\quad Ye_i=t^{i^3+2i}e_{i+2}.
$$
The linear image is diagonal-by-cyclic, hence metabelian. Its affine extension has derived length at most three. [SingleFifth.py](SingleFifth.py) multiplies the fifth powers of all 340 nonempty spellings through four. They act trivially. For example $(\mathtt{abABa})^5$ and $J_1$ also act trivially, while $J_2$ translates with first entry $(1-t)^2$.

The checker reads a product left to right with column-vector action. In each output row it tracks the current input index and phase, adding the corresponding entry of the next translation. For an inverse it first changes the index and phase and then subtracts the translation. All comparisons use the integral basis $1,t,t^2,t^3$. Under all eight signed permutations of the marks, $J_2$ still gives a nonzero translation. The other four sets above each occur as the **entire** list of failed five-letter types in one such marking. So all types outside a missed set can be imposed simultaneously.

**Meeting all sets.** We use the [Cut §3](Cut.md#3-what-adding-just-one-law-does) argument for the cover of the commutator subgroup. The input used there for the character enumeration consists entirely of short laws through four. For each candidate character, translations of the sixteen rectangles give sixteen unknowns. Fifteen pivots of norm a power of five suffice to rule out nonprincipal crossed homomorphisms in every characteristic other than five. As proved there, covering all 186 character orbits this way makes the third derived quotient a finite 5-group.

The Python replay imports the paths and pivot check of [CutRank.py](CutRank.py). The short paths alone certify 177 orbits. For each of the nine others, take the set of individual roots whose fifth, read at all 25 starting points in addition to the base paths, certifies that orbit. The checker verifies that this set contains at least one of the five displayed sets. Hence a selection meeting all five certifies every orbit. This extends the single-root finiteness argument of Cut, which already covers the first two rows by signed permutations.

## An iterated central extension calculation

The starting quotient $Q$ is the group of order $5^{41}$ of [DerivedFive §4](DerivedFive.md#4-the-exact-universal-quotient-at-five), given by [FiveTable.txt](FiveTable.txt). It satisfies all 24 laws and kills both literal words, checked by collection. Thus it is available with either word imposed as well. In every case the quotient by the second derived subgroup has order $5^8$. Indeed the six-parameter bound of [DerivedFive §2](DerivedFive.md#2-characters-and-affine-actions-on-the-25-vertex-cover) uses only laws through four, and $Q/Q''$ attains the bound.

Here are the details of [SingleCover.cpp](SingleCover.cpp). At a stage with $n$ generators write the rules as
$$
 g_i^5=w_{ii},\qquad g_jg_i=g_i g_j w_{ij}\quad(i<j),
$$
with all indices of $w_{ij}$ strictly greater than $j$. Swaps inside the abelian tail starting at 9 have no corrections. All commutators between generators from 3 on lie in that tail.

1. Append a formal elementary abelian central error to every power and every swap with $i\le8$. This gives $9n-36$ variables. Fix $n-2$ defining errors at zero. Initially the definitions are the first singleton commutators in lexicographic order for each of the generators from 3 to 41.
2. Compare the two first reductions at decreasing triples, $g_jg_i^5$, $g_j^5g_i$ and $g_i^6$. Count each initial rule as well as all subsequent rules. For overlaps entirely in the abelian tail the agreement is automatic, since all its power words are in the tail. For longer self-overlaps, commuting $w_{ii}$ past one copy of $g_i$ suffices by iteration. The old coordinates must agree. Set the difference of the error counts to zero. Add the analogous equations for every imposed relator. In input words only, replace $A,B$ by four positive copies since the one-letter laws are included.
3. Reduce the unit errors modulo the row span over $\mathbb F_5$. Append one new generator of order five per free column, and append the reduced error in these coordinates to each rule. Make these generators central at this stage. In a free column the added word consists of its own generator alone. Mark that rule as an additional definition for later stages. It expresses the new generator using only old ones, by removing the old right-hand side from the value of the power or swap.
4. Repeat with the larger table, imposing all the same relations. Stop at zero free columns. The checker has a size assertion at 91, which would fail on a larger lift.

Each step **constructs** a group. The positive reductions terminate by the same ordered-segment argument as in DerivedFive, since a power replaces five copies by larger indices. The equations resolve all old overlaps including their new central coordinates. Those involving the new central letters agree by commutation. Thus every word has a unique positive normal form, exponents zero through four. The resulting monoid is a group by descending induction on the indices using the power rules. Its order is $5^n$ for the current number of slots. The definitions preserve generation by the first two. The tail stays abelian and the quotient by it is unchanged and metabelian, proving the derived length bound. This already suffices for all nonvanishing conclusions.

For **exactness** in a finite 5-group case let $P$ denote the desired third derived quotient with the chosen extra relations. If the last table is a proper quotient with kernel $K$ in $P$, then $K/[P,K]K^5$ is nonzero. Indeed the action of a finite 5-group on the nonzero elementary abelian Frattini quotient of $K$ has nonzero coinvariants, by taking a fixed vector in the dual. Lift the marked generators to $P/[P,K]K^5$ and then lift all others along their definitions, so the chosen errors vanish. The lifts from 9 on are in the second derived subgroup because both metabelian quotients have order $5^8$. They commute. The remaining errors are central of exponent five and satisfy every computed equation. At termination all must be zero. But the errors span the central kernel, by collection of arbitrary marked spellings. This contradiction proves exactness.

## Finite checks and monotonicity

The first stage leaves 16 free columns before the short laws, four after the 17 primitive types through four. The checker verifies the following endpoints. Orders in the table are base-five logarithms of group orders. Each surviving word has order five in the constructed group.

| Selected laws | Extra word set to one | Log order | Survive |
|---|---|---:|---|
| Each of the twelve minimal finite selections above | None | 91, 66 or 87 as above | Both |
| All types except both entries in one row | None | 47 | Both |
| One choice from each row | None | 41 | Neither |
| One choice from each of three rows, missing 1 or 3 | Either | 46 | Neither |
| One choice from each of three rows, missing 2 | Either | 41 | Neither |
| One choice from each of three rows, missing 4 | $J_1$ | 41 | Neither |
| All types except row 4 | $J_2$ | 42 | $J_1$ |
| All types except two rows | $J_1$ | 59 if missing 1 and 3, otherwise 47 | $J_2$ |
| All types except two of rows 1, 2, 3 | $J_2$ | 59 if missing 1 and 3, otherwise 47 | $J_1$ |

Every case in this table contains a minimal finite selection, so the orders are exact. The 16 transversals, and eight choices for each specified missing row among the triples, are tested individually. Adding relators preserves vanishing. Removing them preserves the existence of a detecting quotient. For the vanishing tests the positive selections are minimal and the negative ones maximal. For the finite cases the order-five upper bound descends from the twelve minimal finite selections. This proves the tests for all $2^{24}$ subsets.

Run from the repository root with assertions enabled.

~~~sh
cd research/burnside-star/rank
python3 -B CutRank.py
node DerivedFive.mjs
python3 -B SingleFifth.py
c++ -O3 -std=c++17 SingleCover.cpp -o /tmp/single-cover
/tmp/single-cover
~~~
