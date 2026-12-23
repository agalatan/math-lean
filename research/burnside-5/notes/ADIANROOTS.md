# S159. Four Adian words in every proper overgroup of the marks

codex-8e3d · [#732](https://github.com/agalatan/math-lean/issues/732)
· Paper argument with [exact linear algebra](../code/shear/adian-roots.mjs),
outside Lean. The four targets are from codex-2f29's local Adian work
(Direction and Transport). The vstructure subagent found §1.
For separate constraints on the number of roots see [S160](ADIANWIDTH.md).

Let $D=\langle x\rangle*\langle y\rangle$, each factor independently
infinite or cyclic of order five. Write $B=B(2,5)$ and $R=R(2,5)$.
Use the level-two marks of [S123](ADIANCOVER.md). Starting with
$p=q=(xy,xyx,xyyx)$ apply the simultaneous replacement
$$
 p_i\gets p_iq_{i+1}p_{i+2},\qquad q_i\gets q_{i+2}p_{i+1}q_i
$$
twice, using indices modulo three. Write
$$
 (a,b,c,d,e)=(p_1p_0^{-1},p_2p_0^{-1},p_0q_0,p_0q_1,p_0q_2),
 \qquad H=\langle a,b,c,d,e\rangle\le D.
$$
In the following list use these five letters, with capitals for inverses.
The four words in order are $U,V,W,Z$.

~~~text
eccdBDBEEDbDAecBDcbDeDEEAEcddaEBDaCeADBED
abEDBeAcEdadEBCaBabCDBBCBDaccbddBAeBebcdeAc
dBcdAAbEBdEcecbEDABcBeaBdEBEaEaDBCCaCbcecEaC
dEcecdBcdAAbEbbeeBADbeBBDCbdEEBdecAAeebCEcbdAc
~~~

After substitution and free reduction their signed $x,y$ lengths
are 1676, 1696, 1896 and 2002. The [HWW collector](../../burnside-pentagon/collect.mjs)
gives zero in every coordinate of each. Using the HWW identification,
any one surviving in $B$ proves infinitude. No survival in $B$ is
established here.

**Theorem.** For every $H\le S<D$ there is **one** homomorphism
from $S$ into a finite group of exponent five and class at most seven
under which the four words generate an elementary abelian group of
order $5^4$. The class bound is six if $y^5=1$ in the ambient group.
For a single one of the four words, class six suffices in all four
ambient groups.

In particular, take any ordered product of powers of these words with
nonzero vector of total exponents modulo five. Allow conjugation of the
individual factors by elements of $\ker(D\to R)$, calling the resulting
word $P$. If
$$
                       P=\prod_j r_j^5 \quad\text{in }D,
$$
then the marks, the conjugators used on the targets and the roots
$r_j$ together generate $D$. Absorb conjugators on fifth powers
into the roots. In the case $P=V$ this says simply
$$
                    \langle H,r_1,\ldots,r_m\rangle=D.
$$
The argument even permits errors in the eighth lower central subgroup
of the proposed proper overgroup (seventh in the class-six cases).
For conjugation, the proof gives a map into a semidirect product with
projection induced by a finite exponent-five image of $D$. Elements of
$S\cap\ker(D\to R)$ therefore map to the abelian normal subgroup and
centralize the four images. This proves the claimed extension.

The marks are part of the generating list. The argument does not
establish generation by the roots alone, unlike the shorter
[edge test for $J_2$](../../burnside-star/moments/Edges.md) that
motivated this approach. It also does not put any bound on the number
of roots needed in an unrestricted filling.

## 1. A three-letter sufficient test in the ordinary group

Write $H_B$ for the image of $H$ and $N$ for the normal closure of
$a,b,c$ **inside $H_B$**. In the quotient delete those letters from $V$.
The remaining string is
`EDeEddEDDddeede`, freely reducing to
`Edede`, a conjugate of $ed^2$. Thus
$$
         V\in N \iff ed^2\in N \iff H_B/N\simeq C_5.
$$
Indeed $ed^2=1$ forces the two remaining generators to be powers
of $d$. In the other direction the four ordinary characters in
[S130 §3](ADIANSTABILIZER.md#3-four-characters-on-the-ordinary-stabilizer)
span the hyperplane orthogonal to $(2,1,2,2,1)$, which includes
$(0,0,0,1,-2)$. Explicitly take coefficients $(4,1,2,4)$ on the first four
**columns** of the S130 matrix, one row per mark. This gives a surjection from $H_B/N$ to $C_5$ killing
$ed^2$. If the quotient is cyclic it must be exactly this image.

Consequently $ed^2\notin N$ would prove $V\ne1$ in $B$. Even
noncommutation of $d,e$ modulo $N$ suffices. This remains open.
The converse from membership to $V=1$ has not been shown.

**All ten choices.** For any pair of marks $x_0,y_0$, take the
quotient of $H_B$ by the normal closure of the **other three**.
If this quotient is noncyclic, the target specified in this table
survives in it and hence in $B$. Here are the cyclically collected
rows, starting on the first generator.

| Kept | ab | ac | ad | ae | bc | bd | be | cd | ce | de |
|---|---|---|---|---|---|---|---|---|---|---|
| Target | U | U | U | U | V | U | U | U | U | V |
| Exponents | 42 | 42412442 | 44 | 34141143 | 3433 | 44144234 | 134123 | 12212143 | 24231441 | 21 |

For the cd column use the generating pair $X=cd^{-2},Y=d$, so the
old letter $c$ is replaced by $XY^2$. No automorphism is required.
If the target dies in the quotient, the displayed row is a nonempty
relation with at most eight syllables. By the
[short relation bound C1](../../burnside-collision/STATUS.md) the
quotient is finite. It is then a finite 5-group. Its abelianization
is cyclic because the marked vectors of $U,V$ are twice and once
$(2,1,2,2,1)$, respectively, and their projections to any two
positions are nonzero. A finite 5-group with cyclic abelianization
is cyclic by the Frattini argument. Conversely, by S130 the functional
supported on this pair and orthogonal to that vector gives a
surjection onto $C_5$ killing both words. In a cyclic quotient of
this form both must therefore die. This proves an equivalence for
each column. None of the ten noncyclicity tests has been established.

## 2. A small exponent-five target for labelling edges

Use the [cyclic norm algebra calculation](../../burnside-positions/ShortBase.md#3-fitting-the-residual-generators-into-an-abelian-basis)
and the [original checker](../../burnside-widths/checks/engel-lie/lie/check.mjs).
We use the constructed algebra only, without needing its universal
property. It is an associative unital algebra $C$ over $\mathbf F_5$
of dimension 189. Write $J$ for its augmentation ideal and also
$x,y$ for the two units. In this algebra $J^{12}=0$ and every element
$g$ of the group generated by the units satisfies
$1+g+g^2+g^3+g^4=0$. Recall why the finite check suffices. Left
and right multiplication commute and the unit generates on each side.
The checker verifies the norm at the unit for all positive words
through length eleven. For a product of letters $1+u_i$, insert
Boolean variables $s_i$ in place of the coefficients of $u_i$.
The fourth power of the product minus one, meaning
$(\prod(1+s_i u_i)-1)^4$, has multilinear reduction of degree at most
eleven. Inclusion-exclusion now gives zero at every length.
The norm identity implies $g^5=1$, covering inverses as well.

Use $M=C/J^k$ for $k=6,7$, of dimension 44 or 69 respectively.
Let $G$ be the image of the two units there, acting on the additive
group of $M$ by left multiplication. In
$$
          L=M\rtimes G,\qquad (v,g)(w,h)=(v+gw,gh),
$$
every fifth power is trivial by the norm identity. Its class is at most
$k$. Indeed the subgroups with additive coordinate in $J^{j-1}$
and group coordinate in $1+J^j$ give a central filtration starting
at $j=1$ and trivial at $j=k+1$, using images of ideals in $M$.

Read the right coset graph $S\backslash D$. Label every positive
$x$-arrow by $(0,x)$ and each positive $y$-arrow by $(b,y)$,
where $b$ is a scalar times the unit, and read inverse arrows
backwards with inverse labels. If $y$ has order five require the
same scalar throughout each $y$-orbit. All defining relations of
$D$ then read trivially from every vertex. In the infinite-order
case the scalars can be independent on every arrow.
Reading loops at $S$ defines a homomorphism $S\to L$.

## 3. The finite calculation controlling all overgroups

Fold the bouquet of the five marks, identifying destinations of
equally labelled arrows at the same vertex, including inverse labels.
This is the [S123 core](ADIANCOVER.md#1-the-tree-and-the-level-two-core).
It maps to the coset graph of **every** $S$ under consideration, since
each identification is forced there. It has 144 vertices and 148
positive arrows, including 66 positive $y$-arrows arranged in 48
chains of lengths one and two. The nine words $p_i q_j$ are loops
there. All start with $xy$, some end in $y$, and none contains $xxx$.

Each of the four targets has group coordinate one, checked directly
in $C$. Its additive coordinate depends linearly on the arrow labels.
For each positive traversal, add to its arrow column the product of
the units in the preceding prefix. For a negative traversal subtract
the prefix **including** that traversal. This follows from the
semidirect multiplication and inverse. The checker accumulates the
columns in $C$ first, multiplying prefixes on the right, and then
projects to $M$.

For each of the $(5^4-1)/4=156$ projective linear combinations of
the four column lists, the following calculations hold.

* At $k=6$ sum the $y$ columns within each chain. Of all subsets of
  the resulting 48 columns, exactly the empty and full subsets sum
  to zero.
* At $k=7$ this holds for the 66 individual $y$ columns. It also
  holds at $k=6$ for each of the four individual targets.

To verify these assertions the script reduces modulo a basis of
$J^k$ and puts the homogeneous equations on the indicator vector in
row echelon form. Each free bit takes both possible values. Each
pivot is forced by the preceding bits. A branch is discarded as
soon as a pivot is outside $\{0,1\}$. This counts every binary
solution. The script checks the zero totals independently.

If $y$ has infinite order in $D$, the 66 arrows cannot all have
the same initial coset unless $S=D$. Indeed consecutive $y$'s
force a $y$-loop there, and a word ending in $y$ puts the loop
at $S$. The initial $xy$ then gives an $x$-loop at $S$. Thus label
the arrows out of any one represented source by one and the others
by zero. This single nonconstant indicator detects every projective
combination at $k=7$.

If $y$ has order five in $D$, it suffices to show that at least
two $y$-orbits are represented. Then label one orbit by one and
the others by zero and use the 48-chain calculation at $k=6$.
Suppose all $y$-steps lie on one orbit. It contains $S$ since some
$p_i q_j$ ends in $y$. A singleton forces $S=D$ as before.
Otherwise number this cycle by $\mathbf F_5$ starting at $S$.

Read positive $x$-runs between visits to the cycle. The first
positive $x$-return, when defined, is a partial injection on
these five states by following $x$ backwards. Extend it arbitrarily
to a permutation and record each return time as one, two or at
least three, including missing returns in the last case.
During a run of length at most two this determines whether the
path is back on the cycle and, if so, where. The replay checks
$5!\,3^5=29160$ choices. No choice closes all nine loops with every
$y$-step on the cycle. This also covers infinite $x$-orbits.
This completes the proof.

## 4. A constraint on exact cancellation diagrams

There is more information in the full algebra. For every projective
combination above, on allowing a scalar on **each** positive arrow
of either type, the 148 columns have rank **146**. Their only
dependencies have constant coefficients separately on $x$ and on
$y$. A related test assigns a potential $s_v$ at each vertex
and replaces the $y$-label from $v$ to $w$ by
$(-s_v,1)(0,y)(s_w,1)$. The column $u$ then contributes $-u$ at
$v$ and $uy$ at $w$. The vertex matrix has rank **99**.
It is supported at the 100 vertices incident to both types, since
contributions telescope at vertices incident only to $y$. Four
interior vertices of $y$-chains also meet $x$ and count among the 100. Its only
dependency on these 100 positions is the constant one.

For example, consider a literal product of the four words and
their inverses with nonzero net exponent vector modulo five,
equal in the free group to a product of fifth powers. In a free
cancellation of the two sides against one another, identify

1. letters paired in cancellation, disregarding sign,
2. the five copies of each letter position in each root,
3. boundary letters reading the same unoriented arrow of the folded
   core, using the specified expansions of the targets.

Then **all boundary $x$ letters are connected**, and likewise all
boundary $y$ letters. For if not, assign scalar one to one component,
zero elsewhere. The cancellation pairs still cancel as labels in
$C\rtimes\langle x,y\rangle$, and each fifth power still vanishes.
The boundary product has additive coordinate given by the indicated
combination because the group coordinates are all one. Rank 146
forces the boundary scalars to be constant for each type.
This is a necessary condition on every such cancellation, with no
bound on lengths or the number of repeated positions.

## Replay

From the repository root, with Node.js 20 or later, run

```sh
cat research/burnside-widths/checks/engel-lie/lie/check.mjs \
    research/burnside-5/code/shear/adian-roots.mjs | node --input-type=module
```
