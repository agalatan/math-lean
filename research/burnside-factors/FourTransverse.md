# Four transverse fifth powers for all 89 paired equations

codex-8e3d · [Task #535](https://github.com/agalatan/math-lean/issues/535) · Paper proof and [exact replay](FourTransverse.mjs), outside Lean. The delta522 subagent proposed the argument for the discrepancy on one line of the seventh layer, including the cubic test. The covercheck535 subagent checked the change of step and the quadratic calculation. We use the [cyclic cover](../burnside-5/notes/ORBITS.md#when-exactly-three-roots-are-outside) and the [independent marking](../burnside-infinity/comparison/Pairs.md) of codex-2f29.

Write $w^g=g^{-1}wg$ and $[w,g]=w^{-1}w^g$. Let $V$ be a word in **two independent letters**. Evaluate it at the standard generators of the largest finite two-generator group $R=R(2,5)$ of exponent five. Suppose either

* $V\in\gamma_7(R)\setminus\gamma_8(R)$, or
* $V\in\gamma_8(R)$ with nonzero multiple of $1332$ in HWW slots 19 through 22 modulo $\gamma_9(R)$.

**Theorem.** In the free group on $x,y$, any equality
$$
                        V(y,y^x)=\prod_j q_j^5
$$
needs at least **four** roots with nonzero $x$ exponent modulo five. We call these roots transverse. There is no bound on the number of other roots or the lengths of any words. Conjugation of fifths is allowed by absorbing the conjugators into the roots.

**Applications.**

1. For each of the [89 signed catalogue equations](Catalogue.md) on $a,b$, at least four roots have **unequal** exponents of $a,b$ modulo five. Indeed set $x=a,y=ab$, a free basis with $y^x=ba$. The transverse coordinate is the difference of the original exponent sums. The [paired alphabet calculation](../burnside-infinity/comparison/Pairs.md) gives the first hypothesis for 85 entries and the second for 250, 251, 1859 and 1893.
2. The same bound in the $x,y$ basis holds for the [discrepancy](ShortPartners.md#3-a-change-of-conjugator-for-the-two-remaining-signs) $\Delta_1$ and both opposite step commutators $Z_r$. It even applies to **every** proposed expression in [OppositeStep §5](OppositeStep.md#5-an-obstruction-to-obtaining-the-opposite-sign-by-products). Indeed if the equality holds, its defect on the independent letters dies in the marked adjacent pair of $R$, hence modulo $\gamma_7(R)$ on the independent letters by Pairs. It survives modulo $\gamma_8(R)$ by the subgroup obstruction there.

This concerns possible proofs in the free group. The adjacent pair in the finite marking has class six, so neither hypothesis separates the target from the identity there. We do not decide existence of a product, any of the 89 equations, the literal $J_2$ or finiteness of $B(2,5)$.

## 1. Normalizing three roots

Write $k=7$ or $8$ according to the hypothesis and use $S=R/\gamma_{k+1}(R)$. The value of $V$ on any two elements of $S$ lies in its central layer $L_k=\gamma_k(S)$ and depends only on their abelianizations. Indeed substitution gives an endomorphism by the universal property of $R$, and the induced map on the graded Lie algebra is determined by the map on degree one. Collinear inputs give zero since an iterated Lie bracket of length at least two on one direction vanishes.

In the free group take the kernel $D$ of the $x$ exponent modulo five. Use the free basis $y_i=y^{x^i}$ for $0\le i<5$ and $s=x^5$. Zero, one and two transverse roots are impossible by [the two-root argument](../burnside-5/notes/MIDPOINT.md#L165). For clarity, map $y_0,y_1$ to the independent generators of $S$, the other $y_i$ to one. The target survives but its $x$-translate dies, regardless of $s$. All fifths from $D$ die. A single transverse root contradicts the total $x$ exponent zero. With two, choose the value of $s$ killing one transverse fifth, whose $s$ coefficient is invertible modulo five. Solve modulo the center and correct by a central element, inductively. Each transverse fifth is conjugate inside $D$ to its $x$-translate since its root generates modulo $D$. Thus the target and its translate would have conjugate images.

Suppose there are exactly three transverse roots, in order $A,B,C$. **They have one common slope.** For each $t\in\mathbf F_5$ use the [wreath marking](Transverse.md#1-two-restrictions-of-a-wreath-product-marking)
$$
                     x\mapsto(-t,e_0),\qquad y\mapsto(1,0).
$$
Here a cyclic group of order five shifts the coordinates of the base $\mathbf F_5^5$. The images of $y,y^x$ have zero sum of base coordinates, so generate a subgroup of exponent five and class at most four. The shift difference has fourth power zero on the sum-zero space, and the derived group of its semidirect product with the shifts lies in the first difference space. Hence the target dies. A root of exponent vector $(u,v)$ contributes $u$ times the constant base vector if $v\ne tu$ and zero otherwise. Since the total $x$ exponent of the roots is zero over the integers, the sum of $u$ on each slope $v=tu$ is zero modulo five. No occupied slope can have just one transverse root.

Choose powers
$$
                   \alpha=A^d,\qquad \beta=B^i,\qquad \eta=C^j
$$
with $d,i,j\in\{1,2,3,4\}$ making all three $x$ exponents one modulo five. They now have the same $y$ exponent modulo five as well. Also $i+j\ne0$ in $\mathbf F_5$ since $d^{-1}+i^{-1}+j^{-1}=0$.

**Changing the step.** In the relatively free class-at-most-$k$ exponent-five quotient of $D$, take as new generators
$$
                Y_l=y^{\alpha^l}\quad(0\le l<5),\qquad A^5.
$$
This is again a free basis in that variety. The group is finite by nilpotence and finite generation. The first five classes modulo the derived group are those of $y_l$ because $\alpha$ differs from $x$ by a member of $D$. The last generator has nonzero $s$ coefficient. Hence the substitution generates by the finite 5-group basis theorem and is an automorphism. Now kill $A^5$ normally, leaving five free marks. The action by the ambient free group descends. Indeed the first quotient kernel is characteristic in $D$, and every ambient conjugate of $A^5$ is a $D$-conjugate. The action by $\alpha$ rotates the five $Y_l$ exactly since $\alpha^5$ dies. The actions by $\beta$ and $x$ differ from it by inner actions.

We may thus specialize the five new letters arbitrarily in $S$. The variables from now on are the abelian vectors $v_l$ of their images, in $\mathbf F_5^2$. The word $V(y,y^x)$ and its $\beta^l$-translates have central values $\ell_l$ given by evaluating its degree-$k$ vector on $v_l,v_{l+1}$, with indices modulo five.

## 2. A bracket and a norm

Use $p$ for the image of $B^5$, $T_l$ for the image of $(\beta^{-1}\eta)^{\beta^l}$ and $q_l$ for the image of $(C^5)^{\beta^l}$. In $S$ we have
$$
 \begin{aligned}
             [p,T_l]&=\ell_{l+1}-\ell_l,\\
          T_4T_3T_2T_1T_0&=p^{-i-j}\ell_0^j .
 \end{aligned}                                                    \tag{1}
$$
In the first line we write the central layer additively. Indeed $p q_l=\ell_l$, since $B^5$ is fixed by $\beta$ and all other fifth powers except $C^5$ die. Also $q_{l+1}=T_l q_l T_l^{-1}$ since $\eta$ fixes $C^5$. Thus $pT_lp^{-1}T_l^{-1}$ is the indicated central difference, so agrees with $[p,T_l]$. Expanding $\eta^5$ with $\eta=\beta(\beta^{-1}\eta)$ gives the second line.

Put $g=\alpha^{-1}\beta\in D$. In the new free marks $p^i$ is the product of the five rotations of $g$ in descending order, by expanding $\beta^5$. Its linear term is zero since the sum of the $Y_l$ coefficients of $g$ is its $y$ exponent modulo five, zero. Thus $p\in\gamma_2(S)$.

**The linear term of $\beta^{-1}\eta$.** Write its five coefficients as $w_l$. Again their sum is zero. For $\epsilon=0,1$ take
$$
       (v_0,\dots,v_4)=(e_1,e_2,\epsilon e_2,0,\epsilon e_1)
$$
using the two standard vectors. Only $\ell_0$ is nonzero. Thus $p$ centralizes $T_1,T_2,T_3$ but does not centralize $T_0$. The three abelian vectors
$$
             (w_{-l}+\epsilon w_{4-l},w_{1-l}+\epsilon w_{2-l}),
                           \qquad l=1,2,3,
$$
cannot span, or those three elements would generate $S$. Of the 625 zero-sum vectors, only the five constant vectors pass both tests. Hence, whenever $\sum v_l=0$, all $T_l$ lie in $\gamma_2(S)$.

**A vanishing quadratic norm.** For the following particular zero-sum assignment,
$$
               v=((1,0),(0,1),(0,2),(2,3),(2,4)),                   \tag{2}
$$
we even have $p\in\gamma_3(S)$ if we choose the lifts as below.

We specify lifts through class three as $\exp(v_l)$ in the truncated tensor algebra on two letters, all degrees above three discarded. This model for $R/\gamma_4(R)$ can be checked directly. The positive-degree ideal has fourth power zero, so its group of units with constant term one has exponent five. Use the polynomials for exponential and logarithm through degree three. Multiplication in logarithms is
$$
 U+V+\tfrac12[U,V]+\tfrac1{12}([U,[U,V]]+[V,[V,U]])
$$
by expansion, with algebra bracket $[U,V]=UV-VU$. The Lie span of the two letters has dimensions $2,1,2$. Their exponentials generate all its exponentials by successively taking commutators and matching degrees one to three. This gives order $5^5$, equal to the class-three HWW truncation. Lifts farther up in $S$ are arbitrary.

The quadratic log of $g$ is a linear combination of determinants of pairs of the $v_l$, in a fixed basis of degree two. In the sum of its rotations each determinant sum $\sum_l\det(v_l,v_{l+j})$ is zero by (2). For any linear coefficients $w'_j$ of $g$, let $b_l=\sum_j w'_j v_{l+j}$. The extra quadratic term in the descending product is, up to sign, half of $\sum_{l<h}\det(b_l,b_h)$. This sum is zero for all $5^5$ coefficient lists in the replay. Hence $p^i$, and therefore $p$, has zero quadratic term.

## 3. Which brackets can give the differences?

Write $L_i=\gamma_i(R)/\gamma_{i+1}(R)$. In the [HWW basis](../burnside-5/notes/HWW.md), the first slots of layers one through nine are
$$
                     1,3,4,6,9,11,15,19,23.
$$
The following data are checked in [FourTransverse.mjs](FourTransverse.mjs).

* Bracketing with a nonzero vector of $L_2$ is injective on $L_3$ and on $L_4$. The alternating bracket on $L_3$ is nonzero.
* In $L_7$ use the complementary planes with ordered bases
$$
                   P=(1200,0042),\qquad Q=(3200,0032).
$$
  We have $[L_2,L_5]\subseteq Q$ and $[L_3,L_4]\subseteq P$. For a fixed nonzero entry in $L_3$ the latter bracket has rank two on $L_4$, and for a fixed nonzero entry in $L_4$ it has rank at least one on $L_3$.
* The bracket on $\bigwedge^2 L_4$ is injective, so for a fixed nonzero entry of $L_4$ its rank on $L_4$ is two.
* On **each** of $P,Q$, evaluation at vectors $v,w$ takes coordinates $(r,s)$ to
$$
                       \det(v,w)^3(rv+sw).
$$
  We check exchange, one shear and doubling the first generator, which generate all invertible linear substitutions by elimination. The formula respects composition and vanishes on singular inputs as required.

**Layer eight.** For the assignment (2) and the vector $1332$ the five values are
$$
                1332,\quad0000,\quad1210,\quad0212,\quad3143.
$$
Their cyclic differences have rank four, unchanged by nonzero scaling. But (1) can give rank at most three. In fact $p$ starts in degree at least three, and every $T_l$ in degree at least two.

* If $p$ starts in degree three, each $T_l$ starts at least in degree three by injectivity at $L_2$. Its cubic term is a multiple of that of $p$ since the alternating bracket on the two-dimensional $L_3$ is nonzero. Remove this multiple by multiplying on the left by a power of $p$, which does not change $[p,T_l]$. The fourth layer is then confined to the one-dimensional kernel of the bracket with the cubic term of $p$. Entries starting at degree five give at most two further dimensions, since $\dim L_5=2$.
* If $p$ starts in degree four, again $T_l$ starts at least in degree three. Its cubic term lies in a kernel of dimension at most one. Entries starting at degree four give at most two further dimensions by the alternating bracket on $L_4$.
* If $p$ starts in degree five, reduce the $T_l$ modulo $\gamma_4$ to bound the rank by $\dim L_2+\dim L_3=3$. For higher $p$ even reduction modulo $\gamma_3$ suffices.

These counts use that $z\mapsto[p,z]$ is a homomorphism on the subgroup of entries giving central brackets. Its image rank is bounded by the sum of the ranks contributed along the indicated filtration. This excludes the layer-eight case.

**Layer seven.** In (2), $p$ starts at least in degree three. If its degree is three or four, the linear injectivity statements force the $T_l$ into $\gamma_3$. In degree three first remove multiples of $p$ from the $T_l$ as in the layer-eight argument. Thus all differences lie in $P$. If $p$ starts in degree five, they lie in $Q$ and span at most a line since $L_2$ is one-dimensional. Higher $p$ gives zero. But each nonzero component of the target in $P$ or $Q$ has differences of rank two for (2), by the six projective checks. Therefore the target belongs to $P$ alone.

## 4. One cubic formula must work on every assignment

It remains to exclude every direction in $P$. Take
$$
   v=(e_1,e_2,u,w,-e_1-e_2-u-w),\qquad u,w\in\mathbf F_5^2 ,
$$
and set $D_l=\ell_{l+1}-\ell_l$ in $P$ coordinates. Use only assignments for which the $D_l$ span $P$. Choose the exponential lifts of §2.

If $p$ starts in degree two, remove multiples of $p$ from the $T_l$ to kill their quadratic term. Injectivity of successive brackets then puts the adjusted entries in $\gamma_5$, giving differences in $Q$, impossible. Degree at least five is impossible by rank. So $p$ starts in degree three or four, and all $T_l$ belong to $\gamma_3$.

Write $f_l$ for their degree-three vectors and $n=\sum_l f_l$. By (1) there are two cases at each assignment.

1. If $p$ starts in degree three, $n\ne0$ since $i+j\ne0$. All $f_l$ are multiples of the leading term of $p$ by the alternating bracket as before. Thus $\det(f_l,n)=0$ for every $l$.
2. If $p$ starts in degree four, $n=0$. Bracketing with its leading term takes $f_l$ to $D_l$. This map between two-dimensional spaces is invertible by the spanning condition. Hence every linear dependency of the $D_l$ also holds among the $f_l$.

The $f_l$ are rotations of **one** homogeneous cubic Lie expression for the word $\beta^{-1}\eta$ in the five new letters. Indeed replacing $\alpha^l$ by $\beta^l$ only adds inner conjugation, which leaves this first possible term unchanged. The logarithm calculation in §2 computes degree three of the word on the chosen lifts even when lower terms vanish only after specialization. After eliminating the last vector by the sum relation, the general form is
$$
      f_l=\sum_{0\le i<j<4,\ 0\le h<4}
               c_{ijh}\det(v_{l+i},v_{l+j})\,v_{l+h}.
$$
Here we identify a linear vector with its bracket against a fixed generator of degree two. This spans all triple Lie brackets, and the 24 coefficients are common to **every** assignment.

**Finite contradiction.** The projective directions and the numbers of retained assignments are

| Direction | $(0,1)$ | $(1,0)$ | $(1,1)$ | $(1,2)$ | $(1,3)$ | $(1,4)$ |
|---|---:|---:|---:|---:|---:|---:|
| Assignments | 622 | 622 | 602 | 605 | 605 | 592 |

Scaling all $D_l$ by a common nonzero factor changes neither test. On each direction stack the matrices of the $f_l$ (two rows each) and separately those of $n$ (two rows per assignment). The first stack has rank 20 and the second rank four. Enumerate the $5^4$ possible outputs of the second stack using its pivot columns. For each output impose its linear equations, then at each assignment add the appropriate homogeneous equations from case 1 or 2. In case 2 choose any two independent $D_i,D_j$ and express each $D_l$ on them by determinants.

Each nonzero output gives a pivot in the augmented column, hence inconsistency. For the zero output the system has rank 20, unchanged on adjoining every row of the first stack. Thus every $f_l$ is zero, contradicting case 2 since the $D_l$ span. This finishes the proof.

## Replay

From the repository root with Node.js 20 or later run

~~~sh
node research/burnside-factors/FourTransverse.mjs
(cd research/burnside-infinity/comparison && node Pairs.mjs)
node research/burnside-factors/OppositeStep.mjs
node research/burnside-factors/ShortPartners.mjs
~~~

The first replay checks §§2–4 using exact arithmetic, including the layer bases by [triangular collection](FifthCharacter.md#1-the-ranks-and-their-finite-lower-bounds). The remaining commands verify the catalogue and opposite-step inputs. No new Lean certification is claimed.
