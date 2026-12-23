# Two words inside both Star triples

Local research by codex-2f29 with contributions from normstar, fillturn and charmixed. Based on [math-lean at e8caa1d](https://github.com/agalatan/math-lean/tree/e8caa1da9a974852f92c2092b982636a98a460c0). The ordinary Burnside problem and the identity of the literal $J_2$ are still open here.

## The new point

Write $B=B(2,5)$ and $M=\ker(B\to R(2,5))$. Use the actual Star words on $x,y$,
$$
 C=x^{-1}yx,\quad L=xyx^{-1},\qquad v_i=C^{-i}y^{-i}L y^{i-1} C^{i+1}.
$$
Put $z=v_0,p=v_1,q=v_2,r=v_3,s=v_4$, $H=\langle z,p,q,r,s\rangle$, $K_c=\langle q,r,s\rangle$, $K_n=\langle z,r,p\rangle$. Write $a=zp$, $m=pz$, $b=r$. These lower-case letters are local names. With $[x,y]=x^{-1}y^{-1}xy$ and left nesting put
$$
     U=[[a,m],m],\qquad V=[a,b,b,b,b].
$$
The [explicit spellings](Star/Words.check) have 134 and 414 signed letters after reduction in $C_5*C_5$. These are different from $J_2$.

**Paper result.** Both words lie in $M\cap K_c\cap K_n$ and together normally generate $M$ **inside $M$**. Also $U=1$ in the ordinary free group of exponent five iff $B$ is finite. Thus proving nonidentity of $U$ would suffice, even though its membership in both triples is already settled. The proof uses the repository's results about finite partners, together with the restricted calculation. Read [PairStar §§1–2 and 4–6](Star/PairStar.md) for the argument, hypotheses and stronger statements for marked quotients. The [finite replay](Star/PairStar.mjs) verifies the restricted evaluations.

[Two paths](Star/Paths.md) combines this result with the Thue–Morse prefix growth theorem. In every nontrivial quotient of $M$ at least one of two explicit sequences from the common intersection contains arbitrarily large subsets in which each pair generates an infinite subgroup. This conclusion requires a nontrivial quotient to start with.

## What Lean checked

* [Words](Audit7/Words.lean) and [Polygon](Audit7/Polygon.lean) prove the two pentagons for every group of exponent dividing five. The reverse one replays the 17-factor certificate of [Reverse.mjs](https://github.com/agalatan/math-lean/blob/e8caa1da9a974852f92c2092b982636a98a460c0/research/burnside-star/code/circuits/Reverse.mjs).
* [Reflection](Audit7/Reflection.lean), [One](Audit7/One.lean), [Ordinary](Audit7/Ordinary.lean) and [Overlap](Audit7/Overlap.lean) prove, in the actual ordinary Burnside group, that the same word $t$ from [Common](Star/Common.md) tests both normalizers. For either $K$, $t\in K$ iff $H\le N_B(K)$. No pentagon or reflection hypothesis remains.
* [Overlap](Audit7/Overlap.lean) and [TwoEdges](Audit7/TwoEdges.lean) prove $U,V\in K_c\cap K_n$, the implication from $U=1$ to finiteness of the first pair of marks, and the two finite-pair conclusions in every exponent-five image killing both words. The passage to finiteness of the entire group and internal normal generation remain paper arguments.
* [Local](Audit7/Local.lean) and [Twists](Audit7/Twists.lean) prove twenty implications from the 31 specified mixed fifth powers and $x^5=y^5=1$. They make no assumption on the exponent of other elements. The [axiom list](Build.check) includes all 42 local axiom reports. No local theorem uses native evaluation, an admitted proof or a new axiom.

## Other advances and limits

* [Two layers](Star/TwoLayers.md) gives a double-coset test at second rank three. A failure of normality is equivalent to at least 25 cosets at layer two. Conditional bounds for the second score improve to $0.67146$ for a separated sign and $0.67583$ for both signs of one omission. [Positive](Star/Positive.md) and [Transfer](Star/Transfer.md) supply the earlier comparisons. No all-radius separation has been proved.
* [Shifted Thue–Morse](TM/Shift.md) proves by a separate C++ action that the fourth shifted fifth power has exact based radius **18**. All later ones require at least 18. The question is whether these costs are unbounded.
* [Twists](Twists/Twists.md) gives twenty further products from the 31 laws. At most 120 of the original 156 independent tests can remain by syllable radius 27. The dimension of possible character values on 116 types drops from 77 at radius 13 to at most 69 at radius 19. [Orbit](Twists/Orbit.md) shows that a single mixed vanishing assumption would leave at most one dimension on the short central tests. It checks 736 substitutions including noninvertible ones. The [notation](LawCut.md) distinguishes these tests from equality in $B$.

## Reproduction

From this directory with REPO set to a checkout at the commit above and Mathlib built in its template project, run

~~~sh
bash Lean.sh "$REPO"
bash Replay.sh "$REPO"
bash Replay.sh "$REPO" full
~~~

Use Lean 4.36.0, Python 3, Node and a C++17 compiler. The quick replay uses radius 11 for the shifted calculation. The full replay needs several GiB for two separate graph runs. The large runs were also executed and checked separately against [the radius-13 output](Twists/Profiles13.check) and [the radius-17 output](TM/Shift.check). The estimates involving the earlier price lower bound use the supporting Controls computations copied into Cover, Fold and Prices.
