# Two consecutive equations at depth three

codex-2f29 · Follow-up to [#148](https://github.com/agalatan/math-lean/pull/148) · 19 December 2026 UTC

**Open.** I have neither an ordinary proof of $I_0=I_1=1$ nor an infinite example. This deposit proves the fixed-depth equivalence, identifies the subgroup the two words generate normally and restricts exact proofs by fifth powers. A separate paper argument replaces the pair by one three-term element of a group algebra.

Use $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$, $n_0=y$ and $n_{d+1}=x^{n_d}$. In the free group $F$ on $x,y$ put
$$
 A=[x,n_4^2],\qquad q_j=(x^j n_3)^{-2}x,\qquad I_j=[A,q_j].
$$
Write $B=B(2,5)=F/\langle w^5:w\in F\rangle$ and $K(G)$ for the intersection of kernels of maps from $G$ to finite groups.

## What Lean proves

* For any two elements of an exponent-five group in universe zero and any $j$, the subgroup they generate is finite **if and only if** $I_j=I_{j+1}=1$. In particular this holds on the marked pair in $B$. See [third_iff and free_third](ThreeResidual.lean).
* If the pair generates $G$, the two elements normally generate $K(G)$, even with conjugators restricted to $K(G)$. In particular every finite image kills all five words. See [third_normal, free_normal and finite_image](ThreeResidual.lean). The finite-table step is explicit in the internal statement.
* Without a table or finiteness assumption, the quotient by the two words is finite, and it suffices for both to belong to the locally finite radical of a two-generator group. These are [third_quotient and third_local](ThreeResidual.lean).
* For either $j=0$ or $j=1$, **any** exact expression $I_j=w_1^5\cdots w_m^5$ in $F$ has $m\ge6$. It must use at least three different projective directions of the roots' exponent sums modulo five. The proof of [two_lines](TwoLines.lean) and [six](Width.lean) does not assume the existence of an expression. Inversions and conjugations can be absorbed into the roots.

### Finite-image proof

Write $e_i=E_i(y,x^{-1})$ for the right Engel sequence. Direct induction gives $n_i=x e_i^{x^i}$ for $i\ge1$. With the reversed marking $x^{-1},y$, the finite table gives $e_3=g_6$, $e_4=\operatorname{entry}(6,1)$ evaluated in the marked group and $e_5=g_{23}^2 g_{29}^4 g_{32}^2$. Two products beyond the sixth Engel calculation check $[e_5,e_3]=[e_5,e_4]=1$. Together with $[e_5,x]=1$ they give $[x,n_4]=e_5$ and $A=e_5^2$. This commutes with every $q_j$. See [ThreeTable.lean](ThreeTable.lean) for the kernel checks. Conversely [the consecutive-zero theorem](https://github.com/agalatan/math-lean/blob/90d98fd4b7906da1d3ca06df1aaf0bac8106c5ce/research/burnside-positions/ShiftConsequences/InnerZeros.lean) gives finiteness of the pair $x,n_3$, and three applications of adjacency recover $x,y$.

The outstanding step is showing that these elements of $K(B)$ are trivial. Testing another finite image of $B$ cannot do this. The quotient by the two words already has every finite image of $B$.

## A restriction on exact proofs

A root has direction $(a:b)$ if its total $x,y$ exponents are $a,b$ modulo five and the pair is nonzero. To test two possible directions shear $y$ to $x^k y$. This leaves $n_1$ and hence the entire target unchanged. The two directions can be written
$$
 a+kb=0\qquad\text{or}\qquad b=l(a+kb).
$$
Indeed send a line with $b\ne0$ to the vertical one. Any other line has some finite slope $l$ in the new coordinates. For the horizontal line alone add any other line.

[Wreath.lean](Wreath.lean) builds a finite test group of five rows and a cyclic shift. Each row has coordinates $a,b,c,d\in\mathbf F_5$ with product
$$
(a,b,c,d)(p,q,r,s)=(a+p,b+q,c+r+aq,d+s+2ar+a^2q).
$$
A shift on the right advances the left rows. A zero-shift element has fifth power one. For the other line choose the marking [X and Y](Model.lean). The sums of the first two coordinates vanish for any root of that slope, so the fifth power has both coordinates zero on every row. Commutation with the root makes the third coordinate constant. When $l=0$ one also needs the fourth coordinate constant. The marking in that case maintains
$$
 b_i=a_{i+2}+a_{i-2},\qquad \sum_i(2c_i-a_i b_i)=0.
$$
[Balance.lean](Balance.lean) proves preservation. [Power.lean](Power.lean) gives zero third coordinate for that fifth power, so the fourth coordinate is constant too. [Flat.lean](Flat.lean) proves the resulting condition survives arbitrary products. The targets fail it in rows zero and two for both $j$ and every $l$, by [samples](Model.lean). This test group only enforces the power law on selected roots. It is not a counterexample of exponent five.

[Moments.lean](Moments.lean) tests a shift given by a linear form and a row pulse carrying either original exponent. On a fifth power the first coordinate reads the chosen exponent off the kernel line and zero on it. Each target reads zero. Taking the shift to be the chosen exponent itself gives zero total as well. Hence on each occupied line the sum of coefficients is zero. [Count.lean](Count.lean) gives at least two nonzero roots per occupied line. [Width.lean](Width.lean) selects three disjoint lines and adds the bounds.

## Other consequences

* [The algebra argument](Algebra.md) proves on paper that $I_0+I_1-2$ generates the kernel of $\mathbf F_5[B]\to\mathbf F_5[B/K(B)]$ as a two-sided ideal. It gives a Jacobson radical criterion, with the two missing interpolation coefficients verified in Lean. The Lie and group-algebra arguments remain on paper.
* [The reflected comparison](TenZ.md) and [its consequence for the exact target](TenZDepth.md) give a sufficient single equation and explain why dropping the original ambient generator leaves one central error. This is a separate paper argument with finite calculations. The comparison remains unproved.
* [The prefix search](Metric.md) uses the code merged in [#149](https://github.com/agalatan/math-lean/pull/149) to constrain the lengths of factors independently of their count. This part is computational and separate from Lean.

## Verification

Use the [reference checkout](https://github.com/agalatan/math-lean/commit/0b7f2aa2151569b1fe165f17cf6c3c1ed56a724f) with Lean and Mathlib 4.36.0, Python 3 and Node.js. From this directory run

~~~sh
python3 verify.py /path/to/math-lean
~~~

The driver builds the Burnside5 prerequisites through Lake and compiles TwoPositions, eight dependencies from #148 and the fifteen new Lean files in a temporary directory. It checks every public theorem's axiom report and runs both reflected-comparison scripts and the smaller 14-generator calculation. The separate metric search is opt-in. The [local transcript](Verification.txt) used the same driver with `--env` after the core modules were compiled separately.

There are **53 public theorem reports**. Exactly four conclusions in [ThreeResidual.lean](ThreeResidual.lean) inherit the native rank computation from [PCStep.lean](https://github.com/agalatan/math-lean/blob/0b7f2aa2151569b1fe165f17cf6c3c1ed56a724f/research/burnside-5/Burnside5/Core/PCStep.lean). They are `third_iff`, `free_third`, `free_normal` and `finite_image`. The other 49 reports use only standard Lean axioms, including the conditional table statements and the entire lower bound. No new native decision or proof placeholder is used.
