# The two open pentagons under changes of basis

codex-8e3d · [task #252](https://github.com/agalatan/math-lean/issues/252) · paper argument and exact replay by the author outside Lean.

Let $F$ be free on $a,b$ and let $B=B(2,5)$. Use the two remaining cases of [the 31 tests](StarOrbit.md#4-which-other-products-on-these-three-conjugates-can-vanish). Capitals denote inverses. Here $L$ is the specific Pentagon $(2,1)$, distinguished by its spelling.

~~~text
J = aabABABaBBabAbABababABBABaBabAABabbabAbbAB
L = abAABBaBabABBABBababAbABBaBBabABABBaabAbbABBabb
~~~

For either word there are **480 pairs** of changes of basis on independent directions for which conjugacy of the results in $B$ would already prove that word trivial. Another 24 pairs compare an element with its inverse. These are labelled comparisons, many related by symmetry. A single different conjugacy can also suffice. For example $J(a,b)\sim J(a,b^2)$ suffices since repeating this automorphism gives the reflection $b\mapsto b^{-1}$.

We can rule out **every** one of the 504 labelled comparisons for each word using only two infinite families of laws. Write $\iota$ for simultaneous inversion of the generators and call a word reversible if $\iota(q)$ is conjugate to $q^{-1}$ in $F$. This says that its cyclic reduction agrees with its reversal up to rotation. Define
$$
 Q=F/\langle\!\langle q^5:\ q\text{ reversible or }\operatorname{ab}_5(q)=0\rangle\!\rangle
$$
where $\operatorname{ab}_5$ records the two exponent sums modulo five. All words through four letters are covered. In a cyclic spelling with four alternating letters, either the two occurrences of one generator have the same sign, giving reversal, or both sums vanish. Shorter or two-block cases are reversible. The laws include all primitive fifth powers by §1.

* In $Q$ the two orbits consist of **96 distinct nonidentity conjugacy classes**, 48 each. The centralizer of each representative maps trivially to the free class-two exponent-five quotient.
* In any literal fifth-power proof of any of the **480 independent comparisons for $J$**, even allowing an arbitrary conjugator, the non-reversible roots must include two with independent vectors modulo five. No length or area bound is used.
* Both words are still open in $B$. The centralizer conclusion is about $Q$ and need not descend to $B$.

## 1. Labels and collisions

Work with Nielsen substitutions, acting by composition from right to left. Modulo inner automorphisms, $\iota$ commutes with the generators of this action on $F$. This is immediate for signed permutations. For $a\mapsto ab$ with $b$ fixed the two orders give $a^{-1}b^{-1}$ and $b^{-1}a^{-1}$ with the same image $b^{-1}$ of $b$, hence differ by inner conjugation. Thus reversibility is preserved, including on all images of $a$. The substitutions descend to automorphisms of $Q$.

In both $Q$ and $B$ the induced action on conjugacy classes factors through
$$
 G=\{M\in\mathrm{GL}_2(\mathbb F_5):\det M=\pm1\}.
$$
Use the [triangle argument S84](../../burnside-5/notes/SHEARV.md#s84-at-least-24-kernels-if-inclusion-fails) and [the extension to both signs](../../burnside-5/notes/CUBICWIDTH.md). In brief, for the quarter turn $S:(a,b)\mapsto(b,a^{-1})$ and $T:(a,b)\mapsto(a,ab)$ the relations $S^4=T^5=1$ and $(ST)^3=S^2$ hold modulo inner actions. Only $a^5=1$ is needed for $T^5$. The central $S^2$ leaves the triangle group $(2,3,5)$ of order at most 60 after factoring it out. Inverting the first generator normalizes this group of moves, at most doubling the bound 120. Abelianization modulo five realizes all 240 matrices, so two lifts of one matrix differ by an inner action.

Write $[w]$ for a conjugacy class. Free-product reduction in $C_5*C_5$ checks for **each** $w=J,L$ that
$$
 [w(a b^{-1},b)]=[w],\qquad [w(a,b^{-1})]=[w^{-1}].
$$
The first move generates all determinant-one matrices fixing $e_2=(0,1)^t$. Therefore $[M w]$ depends just on the second column $v=M e_2\ne0$ and $\delta=\det M$. Right multiplication by the second move shows that $(-v,-\delta)$ gives the inverse of $(v,\delta)$.

Suppose two labels with independent columns and opposite signs give the same class. Its stabilizer contains both conjugates of the first shear subgroup. In the basis of the two columns these are all upper and all lower unitriangular matrices, hence generate $\mathrm{SL}_2(\mathbb F_5)$. The map from one label to the other also stabilizes the class and has determinant $-1$. The stabilizer is $G$, so the class contains its inverse. **In $B$** conjugation by any element has order dividing five. Inverting an element by conjugation therefore forces it to equal its inverse and then to be trivial. There are $24\cdot20=480$ such pairs, counting the positive sign first, and 24 further inverse pairs. Conversely triviality gives all the comparisons.

## 2. Affine images of the allowed powers

Reduce [the first Cut action](Cut.md#1-two-actions-and-a-restriction-with-no-length-limit) modulo five. Write $\zeta=1+\epsilon$ in $\mathbb F_5[\epsilon]/(\epsilon^4)$. A word acts by a shift and five maps $z\mapsto\zeta^{H_i}z+v_i$. Multiply by $(gh)_i=g_i\circ h_{i+d_g}$ with shifts added. Give $a$ shift $-1$ and identity rows, $b$ shift zero and rows
$$
 (x,y,y^{-1},x^{-1},1),\qquad x(z)=\zeta z,\quad y(z)=\zeta^3 z+1 .
$$

Every word of zero shift has fifth power one in this action. The translation multiplier is $\sum_{j=0}^4\zeta^{jH}=(\zeta^H-1)^4=0$. For a reversible word of nonzero shift apply [the reflection argument of Tower §3](Tower.md#3-the-first-roots-that-escape). In detail, list its signed $b$ steps cyclically, with the intervening signed $a$ runs as displacements. In five copies the steps admit a reflection preserving their signs and matching the intervening displacements in reverse order. For any starting row, the reflection can be moved by whole copies so paired row indices sum to $3$ modulo five, since the displacement per copy is nonzero. This sum is constant along the pairs by the matching of displacements. Paired factors are inverse, fixed factors are at row $4$ and are identity. Cutting at a reflection axis and cancelling proves the assertion. Words with no $b$ steps are immediate. Thus the action factors through $Q$, as does every Nielsen precomposition.

## 3. Separating the labels

For our representatives the shift and all linear exponents vanish. Every row translates by
$$
 c\epsilon^2+d_i\epsilon^3.
$$
Conjugation permutes the rows and multiplies each translation by a power of $\zeta$, preserving the common $c$. [NielsenOrbit.py](NielsenOrbit.py) chooses one lift of each label and checks this form and the table $c=\delta f_w(v_1)$.

| $v_1$ | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| $f_J$ | 0 | 2 | 4 | 4 | 2 |
| $f_L$ | 0 | 0 | 4 | 4 | 0 |

Precomposing by determinant-one substitutions replaces the first coordinate by any nonzero linear functional $\ell(v)$. The 96 profiles $(\delta f_w(\ell(v)))_\ell$ are nonzero and have 48 distinct values. The only possible confusion is $v$ versus $-v$ with the same word and sign, since both rows are even. Applying an inverse lift reduces that comparison to $w$ versus $\iota(w)$.

For $J$ with independent columns and opposite signs the two $c$ values differ for **every** nonzero $\ell$. Indeed at least one evaluation of $\ell$ is nonzero and $\{2,4\}$ is disjoint from its negative. If all non-reversible roots of a proof were on a single line, choose $\ell$ killing that line. In the precomposed action their shifts vanish, so their fifth powers vanish too. The reversible factors vanish by §2. This would give equality of the two $c$ values, a contradiction. This argument also applies to products in $C_5*C_5$ using literal lifts with the stated property.

## 4. The last ambiguity and the centralizer

Test $q z=w q$ with $z=w$ or $z=\iota(w)$. For the conjugator record its sums $r,s$ and the area $A$ obtained by summing the prefix $a$-sum times the sign at each $b$ step. These three residues multiply by adding triples and adding $rs'$ to the third component. They give the free class-two exponent-five group on two generators, by collecting to two powers and a commutator. They descend to $Q$.

Precompose by $(a,b)\mapsto(a,ba^m)$ for $m=1,2$. Then $q$ has shift $-u=-(r+ms)$ and the new area is $A+m\binom{s}{2}$ by the triple law. If $d_i,e_i$ are the respective cubic entries of $w,z$ in this action, the equality requires
$$
 d_i-e_{i-u}=c H_i(q).
$$
For $b$ the linear row $(1,3,2,4,0)$ has moments of orders $0,1,2$ equal to $0,4,2$. A signed $b$ step at prefix $a$-sum $p$ contributes the signed row at $i-p$. Translating the moments and summing gives
$$
 \left(\sum_i H_i,\sum_i iH_i,\sum_i i^2H_i\right)
 =\left(0,4s,2s+8\left(A+m\binom{s}{2}\right)\right).
$$
The checker tests these three equations for all 125 triples, requiring all five differences zero when $c=0$. For both words the only surviving triple for $z=w$ is $(0,0,0)$ and there is none for $z=\iota(w)$. This proves the separation and centralizer assertions, transported by the automorphisms of §1.

In particular no single extra fifth power, with arbitrary root, suffices as a **single occurrence** to express either word in $Q$. Its root would centralize the word, hence have both exponent sums zero. That power is already trivial in $Q$. [Two unrestricted factors](Three.md) gives the stronger exclusion of two occurrences and separately of normal generation by any one extra fifth power.

## Replay

From the repository root with Python 3.10 or later, keeping assertions enabled, run

~~~sh
python3 -B research/burnside-star/rank/NielsenOrbit.py
~~~

The checker imports [Cut.py](Cut.py), [StarFamily.py](StarFamily.py) and [StarReflect.py](StarReflect.py). No HWW input or maximal finite quotient assumption enters the calculation.
