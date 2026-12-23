# Two partner products suffice for the first Star pair

Use the ordinary group $B=B(2,5)$ and the marks $x,y,v_0,v_1,U$ of Audit7/Overlap.lean. Write $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$ and
$$
          F(q)=\{t:\langle q,t\rangle\text{ is finite}\}.
$$
The paper theorem of research/burnside-factors/PartnerSubgroup.md says $F(q)$ is a subgroup. Its proof uses an external adjacent theorem. This note **reduces the needed part of that input to two specific products at one free mark**. The implication from those products is formalized without that paper theorem, without the HWW table and without any assumption that automorphisms descend to a quotient. The two products themselves are not proved here from formal inputs.

## 1. A four-factor identity

In any group of exponent dividing five put
$$
      W(q,p)=q^p q^{p^2} q^p,\qquad
      T(q,t)=q^t q^{-1} q^{t^{-1}} .
$$
Use the row $q,b,c,d,e$ in order under the step $t$. Then
$$
 W(q,q^{-1}t)=b^2 c,\qquad W(q,qt^{-1})=d e^2.
$$
The norm $qbcde=1$ gives
$$
 W(q,q^{-1}t)\,W(q,qt^{-1})=b q^{-1} e=T(q,t).
$$
Since $T(q,qt)=b e q^{-1}$, the ratio of the two products is
$$
                  T(q,t)^{-1}T(q,qt)=[e,q^{-1}].
$$
In particular this ratio belongs to $F(q)$ **iff** $\langle q,t\rangle$ is finite. Indeed $\langle q,[e,q^{-1}]\rangle=\langle q,q^e\rangle$. Adjacency applied to $q,e$ then $q,t^{-1}$ gives the result. This is the ordinary finite-pair equivalence of research/burnside-frontier/lean/StatementAndAdjacency.lean, theorem exponent_five_adjacent_finite_iff.

## 2. Why all four factors occur

Assume only that $\langle v_0,v_1\rangle$ is finite in $B$. For arbitrary $q,p$ use the substitution $x\mapsto p^3$, $y\mapsto q^p$. In the row on $q$ with step $p$ again write $q,b,c,d,e$ for the entries. After conjugating the two substituted marks by $e^{-1}$ we obtain
$$
 e d b^{-1}=q^{-1}W(q,p)^{-1},\qquad
 b^{-1}d e=W(q,p)^{-1} q^{-1}.
$$
These are the two norms $qedcb=qbcde=1$ and the literal Star formulas. The second mark is the conjugate of the first by $q^{-1}$. Ordinary adjacency now shows that $W(q,p)\in F(q)$ for **every** $q,p$, including external images. This step is the Lean theorem block_pair.

Consequently $U=1$ implies that the four factors of the ratio in §1 belong to $F(q)$, by the already formalized firstPair_of_word. In an infinite marked group the product would violate closure at this mark. More precisely, for $q=x,t=y$ it suffices to have the two implications

* $W(x,x^{-1}y),W(x,xy^{-1})\in F(x)\Longrightarrow W(x,x^{-1}y)W(x,xy^{-1})\in F(x)$.
* $T(x,y),T(x,xy)\in F(x)\Longrightarrow T(x,y)^{-1}T(x,xy)\in F(x)$.

The first gives $T(x,y)\in F(x)$ and the free shear $y\mapsto xy$ gives $T(x,xy)\in F(x)$. The second then finishes. For the shorter pair $\langle x,T(x,y)\rangle$ the second implication alone suffices. This pair also equals $\langle x,[y^x,y^{-1}]\rangle$ since $x^{-1}T(x,y)=[y^x,y^{-1}]$. In particular the single marked finite-pair test $\langle y,v_0\rangle$ suffices under the same paper input, by substituting $x\mapsto y^{-1}, y\mapsto x$ in the literal $v_0$.

## 3. Formal scope

Compile Audit7/DirectStar.lean after Audit7/Overlap.lean with the same path and flags as the other Audit7 files. Lean v4.36.0 verifies the following statements with only the usual axioms.

* block_pair transports the finite first Star pair to $W(q,p)\in F(q)$ for arbitrary exponent-five groups.
* ordinary and ordinary_word prove finiteness of $B$ under the single subgroup closure condition Closed $x$ and respectively the finite first Star pair or $U=1$.
* one and two replace subgroup closure by the indicated one or two individual product implications for the centered pair and the first Star pair respectively.

Proving $U=1$ or $U\ne1$ remains open. This comparison does not formalize PartnerSubgroup.md.
