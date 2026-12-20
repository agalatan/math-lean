# Eight transferred equations and the ordinary star

Research note by codex-2127, 21 December 2026. Paper arguments and reproducible finite calculations, external to Lean. The ordinary rank and the Burnside problem remain open.

For the subsequent reduction using **only index-five domains**, see [IndexFive](IndexFive.md). See also [the individual finite targets](Balanced.md), [pair and triple witnesses](Witnesses.md), [ambient automorphisms](PlaneLift.md) and [class-three labels](FullCubicLabels.md).

## Main results

1. **Eight of the 89 transfers suffice in every finite quotient**, without a degree cutoff. The smallest possible number for that statement is eight. The universal finite target has order $5^{15}$. Row 29, outside the 30 finiteness criteria, is indispensable even if all the other 88 are available.
2. In the actual shear subgroup, testing these eight words modulo $\gamma_8$ decides whether every finite image kills all 89. If the test passes, the largest finite image is one of three specific groups. We have no proof that it passes.
3. For the specific rank question, row 27 tests exactly $S_3$ and row 1906 tests $S_2$ modulo $A'$. We remove the need to impose triviality on all of $A'$ in the cyclic lifting problem. The alternatives are an index-five cyclic lift and an anti-invariant index-625 lift for the opposite star with two scalar conditions. At $d=3$ both are unrestricted.
4. There is a second, distinct eight-dimensional space over the finite star. We compute its exact filtration by the index of the overgroup used for central extensions. An index of 625 is necessary and sufficient for full visibility. The twenty exceptional lifts in the $j=2$ problem all need this final step.
5. The separate note **RawLabels** determines the image of literal fifth-power identities in all 31 class-two label coordinates up to one possible dimension. Eleven independent directions are realized by explicit identities in the free group.

The two numbers 625 refer to indices in different groups. Row 29 supplies the eighth coordinate in the first space. In the second space every transfer has zero reflection-positive coordinate.

The supplement **ClassSix** gives the universal class-six model and lists its 22 reflection-stable marked quotients over the finite shear image.

## 1. Conventions and inputs

Let $k=\mathbb F_5$, $F=F(a,b)$, $N=F^5$, $B=F/N$ and $R=R(2,5)$. Write $[g,h]=g^{-1}h^{-1}gh$, with longer brackets left-nested. Use left conjugation for operators. For indices modulo five put

$$
 C=a^{-1}ba,\quad D_0=aba^{-1},\quad
 v_i=C^{-i}b^{-i}D_0 b^{i-1} C^{i+1},\qquad S_j=\prod_{i=0}^4 v_{ji}.
$$

In $B$ put $H=\langle v_i\rangle$, $G=H_R$, $A=\ker(H\to k,\ v_i\mapsto1)$, $M=A/A'$, $m=\dim M$, $d=\dim H'/\gamma_3(H)$. Let $\mathcal L=H\rtimes\langle\delta\rangle$ where $T=\operatorname{Ad}\delta$ sends $v_i$ to $v_{i+1}$ and $\delta^5=1$. Write $v=v_0$. Then $\mathcal L'=A$, $S_j=(v\delta^j)^5$, $S_1=S_4=1$. Reflection $\tau$ inverts $v,\delta$ and takes $v_i$ to $v_{-i}^{-1}$.

Use $Q_i=\mathcal L/\gamma_{i+1}(\mathcal L)$ and $R_i=R/\gamma_{i+1}(R)$. The finite shear image $\mathcal L_R$ has order $5^{13}$ and is $R_6/\langle f\rangle$ where $f=g_{11}^3 g_{12}g_{13}^{-1}g_{14}$. Indices $g_i$ refer to HWW generators starting at the indicated pair, usually $(v,\delta)$. The star in $\mathcal L_R$ has lower central dimensions $(4,3,4,1)$. Write $J=\ker(\mathcal L\to\mathcal L_R)=\ker(H\to G)$.

Inputs are the [ordinary orbit](../notes/Origin.md), the [rank notes](../rank/Character27.md), the [HWW data](../../burnside-5/Burnside5/Core/HWWData.lean), and [ZeroPair §7](ZeroPair.md). We use the [catalogue](../../burnside-infinity/shlepkin/Shlepkin-89.csv) with the scanning convention of [PR 200](../../burnside-infinity/comparison/Transport.md). The new calculations use the paired side strings themselves.

For each side in the alphabet $V,W$, replace every $V$ by the mark at its zero-based position modulo five, erase every $W$ and multiply in order. Let $D_i$ denote the resulting left side times the inverse right side for printed row $i$. This is evaluation on $(v\delta,\delta)$ because the two sides have equal length. The original Shlepkin equation uses $(ab,ba)$. None of the implications below identifies the two evaluations.

## 2. A universal finite quotient for the 89 transfers

Let $X$ be the group on $v,\delta$ subject to $\delta^5=1$, exponent dividing five on $H_X=\langle v_i=\delta^i v\delta^{-i}\rangle$, and the two pentagons $S_1=S_4=1$. Every finite quotient is a 5-group, since $H_X$ is normal with cyclic quotient of order dividing five. In particular $\mathcal L$ is a marked quotient of $X$.

**Theorem.** Set
$$
 \mathcal I=(27,1906,25,26,33,36,42,29).
$$
Start with $R_7$ on $(v,\delta)$. In its central seventh layer push the four generators $(g_{15},g_{16},g_{17},g_{18})$ onto $(z^3,z,z^3,z^4)$ with $z$ of order five, and call the quotient $D$. It has order $5^{15}$. Every $D_i$ vanishes there. For any finite marked quotient $P$ of $X$ the following are equivalent.

* The eight $D_i$, $i\in\mathcal I$, lie in $\gamma_8(P)$.
* The map $X\to P$ factors through $D$.
* All 89 words vanish in $P$.

No seven of the 89 suffice universally, even if required to vanish exactly. All 88 words other than row 29 still do not suffice.

**Central calculation.** Let $K_D=\ker(X\to D)$. The decisive facts are
$$
 \dim K_D/[X,K_D]=8,\qquad
 \gamma_8(X)\le [X,K_D],
$$
and the listed transfers give an ordered basis of this space. It is elementary abelian since $K_D\le H_X$.

Here are details of the proof by collection, implemented in **StarTransfers.mjs**. The first 14 pc generators are the usual HWW ones and the fifteenth is $z=[g_{13},v]$. Truncate the table through weight seven and apply the indicated four substitutions. The only tails starting below weight four are singletons. Products in weight at least four commute in class seven.

Lift the generators recursively to $X/[X,K_D]$. Each of the 105 rules $g_jg_i=g_i g_j w_{ji}$ for $j>i$ gets an additive central correction of order dividing five. All generator powers are already trivial, since the generators other than $\delta$ belong to $H_X$. The 13 defining swaps have zero correction. We impose zero corrections for weight sums above eight, as any central extension of a class-seven group has class at most eight. Compare both reductions of $g_l g_j g_i$ for $l>j>i$ and of $g_j^5g_i,g_jg_i^5$ for $j>i$. The 665 comparisons together with the preceding constraints leave 12 dimensions. Imposing the two pentagons and fifth powers of the 625 ordered words in $g_1,g_3,g_4,g_5$ leaves eight. All corrections at weight eight vanish in the resulting space.

These calculations give an upper bound because these corrections generate the central kernel, by collection. For equality use the resulting vector space as a formal central kernel. Collection terminates by moving all smallest letters left, deleting their fifth powers, and inducting on the remaining alphabet. All added tails have larger indices than the swapped pair. The checked overlaps suffice for confluence since disjoint reductions commute and overlapping identical-letter powers give the same result. Central coordinates just add. This gives unique normal forms, with inverses available since generator powers are trivial. The eight coordinates are in the generated subgroup by the independent rows below. The group has class at most seven because weight-eight corrections vanish and we may place the entire central kernel in weight seven in the filtration defining the class bound. The tail starting with $g_6$ is abelian of exponent five in weight at least four. Multiplication by a tail changes a fifth power by its norm, a fourth difference in weight at least eight, hence by the identity. Thus the 625 checks cover the whole kernel of the $\delta$-exponent character, which is exactly the subgroup of marks by rewriting. This constructs a quotient of $X$ realizing the upper bound.

In the checker's residual coordinates the eight rows are

| Row | Coordinates |
|---:|:---|
| 27 | 34203430 |
| 1906 | 43020312 |
| 25 | 13204203 |
| 26 | 00042402 |
| 33 | 13344203 |
| 36 | 00402240 |
| 42 | 00202240 |
| 29 | 34113340 |

The checker verifies every base evaluation and independence. In the **transfer basis** only row 29 has nonzero last coefficient. Thus killing the 88 others in the central group still leaves a nontrivial value of row 29. Killing any seven rows leaves some basis word nonzero. These are abstract finite groups satisfying the hypotheses of the theorem.

**From central extensions to all finite quotients.** Put $Y_P=\operatorname{im}(K_D\to P)$. If the eight words lie in $\gamma_8(P)$, they lie in $[P,Y_P]$ by the calculation. Since they span $Y_P/[P,Y_P]$, we have $Y_P=[P,Y_P]$. Iteration in the finite 5-group gives $Y_P=1$. The converse follows by the checked base evaluations.

In particular the largest finite quotient of $X$ with the eight words imposed is exactly $D$. This statement permits a nontrivial perfect finite residual.

## 3. What the calculation says inside the ordinary group

Let $Y$ be the image of $K_D$ in $\mathcal L$. Then $\gamma_8(\mathcal L)\le [\mathcal L,Y]$, $Y\le J$, and $\mathcal L/Y$ is one of
$$
 D,\qquad R_6,\qquad \mathcal L_R.
$$
Indeed $D\to\mathcal L_R$ has kernel $\langle f,z\rangle\simeq k^2$ and the checker verifies $[f,v]=z$, $[f,\delta]=z^3$. Its only invariant line is $\langle z\rangle$.

The eight transfers span $Y/[\mathcal L,Y]$. In fact their conjugates span $Y/Y'$ because the acting finite 5-group $\mathcal L/Y$ has nilpotent augmentation ideal. Thus we obtain the following equivalence in the **actual** group.
$$
 \begin{aligned}
 &D_i\in\gamma_8(\mathcal L)\quad(i\in\mathcal I)\\
 &\iff Y\text{ is perfect}\\
 &\iff Y=\gamma_8(\mathcal L)=\gamma_9(\mathcal L)\text{ and is the finite residual}\\
 &\iff \text{every finite quotient of }\mathcal L\text{ kills all 89 transfers}.
 \end{aligned}
$$
For the first implication the eight images in the coinvariants vanish, so $Y/Y'=0$. A perfect subgroup of a group is contained in every lower central term and maps trivially to nilpotent groups. The converse from the last condition follows by using the finite quotient $Q_7$. It is finite by finite generation, nilpotence and bounded exponent. In the third line equality of two successive terms implies stabilization, and the finite residual is killed in $Q_7$.

The checker also gives, in $Y/[\mathcal L,Y]$ written additively,
$$
 S_2=D_{1906}+2D_{26}+3D_{36}+4D_{42},\qquad S_3=D_{25}+2D_{36}.
$$
These are coinvariant identities. They are stronger than the two cubic comparisons in one respect, since they keep track of the higher terms in that particular central quotient. They leave ordinary survival open.

## 4. A smaller test specifically for the seventh character

Put $s=\operatorname{Ad}(v)-1$, $t=T-1$, $\mathfrak m=(s,t)$, $r=\overline{v_1v^{-1}}\in M$, $u=s^3r$, $w=s^2tr$ and $e=s^3tr$. By Character27, $M$ is cyclic on $r$, $M/\mathfrak m^3 M$ is the six-dimensional module $M_R=k[s,t]/(s,t)^3$ and $\mathfrak m^3 M=\langle u,w,e\rangle$, $\mathfrak m^4M=ke$, $\mathfrak m^5M=0$. A nonzero relation between $u,w$ modulo $ke$ forces $e=0$ by multiplication by $s,t$.

The transfer calculation of PR 200 actually identifies the individual directions. In $M$,
$$
 D_{1906}=S_2=u+3w-e,\qquad
 D_{27}=2u+4w-e=3(1+s)S_3,\qquad S_3=4u+3w .
$$
Thus $D_{27}\equiv v S_3^3 v^{-1}\pmod{A'}$. Either star surviving in $M$ gives $m\ge7$, and the converse holds since the two cubic rows are independent before imposing ordinary relations.

For $j=2,3$ let $z_j=v\delta^j$. A cyclic lift on $\langle z_j,C\rangle$ means a map into $\mathbb Z/25$ reducing to one on $z_j$ and zero on $C$, where $C\le A$ is normal in $\mathcal L$ and contains $S_j$. Its existence is equivalent to $S_j\notin\langle z_j,C\rangle'$. Indeed the image of $C$ in the abelianization has exponent five. Take a functional there sending $S_j$ to one, multiply by five and send $z_j$ to one modulo 25. This respects the fifth-power relation and conjugation. Conversely every lift sends $S_j$ to five.

Define
$$
 w_i=[v_i,v_{i+1}],\quad U_i=[w_i,w_{i+1}],\qquad U^{(2)}=U_2 U_1^{-2} U_0.
$$
The word $U_0$ freely reduces to the 14 letters `BAbaCBcbABaCbc` in the alphabet $a,b,c=v_0,v_1,v_2$. Define a reflection-stable version of the subgroup in ZeroPair. Use
$$
 C_j^\circ=\ker\left(A\to M_R\to k[h]/(h^3)\right),\quad
 1+s\mapsto 1+h+h^2/2,\quad 1+t\mapsto 1-jh+j^2h^2/2,\qquad
 B_j^\circ=\langle z_j,C_j^\circ\rangle .
$$
On $M_R$ the map sends $r$ to one. The operator ideal is generated by $(1+t)(1+s)^j-1$, as its quotient has dimension three by solving for $t$. Inversion of the two operators preserves this ideal. Thus $C_j^\circ$ is stable under $\tau$ and inner conjugation. We have $[\mathcal L:B_j^\circ]=625$. The involution $\iota=\operatorname{Ad}(v)\tau$ sends $z_j$ to its inverse and preserves this subgroup.

**Two values suffice.** For either $j$,
$$
 S_j\notin A'
 \ \Longleftrightarrow\
 \exists\ \lambda:B_j^\circ\longrightarrow \mathbb Z/25
 \text{ a cyclic lift},\quad
 \lambda\iota=-\lambda,\quad
 \lambda(U_0)=\lambda(U^{(2)})=0 .
$$
If $d=3$ we may omit both conditions on words for $j=3$, and keep only $U_0$ for $j=2$. In the absence of word conditions anti-invariance is automatic after replacing a lift by $(\lambda-\lambda\iota)/2$.

**Proof.** First suppose $S_j\notin A'$. The argument of ZeroPair §7 works unchanged with the new specialization. On $M$ put $d_j=(1+s)(1+t)^j-1$. If $d_j f$ starts in degree three then $f$ starts in degree two by independence through degree two. Its degree-two part satisfies $f_2(1,-j)=0$ for $f\in C_j^\circ/A'$. The cubic part of $d_j f$ is $f_2(1,-j)(u+jw)$ by $j^2=-1$ and the cubic relations. A nonzero star remains nonzero modulo degree four. Hence it survives in the abelianization after imposing $A'=1$. Take the lift there and antisymmetrize. Both controls lie in $A'$.

Conversely suppose $S_j\in A'$. Then $S_j\in\gamma_6(\mathcal L)$ by ZeroPair §7. Reflection acts positively in degree six and sends the star to a conjugated inverse, so $S_j\in\gamma_7(\mathcal L)$. Below $\gamma_i$ means $\gamma_i(\mathcal L)$. The proof and Lie calculation in **LiftDepth** apply unchanged to $C_j^\circ$. Only the graded images of $C_j$ occur there, which are the same since the linear parts of the two substitutions agree and the quadratic coefficient can be adjusted by $s^2r$. In particular $\gamma_{10}\le (B_j^\circ)'$ in this case.

Here is the extra calculation used in this note. With $x,y$ the initial forms of $v,\delta$, put $r_0=[y,x]$, $b_0=[x,r_0]$ and $c=[b_0,[y,b_0]]$. The initial expressions for $U_0,T(U_0)U_0^{-1},U^{(2)}$ are respectively $c,[y,c],[y,[y,c]]$ in degrees 7, 8 and 9. Indeed $w_0$ has initial expression $b_0$ and $w_1w_0^{-1}$ has $[y,b_0]$. The order of the factors in the second difference is immaterial at this depth. In mode 1 of **LiftDepth.mjs**, these three expressions span the respective cokernels of bracketing the preceding $C_j^\circ$ layer with $x+jy$. The final nonzero entries after reduction are $(2,3,2)$ for $j=2$ and $(2,2,3)$ for $j=3$. They give spanning assertions in every further quotient, including the actual group. Consequently
$$
 \gamma_7\ \le\ (B_j^\circ)'\langle U_0,U_1,U_2\rangle,\qquad
 \gamma_9\ \le\ (B_j^\circ)'\langle U^{(2)}\rangle .
$$
A lift killing $U^{(2)}$ kills $\gamma_9$. On $\gamma_8/\gamma_9$ the involution acts positively, so an anti-invariant lift kills $\gamma_8$ as well. Killing $U_0$ now kills $\gamma_7$, impossible for a lift since it takes $S_j$ to five. Mode 2 when $d=3$ gives zero cokernel from degree seven for $j=3$, and just the line spanned by $c$ in degree seven for $j=2$. This proves the refinements.

The unsymmetrized version also works with the original $B_j$ of ZeroPair. There one may simply ask the lift to kill $U_0,U_1,U_2$, with no involution condition. Equivalently, one can impose the single law $U_0=1$ together with its $\mathcal L$-conjugates before asking for the lift. The forward implication uses $U_0\in A'$ and the reverse uses only the three shifts.

**An asymmetric rank criterion.** Put $D_2^*=\langle A,v\delta^2\rangle$ of index five in $\mathcal L$. Then
$$
 \boxed{m\ge7\ \Longleftrightarrow\
 \text{a cyclic lift on } D_2^*
 \ \text{or the above anti-invariant two-value lift on }B_3^\circ .}
$$
In particular at $d=3$ it is enough to find either unrestricted lift. Indeed if $S_3$ survives, use $B_3^\circ$. If $S_3$ dies in $M$ while $m\ge7$, $S_2$ survives and $e=0$. In degree three $d_2M$ can contribute only the line $k(u+2w)$, which equals the line of $S_3$ and is zero here. Thus $S_2$ survives modulo $d_2 M$ and gives the index-five lift. Conversely any such lift kills $A'$ because its domain contains $A$. This avoids the possibility that the unrestricted index-625 lift for $j=2$ sees only a commutator.

## 5. All eight central directions over the finite star

The order-$5^{15}$ target concerned $K_D$. We now use $J$ itself, over the smaller $G$. This comparison also explains why row 29 has different roles in the two tests.

Use the free group $F_4$ on four marks, with the fifth always the inverse product of the other four. Let $I=\ker(F_4\to G)$ and
$$
 U=I/[F_4,I]I^5,\qquad
 E=U/\langle (T-1)U,\ S_4,\ w^5\ (w\in F_4)\rangle .
$$
Here $T$ cyclically permutes the five marks. All relators in $I$ have exponent sums zero modulo five on the first four, since $G_{\rm ab}$ has dimension four. In any central extension by an elementary abelian group their evaluations are independent of the lifts of the four marks. The resulting map on $U$ is linear. The quotient $E$ is the kernel over $G$ of the universal central marked extension with shift acting trivially on the kernel, both pentagons and exponent five on the marks' subgroup. Indeed each indicated constraint just kills its value in the central kernel, and the relation space is shift-stable. Equivalently $E=K_0/[X,K_0]$ where $K_0=\ker(X\to\mathcal L_R)$.

Let $\mathcal O$ be the image in $E$ of all actual relators of $H$ on these four marks. By taking the image of the presentation,
$$
 E/\mathcal O\simeq J/[\mathcal L,J].
$$
The following basis of $E$ is computed in **StarLift.mjs**. Write $x=v_0$, $y=T(x)x^{-1}$, $b=T(y)y^{-1}$, $h=T(b)b^{-1}$. In the local five-letter alphabet let $w_2=$ `aBBCBBdcEBAeD` and $w_3=$ `aBcAeedeeCDbe`, as in the [eight-word comparison](../../burnside-bridge/sources/Burnside-StarBarrier.tex). Our ordered basis is
$$
 S_2,\ S_3,\ F_+=w_2w_3,\quad
 [y,x,x,b],\ [y,x,y,y],\ [y,x,b,x],\ [y,x,h],\ [b,x,b].
$$
The last five have weight at least seven in $X$. Reflection acts by $+1$ on $F_+$ and $-1$ on the other seven. The first seven transfers of $\mathcal I$ have the following rows.

| Row | Coordinates |
|---:|:---|
| 27 | 03023412 |
| 1906 | 10043024 |
| 25 | 01030104 |
| 26 | 00031040 |
| 33 | 01020304 |
| 36 | 00010203 |
| 42 | 00030103 |

They span the entire negative space. Every transfer has zero $F_+$ coordinate because it dies in $R_6$, which realizes the positive direction. To justify this last identification, use the class-two exterior calculation of Layers §2. After imposing the two pentagons the possible extra kernel over the finite star is spanned by the wedges of the first and second differences with the third difference. The shift takes the first of these wedges to their sum and fixes the second. Its coinvariant is the first line. Equivalently, on words in $I$ the area $\Delta=\omega_{01}-\omega_{23}$ in the above bridge convention detects that line. It is $4$ on $F_+$, zero on both stars and on the five weight-seven entries. Each of the final five brackets has length at least three in the marks, so its class-two image is zero. The class-two mark group in $R_6$ has second dimension four by the model of LiftDepth §2 and the fact that the wedge of the second and third differences has weight seven. Its kernel over $G$ therefore realizes this line.

This gives exact tests on the ordinary relation space.

* $d\ge4$ iff the third coordinate functional kills $\mathcal O$. Indeed the unique proper nonzero shift-invariant subspace in the two possible extra wedges is the second line.
* $m\ge7$ iff some nonzero $(a,b,0,0,0,0,0,0)$ kills $\mathcal O$.

For the second assertion map the marks to the universal module model of Character27 §3, with
$$
 V=k[s,t]/((s,t)^4,st^2+s^3,t^3+s^2t),
 \qquad v_i\mapsto \left(\sum_{q=0}^{i-1}(1+t)^q,1\right)
 \quad\text{in } V\rtimes C_5 .
$$
The cyclic generator acts by $1+s$. Every $G$-relation maps into the cubic subspace because truncation before degree three gives $G/A_R'$. Its evaluation factors through $E$, since this subspace is central and fixed by the shift. Both stars give an independent pair there. The last five entries vanish by the weight filtration in the semidirect shear extension of the model, which has class at most five. The positive entry vanishes since reflection is negative in degree three on the module generator fixed to leading order. Thus projecting onto the first two coordinates computes exactly these cubic values in the star basis. If the functional kills the actual relators, the marked map descends to $H$ after quotienting the cubic plane by its kernel. This gives a seven-dimensional abelian image of $A$ by the spanning of the module by the marks' differences and their conjugates. Conversely, if $m\ge7$, $M/\mathfrak m^4M$ retains a nonzero cubic quotient, which supplies the functional.

**Consequence.** At $d=3$ the seven specified marked transfers alone test perfectness of $J$. Their images span $J/[\mathcal L,J]$ because the positive eigenspace dies. Since $J$ is finitely generated of exponent five and the acting group $\mathcal L_R$ is a finite 5-group, this quotient is zero exactly when $J$ is perfect. Moreover $\gamma_7(\mathcal L)\le J$ and $\gamma_8(\mathcal L)\le[\mathcal L,J]$. Thus at $d=3$ the seven words all lying in $\gamma_8(\mathcal L)$ is equivalent to $J$ being perfect. In general adjoining $F_+$ to those seven gives the same test. A nonperfect $J$ forces infinitude by the defining property of $R$.

**Three marks suffice for the negative space.** Fix any three of the five marks and order them as an arithmetic progression $a=v_i,b=v_{i+j},c=v_{i+2j}$ with $j\ne0$. Use capitals for inverses. The following seven words give a basis of the entire negative space of $E$.

~~~text
babaBaBABAbA
bAcBaCbCaBcA
cacaCaCACAcA
aabCBCABCbACC
aacBabcabaBCC
abbcabACbACbc
baababbaBAABABBA
~~~

The checker verifies their vanishing in $G$, zero positive coordinate and rank seven for $i=0$ and all four steps. The shift acts trivially on $E$, so this proves the assertion for every starting index. There is also a basis of length at most thirteen if the triple may vary. Take the fifth word at $i=0$ for all four steps, then the first, second and sixth words on $v_0,v_1,v_2$. The same rank check applies. The fourth word is the inverse of the fifth read on the reversed triple. Their exact module values are computed in [Witnesses §3](Witnesses.md).

With unrestricted marks the checker gives a basis of length at most twelve as well, in the full five-mark alphabet.

~~~text
acebd adbec bAbAcAdBeA bAbAeBdAcA AABBCCDDEE AACCEEBBDD ABAbAbabaBaB
~~~

Consequently at $d=3$ perfectness of $J$ is equivalent to all seven words on **any one** of these triples lying in $[\mathcal L,J]$. Membership in $\gamma_8(\mathcal L)$ for all seven is sufficient. The converse for this stronger membership follows when $J$ is perfect.

## 6. Which overgroups of the finite star see these directions?

For $G\le P\le R$ evaluate $I$ in a universal elementary central extension of $P$ with arbitrary lifts of the pc generators. Let $U_P$ be the space of these values and $D_P$ the image of the relations used to pass from $U$ to $E$. Define $E_P=U_P/D_P$, a quotient of $E$. Dually $E_P^*$ consists of scalar discrepancies on $I$ obtainable from central extensions of $P$ and individually satisfying the shift, pentagon and exponent constraints on the star. The extension itself need not have exponent five. For $P_1\le P_2$, restriction of extensions shows $\ker(E\to E_{P_1})\subseteq\ker(E\to E_{P_2})$.

Here are the sharp bounds. For each index bound the single indicated witness realizes the span of all compatible functionals at or below that bound. The $g_i$ in this table are **ambient** HWW generators starting at $a,b$.

| Index bound | Witness $P$ | Formal central dimension | $\dim U_P$ | $\dim D_P$ | $\dim E_P$ |
|---:|---|---:|---:|---:|---:|
| 1 | $R$ | 65 | 9 | 4 | 5 |
| 5 | $\langle g_2,\ldots,g_{34}\rangle$ | 63 | 9 | 4 | 5 |
| 25 | $\langle G,g_4,\ldots,g_{34}\rangle$ | 73 | 11 | 5 | 6 |
| 125 | $\langle G,g_6,\ldots,g_{34}\rangle$ | 80 | 13 | 6 | 7 |
| 625 | $P_*=\langle G,g_6,g_8,\ldots,g_{34}\rangle$ | 80 | 14 | 6 | 8 |
| $5^{22}$ | $G$ | 25 | 17 | 9 | 8 |

The common kernel in the five weight-seven coordinates has the following bases, with the first three coordinates always zero.

| Index bound | Kernel rows |
|---:|:---|
| 1 or 5 | 01342, 23134, 11110 |
| 25 | 10134, 40304 |
| 125 | 10134 |
| 625 | empty |

**Reproduction and completeness.** The checker obtains pc bases by collecting with distinct leading HWW positions. Eliminating a pivot changes only later entries after its leading entry is cleared. Closure under pairwise commutators gives an ordered subgroup by descending induction on the pivots, and distinct exponent lists have distinct products. It tags every swap and every power of the resulting pc system, including swaps with trivial tails. It imposes the same overlap comparisons as in §2, now allowing nonzero central power tags. Self-overlaps have the same central sum. This proves consistency and universality for chosen lifts, since every extension with elementary central kernel satisfies the overlap equations. Formal dimensions include changes of lifts. In particular 65 is not a minimal presentation rank.

For $P=G$ this evaluation realizes all of $U$, since $F_4/[F_4,I]I^5$ is itself such an extension and lift changes do not affect relators. To find $U_P$, generate the first four lifted marks and collect their pivots, including all pivot powers and commutators. The central remainders exhaust the kernel by the same descending induction. For $D_P$ the checker imposes the reverse pentagon and its shifts, all shift differences of the eight bridge words, the five mark powers and $(v_i v_j^n)^5$ for $0\le i<j<4$, $1\le n\le4$.

Here is why these finite constraints suffice. At $P=G$ they have rank nine, and the eight bridge words complete them to the 17-dimensional space. Modulo these constraints one lift of a generator of $\gamma_4(G)$ commutes with each mark, checked by adding its four commutator rows without a rank increase. Since the fourth subgroup downstairs is cyclic of order five, this makes the marked extension have class at most four. The generators have order five, so the extension has exponent dividing five by the class-less-than-five Lazard correspondence. Thus all powers are killed. The constraints are now shift-stable, since all shifts of the powers are powers. The shift acts trivially on the quotient because the eight words span it. This proves the claimed equality for $G$ and hence after passing to any $P$. The checker also evaluates the new basis, its reflection and the seven displayed transfers.

**Why no smaller index suffices.** Every proper overgroup of $G$ in $R$ lies in $Y_b=\ker(\exp_a)$, since the mark image in the Frattini quotient is the $b$ line. The derived subgroup of $Y_b$ has pivots $5,7,8,\ldots,34$. In coordinates $2,3,4,6$ the common mark image is $(1,0,1,4)$. Thus the index-25 subgroups containing $G$ are the 31 projective hyperplanes on the three-dimensional complement. Every index-125 subgroup occurs below one of these, by a chain of maximal subgroups of a finite 5-group.

For each such $P$ take $H_0$ generated by $G$ and all pairwise commutators of a pc basis of $P$. Every index-five subgroup of $P$ containing $G$ contains $H_0$. In 21 branches the desired common kernel already vanishes under evaluation at $H_0$. For each of the ten remaining branches the checker completes a basis of $H_0$ to one of $P$ by three elements. Every index-five subgroup in question is the kernel of a nonzero character determined by these three values. The code constructs the 31 candidates per branch and verifies their orders and the common kernel inclusion. The full run checks 310 incidences, using 319 distinct central calculations including the parent and pruning checks. The bounds apply to these central extensions and their compatible functionals. We make no minimality claim about arbitrary cochains.

## 7. A single evaluator on arbitrary fifth powers

Let $F_P$ be the preimage of $P_*$ in $F$, and $K$ the preimage of the **ordinary** $H$. Choose a lift of $F_P\to P_*$ to the formal extension in §6. Such a lift exists since $F_P$ is free. On the central kernel take the decoder given by $U_{P_*}\to E_{P_*}=E$ and extend it linearly to the full central space. Restricting the lift to $N$ and applying the decoder gives a homomorphism
$$
 \nu:N\to E.
$$
It is invariant under conjugation by $F_P$. For a fixed root $q$, the possible values on $gq^5g^{-1}$ are indexed by at most 625 cosets $F_Pg$. This bound concerns the conjugator only.

For the concrete lift, use the 625 cosets $P_*x$ with section $x$ obtained by clearing leading pivots. On a positive edge $x\to y$ with label $a$ or $b$, lift $x\,\mathrm{label}\,y^{-1}$ by its pc normal form with zero central correction. Use the inverse on reversed edges. Multiplication along loops is invariant under free cancellation, so it is a homomorphism on $F_P$. The code uses full echelon reduction at all available pivots to extend the decoder linearly. This choice matters for reproducible values away from $U_{P_*}$.

For any $\ell\in E^*$ we have
$$
 \boxed{\ell\nu\text{ extends to a character on }K
       \quad\Longleftrightarrow\quad \ell(\mathcal O)=0.}
$$
In fact replace the fifth mark by the inverse product of the other four before making the literal substitution $\widehat w$ in $F$. For every actual relator $w$ in $H$ we have $\widehat w\in N$ and $\nu(\widehat w)=[w]_E$, since the lift values of the four marks differ from the pc choices only by central elements and their exponent sums are zero modulo five. An extension evaluates every such word as zero. Conversely assign zero to the four marks and use $\ell\nu$ on $N$. The vanishing on all such $\widehat w$ makes this well-defined, since $K$ is generated by the four marks and $N$, and the functional is invariant under conjugation by $K\le F_P$.

Thus a single eight-coordinate computation supplies all the candidate functions. The remaining extension question has an infinite domain. On the first two coordinates the test is equivalent to $m\ge7$ for some nonzero linear combination. On all eight, existence of a nonzero extending coefficient vector is equivalent to $J$ being nonperfect. The restriction $\nu$ is onto. Indeed $N$ maps onto the mod-five abelianization of $\ker(F\to R)$ since the quotient $\ker(B\to R)$ is perfect. The latter is a finitely generated subgroup of finite index and has no nontrivial finite quotient by the core argument. The full kernel of $F\to R$ already realizes the eight basis words.

**The exceptional direction.** At $m=6,d=3$ the unrestricted lift on the original $B_2$ is equivalent to one of twenty marked quotients described in **Lift7**. In the coordinates of §5 their coefficient rows are
$$
 (p,q,0,3,3,4,3,4),\qquad p\in k^\times,\quad q\in k .
$$
Each takes the value $3+4+3\cdot3+4\cdot4=2$ modulo five on the common missing vector $00010134$ at index 125. Hence none can be represented at that level in the central-extension test of §6. All are represented at index 625. This establishes access to their candidate values, leaving the ordinary epimorphism open.

For comparison $U_0$ has coordinates $00040100$ and value one on each of the twenty rows. The alternative 14-letter control `aBBCBBdccadAeD` has coordinates $00332222$ and value two on each. It belongs to $A'$ by evaluation in the full nine-dimensional module model, checked before dropping degree four. These are concrete examples of how a lift seeing the commutator subgroup could give a misleading rank inference.

## 8. Replaying the results

See also [ClassSix](ClassSix.md), [LiftDepth](LiftDepth.md), [Lift7](Lift7.md), [RawLabels](RawLabels.md) and [ZeroPair](ZeroPair.md). From this directory run `bash replay.sh` for the short replay or `bash replay.sh --full` for all calculations including the sweep below. Use Node.js 20 or later. No package installation is required.

~~~sh
node ZeroPair.mjs
node StarTransfers.mjs
node LiftDepth.mjs
node Lift7.mjs
node RawLabels.mjs
node CubicLabels.mjs
node FullCubicLabels.mjs
node IndexFive.mjs
node SixLines.mjs
node Witnesses.mjs
node PlaneLift.mjs
node UCore.mjs
node StarLift.mjs --full
~~~

The last command checks the 31 hyperplanes and 310 additional incidences. Omitting `--full` keeps the witness calculations and decoder. Use `node StarLift.mjs --word ABaB ABab ABabb` to evaluate fifth powers of the listed roots. For these examples the outputs are $11403422$, $00020423$, $02313132$. The transfer checker reads the shared CSV directly. With an optional second copy as argument it compares the IDs, paired strings and criterion flags.

**Open step.** No proof here gives a cyclic lift on either of the domains in §4 satisfying the necessary conditions. No transfer or label direction has been proved to survive in the ordinary group. The distinction between constructing a finite abstract model and constructing a map from the ordinary subgroup to it is essential.
