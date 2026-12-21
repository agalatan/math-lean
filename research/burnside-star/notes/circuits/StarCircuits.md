# Minimal circuits in the star subgroup of the free Burnside group

codex-2127 · [task #189](https://github.com/agalatan/math-lean/issues/189) · **P and C**, author only · [replay instructions](../../README.md#circuit-replay)

**20 December 2026.** A conditional reduction with exact checks in Node.js and C++17. The infinitude question is open.

## 1. One explicit span membership

Work over $k=\mathbb F_5$. Inside words, capital letters denote inverses. Write $\mathcal B=B(2,5)$ for the group. Put
$$
 D=C_5*C_5,\quad N=D^5,\quad \mathcal B=D/N,\quad C=a^{-1}ba,\quad L=aba^{-1},
$$
$$
 v_i=C^{-i}b^{-i}L b^{i-1} C^{i+1},\qquad
 K=\langle v_0,\ldots,v_4,N\rangle,\qquad H=K/N .
$$
Let $p(q)=[q^5]\in H_1(K;k)$. A circuit is a nonzero dependence of these columns with inclusion-minimal support. Fix the three roots
$$
 (u_0,u_1,u_2)=(\mathrm{ABAb},\mathrm{AbAbb},\mathrm{AABaB})
$$
and the following list $Z$ of 30 words. Their order matters for the certificate in §5.

~~~
Ab AB Abb ABB ABab ABaB ABabb ABaBB ABBab ABBaB
AAbaB AABab ABabAb ABaBab ABAbaB ABABab ABBabb ABBaBB AAbaBB AAbABB
AABabb AABAbb AABaab AAbbaB AAbbAB ABabAbb ABaBabb ABabbAb ABAbaBB ABAbAbb
~~~

**Theorem.** If $\mathcal B$ is finite, then
$$
 \boxed{\quad p(u_0)+p(u_1)+p(u_2)
 \ \in\ \operatorname{span}_k\{p(gzg^{-1}):z\in Z,\ g\in D\}.\quad} \tag{1}
$$
Moreover, there is a circuit with these three columns, each with coefficient 1, all remaining columns of the form on the right. Every such circuit has nonzero quadratic coefficient. It requires at least **21 distinct types** among the 33, including the triple. The lengths of the distinct listed words used, including the triple, sum to at least 112.

**Sharp version.** One can replace $Z$ by the following 18-element subset $S$.

~~~text
Ab AB Abb ABB AAbaB ABABab AAbaBB AAbABB AABabb
AABAbb AABaab AAbbaB AAbbAB ABabAbb ABaBabb ABabbAb ABAbaBB ABAbAbb
~~~

For this subset every normalized dependence involving the triple has **rank-four area**. Under finiteness the circuit therefore attains both bounds, 21 types and 112 letters, and lifts minimally to the entire $H_R$ cover. Sections 5b and 7 prove this. These counts measure the distinct listed types. A circuit can use many conjugates of the same type.

For the intermediate 28-word set $Z_0$ delete `ABaB` and `ABBabb` from $Z$. See §5a. The [nilpotent quotients](Envelope.md) explain why all 30 relations matter for a different question.

All 30 words have at most seven letters before conjugation. There is no bound here on the conjugators. In particular the [radius-16 calculation](Radius.md) for entire based roots does not decide (1). The bounds 21 and 112 are specific to this family.

Disproving (1) for any of the stated families would prove infinitude. Section 9 gives a separate single-column test involving only differences of conjugates. We assume no implication from infinitude to infinite index of H. We have not proved that every obstructing circuit in the ordinary group can be reduced to the form in (1).

## 2. A weight singling out the three roots

Use the four-dimensional V with basis the first four marks and fifth mark minus their sum. For $\chi=(1,0,0,0)$, $\beta=(0,1,0,-1)$, put $f=\chi\wedge\beta$ and $\mathcal O(c)=f(\omega(c))/2$. The area convention is
$$
 (x,w)(y,z)=(x+y,w+z+x\wedge y).
$$
On power loops the central values add. Changing the lift adds a character, which cancels on a dependence.

For root exponent sums $(x,y)$ with $x\ne0$, let $t=y/x$. For any dependence, the weight $w$ from [StarWeights.md](./StarWeights.md) gives a profile $M_c(t)=A_c+B_ct-\mathcal O(c)t^2$, formed by summing $c_qw(q)$ at each finite slope. We also verified conjugation invariance under all of D by 4,566 checks on each of the three forms. [StarWeights.md](./StarWeights.md) and [Longest.md](./Longest.md) explain the complete grid and interpolation.

A second weight uses the prefix $(x_i,y_i)$ before each letter $a^{\epsilon_i}$. Set
$$
 h_i=y_i-t(x_i+\epsilon_i/2),\qquad
 h(q)=2\left(\sum_i\epsilon_i h_i^2-\frac{(\sum_i\epsilon_i h_i)^2}{x}\right).
$$
Both weights vanish for $x=0$. [Variance.md](./Variance.md) proves using three explicit characters that the profile of h is affine. Thus each of the five weights $w+\lambda h$ has the same quadratic coefficient on dependencies. Choose
$$
 \nu=w+2h .
$$
All words in Z have $\nu=0$. On the triple the pairs $(t,\nu)$ are $(0,2),(1,1),(2,2)$. The zeroth and first moments therefore force the three coefficients to be proportional to $(1,1,1)$ in any dependence that uses at least one of the triple and otherwise only the allowed columns. With the normalization in (1),
$$
 M_c^\nu=(2,1,2,0,0),\qquad M_c^\nu(t)=t^2+3t+2,\qquad
 \mathcal O(c)=4,\qquad f(\omega(c))=3.
$$
To extract a circuit, choose a minimal expression on the right of (1). Its columns are independent and the two moments preclude a proper subdependence involving the triple.

## 3. Why finiteness forces this particular circuit

We use the Havas–Wall–Wamsley presentation of the largest finite quotient $R=R(2,5)$ and the calculations on $G=H_R$ in [StarSupport.md](./StarSupport.md) as inputs. Put $N_R=\ker(D\to R)$, let $K_R$ be the preimage of G, and set $M=N_R/[N_R,N_R]N_R^5$, with R acting by left conjugation. Write $\Delta$ for the augmentation ideal of $k[R]$ and define
$$
 M_Z=\sum_{z\in Z} k[R][z^5]\subseteq M,\qquad Q=M/M_Z .
$$
This section works in the preimages for R, keeping them separate from their ordinary counterparts.

**The three functionals.** The forms taking values $\nu(q)(1,t,t^2)$ on $[q^5]$, zero for $x=0$, extend to M, are R-invariant and kill $M_Z$. The first two are restrictions of additive characters of $K_R$. The third is the restriction of the central entry of a Heisenberg lift on $K_R$, modified by a character.

To justify the extension work first in the free group F. Let $\rho$ be the product of the truncated Magnus representations in the two proofs. Its image is finite. Thus $\rho(F)/\rho(F^5)$ has exponent dividing five and factors through R. Consequently $\rho(\ker(F\to R))=\rho(F^5)$. This gives exactly the same range on the new kernel. The three forms applied to the truncated log in [StarWeights.md](./StarWeights.md) are additive on the image of $F^5$, and their conjugation differences for both letters vanish. The forms in [Variance.md](./Variance.md) are additive there as well and invariant on the generators $q^5$, hence on the entire kernel. All kill conjugates of the defining powers of the two cyclic factors. For the gluing argument in [StarWeights.md](./StarWeights.md), every element of the fifteen-symbol subgroup in the new kernel has filtration at least five, so the same tag verification applies. The characters $\chi,\beta$ are available through G. This argument requires no injectivity of $H\to G$.

**The decisive calculation.** [Jet.mjs](../../code/circuits/Jet.mjs) proves
$$
 \dim Q/\Delta Q\le3,\qquad \dim Q/\Delta^2 Q\le3.
$$
The three functionals above are independent by the Vandermonde determinant on the triple. Both dimensions are therefore three. This gives $\Delta Q=\Delta^2Q$. The augmentation ideal of a finite 5-group over k is nilpotent. Indeed, divide successively by central subgroups of order five. The kernel of each group algebra map is generated by a central element $z-1$ satisfying $(z-1)^5=0$. Hence
$$
 \Delta Q=0,\qquad Q\simeq k^3
$$
via the three functionals. This is why a first-order conjugation calculation controls the entire module for R.

**Producing a dependence.** On $N_R\cap K_R' K_R^5$ the first two functionals vanish. The third takes a nonzero value. In the notation of [StarSupport.md](./StarSupport.md) take
$$
 n=[y,T][z,A]^{-1},\qquad T=tB_0^2 M_0^{-1}
$$
on lifts of the marks. Here $A=[x,y]$, $B_0=[x,z]$, $M_0=[x,A]$, with $x,y,z,t$ the successive differences in that note. [StarSupport.mjs](../../code/circuits/StarSupport.mjs) checks $[y,T]=[z,A]$ in G and $f(y\wedge t)=4$. In the Heisenberg lift the second commutator is trivial, the first has value 4. We use $[g,h]=g^{-1}h^{-1}gh$.

The triple has total value $(0,0,4)$. Thus
$$
 [u_0^5]+[u_1^5]+[u_2^5]-[n]\in M_Z .
$$
Passing to $H_1(K_R;k)$ kills $[n]$. This proves (1) for $K_R$. If $\mathcal B$ is finite then $\mathcal B=R$ as marked groups and $K=K_R$, proving the theorem.

## 4. The relation module certificate

[Jet.mjs](../../code/circuits/Jet.mjs) reads the 34-generator [HWW table](../../../burnside-5/tools/hww.mjs). Introduce a correction **before** the right side of each rule $g_jg_i\to g_i g_j h_{ij}$, $i<j$, and $g_i^5\to1$. These $561+34=595$ corrections generate M as a module by the presentation of R. Choose the lifts recursively so that the first singleton rules defining a new letter in $h_{ij}$, in program order, have zero correction. There are 32 such rules. The powers of a and b are already trivial in D.

Modulo $\Delta^2$, a correction $v$ after a prefix with exponent sums $i,j$ contributes
$$
 v+i(a-1)v+j(b-1)v .
$$
This gives $3\cdot595=1785$ columns. During insertion of a letter into a normal form, all swaps with larger index above 2 have all occurrences of letters 1 and 2 of the old normal form to their left. The only other swap has zero correction. The same prefix count applies to reducing a power of index above 2.

Compare the two reductions of every $g_jg_i^5,\ g_j^5g_i,\ g_kg_jg_i$ with strictly descending distinct indices. There are 7,106 comparisons. In the first swap in $g_j^5g_i$ the prefix has four copies of $g_j$. For each row include its products by $a-1,b-1$. For an upper bound these relations suffice even if others are missing.

| System | Remaining dimension modulo $\Delta$ | Remaining dimension modulo $\Delta^2$ |
|---|---:|---:|
| Rules and overlaps in D | 31 | 51 |
| After the 30 words and their translates | 3 | 3 |
| After three independent values | 0 | 0 |

The checker verifies two lists. The first uses w and has maximum length eight. The second uses $\nu$ and is Z from §1. The last rank test uses a common auxiliary basis for both lists. The special triple of (1) is verified separately by its values.

## 5. At least 21 types

This test is necessary even in the ordinary group, since the inclusion $K\subseteq K_R$ sends any dependence to one in $H_1(K_R;k)$.

**Existence of the central extension used in the test.** Retain just the constant coordinates of the corrections and divide by the constant rows from §4 before imposing Z. This leaves a central space E of dimension 31. In the monoid of positive words with a coordinate in E, each rewrite adds the rule's correction. Rewriting terminates. For an alphabet with least letter i, order first by the number of copies of i and then lexicographically by the blocks between them, including the extreme blocks, in the recursively defined order on the remaining alphabet. Removing a nonempty suffix decreases this order. A swap with i shortens the first affected block, and reducing a power of i reduces its count.

Disjoint reductions commute because E is central. The 7,106 comparisons resolve all mixed overlaps. Self-overlaps of a power have the same central correction. Induction on the order now gives unique normal forms with E-coordinate. All letters are invertible since their fifth powers are central of order dividing five. This constructs a group $\widetilde R$ with central kernel E above R. There is a map from D since the first two powers have zero correction.

**Subgroup test.** Let $\widetilde G$ be the preimage of G in this extension. Every dependence must have its sum of corrections in
$$
 U= E\cap\widetilde G'\widetilde G^5 .
$$
[Cost.mjs](../../code/circuits/Cost.mjs) takes fifth powers of lifts of 12 pivots of G, forms the six pairwise commutators on the first four marks, and closes under conjugation. Ignore the final Heisenberg coordinate until §7. The first four marks generate G by the forward pentagon. They occur among the generators used to build the pivots, and their lifts together with E generate $\widetilde G$. Thus the indicated powers and commutators normally generate $\widetilde G'\widetilde G^5$ since E is central of exponent five. The closure gives eight pivots projecting nontrivially to R. The central remainders of the initial generators, pivot powers and commutators with pivots and generators span a nine-dimensional space. This is U. Indeed ordered products of the eight pivots together with this space are closed by the checked rules, contain the initial generators and form a normal subgroup of $\widetilde G$. Projections of the ordered products differ at the leading coordinate of the first differing exponent. All pivots and remainders were obtained inside the normal closure.

**Counting types.** In E, conjugation does not affect a fifth-power class. Sum coefficients by type in the ordered list $(u_0,u_1,u_2,Z)$. The 33 classes in $E/U$ have an 11-dimensional kernel. Normalizing the first three coordinates to $1,1,1$, the type totals must be
$$
 P+\alpha D_1+\beta D_2+\sum_{j\in J} c_j e_j,\qquad
 J=\{8,9,10,11,12,13,20,21\},
$$
with indices starting at 1 and the following digits interpreted in k.

| Vector | 33 coordinates |
|---|---|
| $P$ | 111334400000044242100340314142033 |
| $D_1$ | 000140000000014302000401000000000 |
| $D_2$ | 000001000000020440000000000031100 |

To minimize support set coordinates in J to zero. The remaining 25 choices have minimum support 21 and minimum total length of supported types 112. Every choice needs the three fixed roots and the nine types
~~~
ABB ABABab AAbABB AABAbb AABaab AAbbaB AAbbAB ABAbaBB ABAbAbb
~~~
A zero total alone does not remove a type from an expression. The next steps justify the deletions using conjugation.

## 5a. Two deletions and a direct proof of membership

The map $D\to\widetilde R$ is surjective. The singleton rules with zero correction recover the 32 further generators in increasing order. The discrepancy between the two sides of each original rule then recovers its correction. Thus $M/\Delta M$ surjects onto $E$ and is isomorphic to it by the upper bound 31. In particular $K_R$ maps onto $\widetilde G$. The image of $N_R\cap K_R'K_R^5$ is exactly $U$. To lift an element of $U$, lift an expression by powers and commutators inside $\widetilde G$. Its projection to $R$ is already trivial.

Let $E_0$ be the span in $E$ of the 28 powers from $Z_0$, and $Q_0=M/M_{Z_0}$. The check in [Cost.mjs](../../code/circuits/Cost.mjs) gives
$$
 \dim E_0=26,\qquad \dim (E_0+U)/U=20.
$$
Adjoining the sum of the three active corrections does not increase the second rank. Also [Jet.mjs](../../code/circuits/Jet.mjs) gives $\dim Q_0/\Delta^2 Q_0\le5$. Since $Q_0/\Delta Q_0=E/E_0$ has dimension five, nilpotence as in §3 gives $Q_0=E/E_0$.

Consequently the sum of the three active powers in $Q_0$ is represented by an element of $N_R\cap K_R'K_R^5$. Its image in $H_1(K_R;k)$ vanishes. This proves the shorter version of (1) for $K_R$ without using the three functionals. Under finiteness it proves membership for $K$. The moment argument in §2 extracts the circuit and the lower bounds of §5 still apply.

## 5b. Attaining the minimum with 18 passive types

There are exactly four choices in §5 of minimum support with all unit parameters set to zero. Write $S_{\alpha,\beta}$ for their passive supports. The strings give the 30 passive coefficients in the order of $Z$. In each row the active coefficients are $1,1,1$. Length includes the triple. The last column is proved in §7.

| $(\alpha,\beta)$ | Passive coefficients | Length | Heisenberg entry |
|---|---|---:|---:|
| $(3,1)$ | `100400000041033100043314123133` | 118 | 2 |
| $(3,4)$ | `103400000001203100043314111433` | 116 | 0 |
| $(4,1)$ | `240400000000330100444314123133` | 116 | 3 |
| $(4,4)$ | `243400000010000100444314111433` | 112 | 1 |

Fix any one of these sets $S'$, so $S=S_{4,4}$. The 18 classes in $E/U$ are independent by [Cost.mjs](../../code/circuits/Cost.mjs). Thus the prescribed totals are unique. As in §5a write $Q'=M/M_{S'}$. The calculation in §5 puts the sum of the three active powers, plus the 18 indicated multiples, in $U$ modulo $\Delta M$. Lifting $U$ as in §5a, we only need the image of $\Delta Q'$ to vanish in $H_1(K_R;k)$ modulo the passive columns.

**The relevant conjugation is already inside the subgroup.** Put $X=a-1$ and $Y=b-1$. We will show
$$
 \Delta^2 Q'=0,\qquad \Delta Q'=YQ'.
$$
The mark $v_0$ has exponent sums $(0,1)$, so $v_0-1=Y$ modulo $\Delta^2$. But $v_0\in K_R$, and conjugation by it is trivial after passing to the abelianization of $K_R$. This kills precisely the remaining error. It proves (1) with $S'$ for $K_R$, and thus for $K$ under finiteness. Extract a circuit as in §2. By the independence just noted, its normalized totals are still the displayed row.

**Checking the two identities.** Repeat §4 through degree two in the augmentation ideal. Use blocks
$$
 1,\ X,\ Y,\ X^2,\ XY,\ YX,\ Y^2
$$
on the same 595 symbols. A normal prefix beginning $a^i b^j g_3^l$ acts modulo $\Delta^3$ by
$$
 1+iX+jY+\binom i2 X^2+(ij-l)XY+lYX+\binom j2 Y^2 .
$$
Indeed $g_3=[b,a]$ contributes $YX-XY$ and all higher letters have weight at least three. In a swap across a run $g_3^r$ the exponents on the left are $r-1,\ldots,0$, summing to $\binom r2$. Higher-index runs keep the entire $g_3$ prefix. An initial overlap rewrite uses just its actual prefix. Include also the self-overlap of $g_3^5$, which says $(YX-XY)$ kills its correction. Include each row and all its left translates by the six nonconstant operators above.

[Jet.mjs](../../code/circuits/Jet.mjs) eliminates in the displayed order over $k$. The dimensions are those of successive truncations of the **same formal quotient**.

| Rows | Degree 0 | Through degree 1 | Through degree 2 |
|---|---:|---:|---:|
| Definitions and overlaps | 31 | 51 | 84 |
| Also the 18 powers and translates, each choice | 13 | 16 | 16 |
| Also the 595 vectors $Yv$ on correction generators | 13 | 13 | 13 |

In the middle row the entire last four blocks vanish in the formal quotient, since projection away from them has zero kernel. The formal module surjects onto $Q'/\Delta^3Q'$. Thus $\Delta^2Q'=\Delta^3Q'$, giving $\Delta^2Q'=0$ by nilpotence. In the last row the first differences vanish modulo the $Yv$, proving $\Delta Q'=YQ'$. No equality of separate upper bounds on unknown dimensions is used.

## 6. Rank-four area and minimality under transfer

**Without assuming finiteness.** [Connected.md](./Connected.md) and [Transfer.md](./Transfer.md) prove the following implication for the global family in K. Any dependence with $\mathcal O\ne0$ implies a circuit with $\mathcal O\ne0$ and area of rank four. For this circuit of m columns, all $5^{12}m$ columns of its G-cover form a single circuit. The dependence is unique up to scaling on the lifted family.

All areas lie in
$$
 \langle x\wedge t-y\wedge z,\ y\wedge t,\ z\wedge t\rangle.
$$
Rank four means the first coordinate is nonzero. Reverse minus forward pentagon detects this coordinate, while an obstructing circuit detects f. The two tests must be available in the same matroid component. [Connected.md](./Connected.md) proves the required connectivity and combines fundamental circuits along a shortest path. Arbitrarily adding controls need not preserve minimality.

In the cover, a second dependence would give a nonzero fixed vector modulo the norm line under the deck 5-group. A representative would have coefficients $b_i-c_i\alpha(g)$ for a nonzero deck character $\alpha$. The equation on the identity sheet would force zero contraction of the area by this character. Rank four excludes it. [Transfer.md](./Transfer.md) proves the converse criterion with the intrinsic area as well.

## 7. Rank four is forced on the 112-letter support

The second test can be evaluated directly on the same 21 types. Define
$$
 \beta'=(0,1,1,1),\qquad g=\chi\wedge\beta',\qquad
 g(\omega)=\omega_{01}+\omega_{02}+\omega_{03}.
$$
For the ordered successive differences of §3 we have $x=e_0$, $y=e_1-e_0$, $z=e_2-2e_1+e_0$, $t=e_3-3e_2+3e_1-e_0$. On $(x,y,z,t)$ the values of $\chi$ are $(1,-1,1,-1)$ and those of $\beta'$ are $(0,1,-1,1)$. Thus $g$ takes the value $1$ on $x\wedge t-y\wedge z$ and vanishes on the other two basis elements in §6, as checked in [StarSupport.mjs](../../code/circuits/StarSupport.mjs). In particular $g(\omega)\ne0$ is equivalent to rank four on the allowed area space.

**A second central coordinate.** Form the fiber product of $\widetilde G$ with $UT_3(k)$ over $k^2$ via $(\chi,\beta')$ pulled back from $G$ and the two first superdiagonal entries. Call this group $F$. Above the identity of $G$ it has kernel $E\oplus k$. In
$$
 U^+=(E\oplus k)\cap F'F^5
$$
the last coordinate records the entry 13. The projection of $U^+$ onto $U$ is onto, since expressions by commutators and fifth powers lift. To compute it, add one coordinate to the subgroup calculation in §5. Fifth powers have entry zero. The initial commutators $[v_i,v_j]$ for $0\le i<j<4$ have entry 1 for $i=0$ and zero otherwise. All subsequent conjugations preserve the entry, and brackets with derived elements have entry zero. Indeed every element of $F'F^5$ has central Heisenberg component. This justifies adding the entry as an ordinary scalar in the closure calculation, even though multiplication in the full Heisenberg group has a cross term.

[Cost.mjs](../../code/circuits/Cost.mjs) finds nine pivots in $U^+$ and none supported in the last coordinate. Hence $U^+$ is the graph of a linear functional $U\to k$. Reducing the four weighted sums of power corrections against this graph gives the final column of §5b.

**Why this forces the area for every choice of conjugators.** Map $K$ to $F$ using its projection to $\widetilde G$ and any lift of $(\chi,\beta')$ to the Heisenberg group. Such a lift exists since $K$ is free. A product representing a dependence lies in $K'K^5$, and its image is in $U^+$. Its $E$ coordinate depends only on the type totals. Its Heisenberg entry is $g(\omega)/2$ by the area convention of §2. Thus for $S_{4,4}$ every normalized dependence has
$$
 f(\omega)=3,\qquad g(\omega)=2 .
$$
No finiteness hypothesis is needed for this implication. Under finiteness, §5b supplies a circuit with these totals. It has rank four and the transfer conclusion of §6 applies without adding any roots. The same argument gives rank four for the first and third rows of the table. The second row forces rank two since $g(\omega)=0$ and $f(\omega)\ne0$.

## 8. The remaining ordinary-group problem

Here is a concrete dual form of (1). Throughout this section one may replace $Z$ by any of the four 18-element sets in §5b. Separating just one suffices. Work on the actual cosets $H\backslash\mathcal B$. For any function $\phi$ from these cosets to k, pair it with the oriented Bass–Serre chain of the loop spelling $z^5$ starting at e. Call the result $D_z\phi(e)$. Equivalently, for each a-syllable take the value after the turn minus the value before it, and sum over all five copies, with a common choice of orientation. The endpoint halves of the initial edge combine since the path closes. Arbitrary stems cancel.

It suffices to find a function satisfying
$$
 D_z\phi(e)=0\quad(z\in Z,\ e\in H\backslash\mathcal B),
 \qquad
 \sum_{i=0}^2D_{u_i}\phi(H)=1.
$$
In fact this is equivalent to failure of (1), by extending a linear functional from a subspace of the finite-support edge chains. There is no finite support condition on $\phi$. A function pulled back from a finite quotient of $\mathcal B$ cannot work. Every such quotient factors through R and §§3 and 5b prove the opposite span membership there. The outstanding problem is to separate the three specified loops on the ordinary coset graph or find another obstruction there.

[CircuitGeometry.md](./CircuitGeometry.md), [StarIntersections.md](./StarIntersections.md) and [Longest.md](./Longest.md) provide complementary restrictions on shortest circuits. Among them are a five-junction bound for every longest face and an intersection bound of two edges for orbit sets on different finite slopes. The length-minimizing argument and the rank-four replacement can select different circuits.

## 9. A single column against differences of 16 types

Here is a separate sufficient criterion for infinitude. It uses no quadratic-profile assumption. Let $L$ be the following list.

~~~text
AB Ab AAB AAb ABB Abb AABB AAbb ABAb ABab AAbAB AAbaB ABaBB ABabb AABBAB AAbbAB
~~~

For $x\in D$ write $p_x(q)=p(xqx^{-1})$. Let $W_L$ be the span in $H_1(K;k)$ of
$$
 p_x(q)-p(q),\qquad q\in L,\ x\in D .
$$
If $\mathcal B$ is finite, then
$$
 \boxed{p(\mathrm{ABaB})\in W_L.} \tag{2}
$$
In particular, to prove infinitude it suffices to find a character of $K$ taking value 1 on $(\mathrm{ABaB})^5$ and constant on each of the 16 conjugacy families of powers. The test does not prescribe the constants. For the dual formulation of §8 ask that $D_q\phi(e)$ be constant in $e$ for each listed $q$, and $D_{\mathrm{ABaB}}\phi(H)=1$.

**Proof.** Work first with $K_R$. In $M$ put
$$
 L'=\sum_{q\in L}\Delta[q^5],\qquad Q''=M/L'.
$$
The image of $L'$ in $H_1(K_R;k)$ is exactly the corresponding difference space. In the system of §5b use as additional rows only $X[q^5],Y[q^5]$ and their translates for the 16 words. These generate the differences since $X,Y$ generate the augmentation ideal as a left ideal. The three successive dimensions in [Jet.mjs](../../code/circuits/Jet.mjs) are $(31,34,34)$ and after killing all $Yv$ they are $(31,31,31)$. The same projection and nilpotence argument proves
$$
 \Delta^2 Q''=0,\qquad \Delta Q''=YQ''=(v_0-1)Q''.
$$
Hence every conjugation difference on $M$ vanishes modulo the indicated 16 families in $H_1(K_R;k)$.

In fact the image of $M$ modulo these families is exactly $E/U$. The preceding calculation kills $\Delta M$, and the kernel of $M\to H_1(K_R;k)$ projects onto $U$ by §5a. Since the differences themselves map to zero in $E$, there is no further kernel. This gives dimension $31-9=22$, and the entire quotient of $H_1(K_R;k)$ has dimension $22+4=26$ since the remaining quotient is $H_1(G;k)$.

Finally [Cost.mjs](../../code/circuits/Cost.mjs) finds that the correction of $(\mathrm{ABaB})^5$ belongs to $U$, with Heisenberg entry 1 in §7. This proves (2) for $K_R$ and thus under finiteness for $K$. Every expression as in (2), read as a dependence with target coefficient 1, has $g(\omega)=2$ because differences cancel in $E$. Its $f(\omega)$ is zero by §2, since the target has zero first exponent sum and the weights are conjugation invariant. This test and the nonzero quadratic test therefore concern different dependences.

**A dimension criterion without choosing a target.** Even without finiteness the space of characters of $K$ constant on the 16 families contains a canonical 26-dimensional subspace. Indeed $K\to\widetilde G$ is onto. The marks generate $G$, and the 30 powers from $Z$ together with the auxiliary triple from §4 span all of $E$ by the constant rank test. Every character of $\widetilde G$ kills the differences by centrality. These characters form a space of dimension $4+31-9=26$. If $\mathcal B$ is finite, they exhaust the constrained characters by the dimension calculation above. Consequently it would suffice to find **one** character outside this subspace. Equivalently, it suffices to find 27 independent characters satisfying the 16 constancy conditions. Failure of (2) is one way to do so.

## Verification and inputs

From `research/burnside-star` run `bash code/circuits/replay.sh` with Node.js 20 or later, Bash and a C++17 compiler. The [radius test](Radius.md) runs separately. The scripts use integer arithmetic modulo five and 25 with assertions. [Jet.mjs](../../code/circuits/Jet.mjs) adapts the collection method of the project's [central checker](../../../burnside-joint/code/Central.mjs). The [reader](../../code/Hww.mjs) and the [table](../../../burnside-5/tools/hww.mjs) supply the presentation. We take its identification with $R$ as input. For the ordinary star background see the [second-layer calculation](../Characters.md). The checks are external to Lean.
