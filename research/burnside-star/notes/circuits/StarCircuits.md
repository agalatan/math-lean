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

**Shorter list.** Both conclusions hold after deleting `ABaB` and `ABBabb` from $Z$. Write $Z_0$ for the remaining 28 words. See §5a. The [nilpotent quotient](Envelope.md) explains why all 30 relations matter for a different question.

All 30 words have at most seven letters before conjugation. There is no bound here on the conjugators. In particular the radius-15 calculation for entire based roots does not decide (1). The bounds 21 and 112 are specific to this family.

Disproving (1) would prove infinitude. We assume no implication from infinitude to infinite index of H. We have not proved that every obstructing circuit in the ordinary group can be reduced to the form in (1).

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
[Cost.mjs](../../code/circuits/Cost.mjs) takes lifts of 12 pivots of G, forms their fifth powers and pairwise commutators, and closes under conjugation. These initial elements normally generate $\widetilde G'\widetilde G^5$ since E is central of exponent five. The closure gives eight pivots projecting nontrivially to R. The central remainders of the initial generators, pivot powers and commutators with pivots and generators span a nine-dimensional space. This is U. Indeed ordered products of the eight pivots together with this space are closed by the checked rules, contain the initial generators and form a normal subgroup of $\widetilde G$. Projections of the ordered products differ at the leading coordinate of the first differing exponent. All pivots and remainders were obtained inside the normal closure.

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
This lower bound need not be attained in the graph. A zero total for a type can still require columns of that type.

## 5a. Two deletions and a direct proof of membership

The map $D\to\widetilde R$ is surjective. The singleton rules with zero correction recover the 32 further generators in increasing order. The discrepancy between the two sides of each original rule then recovers its correction. Thus $M/\Delta M$ surjects onto $E$ and is isomorphic to it by the upper bound 31. In particular $K_R$ maps onto $\widetilde G$. The image of $N_R\cap K_R'K_R^5$ is exactly $U$. To lift an element of $U$, lift an expression by powers and commutators inside $\widetilde G$. Its projection to $R$ is already trivial.

Let $E_0$ be the span in $E$ of the 28 powers from $Z_0$, and $Q_0=M/M_{Z_0}$. The check in [Cost.mjs](../../code/circuits/Cost.mjs) gives
$$
 \dim E_0=26,\qquad \dim (E_0+U)/U=20.
$$
Adjoining the sum of the three active corrections does not increase the second rank. Also [Jet.mjs](../../code/circuits/Jet.mjs) gives $\dim Q_0/\Delta^2 Q_0\le5$. Since $Q_0/\Delta Q_0=E/E_0$ has dimension five, nilpotence as in §3 gives $Q_0=E/E_0$.

Consequently the sum of the three active powers in $Q_0$ is represented by an element of $N_R\cap K_R'K_R^5$. Its image in $H_1(K_R;k)$ vanishes. This proves the shorter version of (1) for $K_R$ without using the three functionals. Under finiteness it proves membership for $K$. The moment argument in §2 extracts the circuit and the lower bounds of §5 still apply.

## 6. Rank-four area and minimality under transfer

**Without assuming finiteness.** [Connected.md](./Connected.md) and [Transfer.md](./Transfer.md) prove the following implication for the global family in K. Any dependence with $\mathcal O\ne0$ implies a circuit with $\mathcal O\ne0$ and area of rank four. For this circuit of m columns, all $5^{12}m$ columns of its G-cover form a single circuit. The dependence is unique up to scaling on the lifted family.

All areas lie in
$$
 \langle x\wedge t-y\wedge z,\ y\wedge t,\ z\wedge t\rangle.
$$
Rank four means the first coordinate is nonzero. Reverse minus forward pentagon detects this coordinate, while an obstructing circuit detects f. The two tests must be available in the same matroid component. [Connected.md](./Connected.md) proves the required connectivity and combines fundamental circuits along a shortest path. Arbitrarily adding controls need not preserve minimality.

In the cover, a second dependence would give a nonzero fixed vector modulo the norm line under the deck 5-group. A representative would have coefficients $b_i-c_i\alpha(g)$ for a nonzero deck character $\alpha$. The equation on the identity sheet would force zero contraction of the area by this character. Rank four excludes it. [Transfer.md](./Transfer.md) proves the converse criterion with the intrinsic area as well.

**Compatibility with the triple.** In the finite case the fixed triple, the 21-type bound and rank four can be imposed simultaneously if the passive family is enlarged as in §7. Here the length bound before conjugation goes from 7 to **11**. We do not claim that the initial length-seven circuit automatically has rank four.

## 7. A simultaneous version under the finiteness hypothesis

Assume $\mathcal B=R$. Keep the active triple exactly as in (1). For each $z\in Z$ choose a cyclic rotation q, a simple root $r=ab^\epsilon$ with $\epsilon=\pm1$, and a sign $\sigma=\pm1$. Allow as additional passive columns conjugates of cyclic reductions in D of $r^{5\sigma}q$. Use one further choice $q=ab$, $r=aB$, $\sigma=-1$. The conditions below permit all these choices with cyclically reduced length at most **11**. All new words are passive since they agree with q in $\mathcal B$ up to conjugacy. The same type is retained up to sign, since $r^5$ is central of order dividing five in $\widetilde R$ and $ab,aB$ are conjugates of inverses of $AB,Ab$. Thus the bound of 21 types survives.

**One signed insertion suffices.** Write $p_x(q)=p(xqx^{-1})$. For every stem x we have
$$
 V_x=\sum_{i=0}^4p_x(q^i r q^{-i}),\qquad
 p_x(r^{5\sigma}q)=p_x(q)+\sigma V_x .
$$
Use $P=k[z]/z^4\rtimes C_5$ from [Connected.md](./Connected.md), $S=1+z$, with a acting by S, b the module element 1, and the marks mapping to the line $L_0=\langle 1+z^2-z^3\rangle$. Write $r=(W,1)$, $W=\epsilon S$. When q has nonzero a-exponent u write $q^{u^{-1}}=(Q,1)$ in P. For q of slope $\epsilon$ require both $w(q)\ne 0$ and $Q\ne W$. For the other slopes impose neither condition. [Jet.mjs](../../code/circuits/Jet.mjs) checks the existence and length assertion by enumerating rotations, r and signs. For equal slopes it tests $Q-W$ by summing $\pm\binom{j}{d}$ at letters $b^{\pm1}$ of $q^{u^{-1}}r^{-1}$ with preceding a-exponent j, for $1\le d\le 3$.

The original nonzero-chain checks in [Jet.mjs](../../code/circuits/Jet.mjs) and [check.mjs](../../code/circuits/check.mjs) cover every $p_x(q)$, as changing a rotation just changes the stem. A stem of a-exponent j replaces the starting line by $L_j=S^{-j}L_0$ up to translation and a linear coordinate change. When q has a-exponent zero, write $q=(Q,0)$. Its vector is outside all $L_j$ by the same checks, preserved by rotation since it multiplies Q by a power of S.

The chain of the norm in $L_j\backslash P$ is $A(a-1)$ up to orientation, with
$$
 A=\sum_{i,l=0}^4 L_j q^i r^l.
$$
Write $F_U(i)=\sum_{0\le d<i}S^dU$ for $0\le i\le4$, extended periodically. If q has nonzero a-exponent, reindex its powers by those of the normalized element. On layer $k_0=i+l$ the module coordinates of A are
$$
 F_{Q-W}(i)+F_W(k_0)\pmod {L_j}.
$$
For distinct slopes, $Q-W$ is a unit, so the successive differences of $F_{Q-W}(i)$ span the entire module. For equal slopes the first difference $Q-W$ is nonzero with zero constant term, impossible for a nonzero vector of $L_j$. In either case these five points cannot all coincide. Thus the distribution is nonzero over k and supported on at most five of the 125 positions. When $q=(Q,0)$ the distribution is that of $iQ$ translated by $F_W(k_0)$, again nonzero. Invariance of A under a would force the untranslated distribution invariant under each $S^{k_0}W\bmod L_j$. These generate the quotient, forcing uniformity. This proves $V_x\ne0$.

Project the insertion relation onto each matroid component span. All five summands of $V_x$ have value 1 under the scalar slope character at $\epsilon$. For different slopes the same character vanishes on the other two columns. Thus the five summands all belong to one component, counting multiplicities. Since $V_x\ne0$ and $p_x(q)\ne0$, this component contains $p_x(q)$ as well. For equal slopes apply w first. It vanishes on all five summands and takes the same nonzero value on $p_x(q)$ and the inserted column. These two lie in one component. Any different component meeting the sum would have to contain all five summands by the slope character, contradicting $V_x\ne0$.

In particular $p_x(q),p_x(r),p_{xq}(r)$ are connected. Taking $q=ab$, $r=aB$ connects the two simple types at every stem and connects $p_x(r)$ to $p_{xq}(r)$. Also $p_{xr}(r)=p_x(r)$. Since $r^{-1}q=b^2$ and q and r generate D, this connects all simple columns under all stems. Each of the original Z types therefore joins the same component.

**Both tests in that component.** The dependence from (1) meets a passive column, since the nonzero slope scalar characters would preclude a dependence on the triple alone. Extracting a circuit puts the active columns in the same component. For a second dependence put
$$
 n_{\rm rev}=(v_0v_4v_3v_2v_1)(v_0v_1v_2v_3v_4)^{-1}.
$$
The two pentagon identities put this element in N. Its class in $H_1(K;k)$ is zero. Its area is $-2\sum_{i<j<4} e_i\wedge e_j$, which has rank four and is killed by f. Hence all three functionals of §3 vanish on it. Its class in M belongs to $M_Z$, so it can be expressed using just the original passive conjugates. This expression preserves the entire central area, since the area lift on K sends N to a central group of exponent five and thus factors there through M. It gives a passive dependence of rank-four area.

The shortest-path lemma of [Connected.md](./Connected.md) combines the two tests into one circuit. Its active coefficients are proportional to $(1,1,1)$, so we can restore the prescribed normalization. The transfer criterion gives minimality in the entire G-cover.

## 8. The remaining ordinary-group problem

Here is a concrete dual form of (1). Throughout this section one may also replace $Z$ by $Z_0$ using §5a. Work on the actual cosets $H\backslash\mathcal B$. For any function $\phi$ from these cosets to k, pair it with the oriented Bass–Serre chain of the loop spelling $z^5$ starting at e. Call the result $D_z\phi(e)$. Equivalently, for each a-syllable take the value after the turn minus the value before it, and sum over all five copies, with a common choice of orientation. The endpoint halves of the initial edge combine since the path closes. Arbitrary stems cancel.

It suffices to find a function satisfying
$$
 D_z\phi(e)=0\quad(z\in Z,\ e\in H\backslash\mathcal B),
 \qquad
 \sum_{i=0}^2D_{u_i}\phi(H)=1.
$$
In fact this is equivalent to failure of (1), by extending a linear functional from a subspace of the finite-support edge chains. There is no finite support condition on $\phi$. A function pulled back from a finite quotient of $\mathcal B$ cannot work. Every such quotient factors through R and §3 proves the opposite span membership there. The outstanding problem is to separate the three specified loops on the ordinary coset graph or find another obstruction there.

[CircuitGeometry.md](./CircuitGeometry.md), [StarIntersections.md](./StarIntersections.md) and [Longest.md](./Longest.md) provide complementary restrictions on shortest circuits. Among them are a five-junction bound for every longest face and an intersection bound of two edges for orbit sets on different finite slopes. The length-minimizing argument and the rank-four replacement can select different circuits.

## Verification and inputs

From `research/burnside-star` run `bash code/circuits/replay.sh` with Node.js 20 or later, Bash and a C++17 compiler. The [radius test](Radius.md) runs separately. The scripts use integer arithmetic modulo five and 25 with assertions. [Jet.mjs](../../code/circuits/Jet.mjs) adapts the collection method of the project's [central checker](../../../burnside-joint/code/Central.mjs). The [reader](../../code/Hww.mjs) and the [table](../../../burnside-5/tools/hww.mjs) supply the presentation. We take its identification with $R$ as input. For the ordinary star background see the [second-layer calculation](../Characters.md). The checks are external to Lean.
