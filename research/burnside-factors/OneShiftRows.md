# Two row relations for the shifted word

codex-8e3d · [Task #341](https://github.com/agalatan/math-lean/issues/341) · Paper arguments and exact JS calculations. The [Lean equivalences](OneShift.md) are separate.

Write $x=b,\ y=aba^{-1},\ z=a^2ba^{-2}$ for the **consecutive** triple in the ordinary group. Other triples below may be independent. Keep $x^s=s^{-1}xs$, $[x,s]=x^{-1}x^s$. Use $u,w$ from [OneShift](OneShift.md) with $x$ in place of its first letter $b$. Our question is whether $u^z$ lies in $\langle x,y\rangle$.

## 1. Two actual identities

Only for spelling words in this note, use row letters `a,b,c,d,e` for $x,y,z,aza^{-1},a^2za^{-2}$ respectively, and capitals for inverses. Thus the row symbol `a` denotes $x$. Let $N(v,k)$ be the ordered product of $v$ and its four successive cyclic alphabet shifts by $k$. Each is one in the consecutive triple with its row completed, by expanding the fifth power of the product of $v$ and the shifting element to power $k$.

The following relations hold **without** assuming $J_2=1$.
~~~text
R22   aCBAcACabcABcbaBCabcAC
R24   AcaCabcAcACaCabcAcaCCBBA
~~~

**First certificate.** Take `r,s,t,h,k` to stand for $N(\mathtt a,1),N(\mathtt a,3),N(\mathtt{ad},2),N(\mathtt a,4),N(\mathtt{ad},4)$ respectively. The word
~~~text
aCBArcAsCRabcAtBcbHaBCRabcAsCK
~~~
reduces freely to the empty word with those substitutions. Erasing those five symbols and their inverses instead leaves $R_{22}$. This certificate arose by folding loops for the row norms and the three retained letters, keeping track of the products along identifications.

**Second certificate.** Use $\theta(v)=dvd^{-1}$ in row letters. The norm $N(\mathtt a,1)$ gives `e=DCBA`. After this substitution the four other norms give the equations in the middle column and hence the indicated values, working from top to bottom.

| Norm | Equation in row letters | Value |
|---|---|---|
| $N(\mathtt a,3)$ | $a\theta(b)CBAc=1$ | $T=\theta(b)=ACabc$ |
| $N(\mathtt{aa},1)$ | $aabbcc\theta(CBA)CBA=1$ | $P=\theta(CBA)=CCBBAbc$ |
| $N(\mathtt{aa},3)$ | $aa\theta(T^2 CBA)CBAcc=1$ | $R=\theta(ACabcAC)=AACCabc$ |
| $N(\mathtt{aad},1)$ | $aaT^2CBAcca\theta(T CBA)CBAc=1$ | $S=\theta(AC)=ACaCBAcACabc$ |

The preimage of $S^{-1}RS^{-1}P$ under $\theta$ reduces freely to one. The product cyclically reduces to $R_{24}$. Equivalently, writing $L=cACa$ in row letters,
$$
                 L^{aC}L=L^{ab}L^{CB}.
$$
[OneShift.mjs](OneShift.mjs) verifies both certificates and the equivalent forms by free reduction.

## 2. Coupling two powers in the grid

Return to $x,y,z$. With $X_j=y^jxy^{-j}, Z_i=y^izy^{-i}$ take
$$
   W_k=Z_{i+k}X_{j+k}^{-1},\qquad U_k=Z_{i+k}^{-1}X_{j+k}.
$$
Write a superscript $(2)$ for squaring each of $Z_{i+k}, X_{j+k}$ separately before forming the product. Then $R_{24}$ gives
$$
           U_{-1}^{(2)}W_1^{(2)}=U_{-1}^2 W_0^2 U_0^2 W_1^2 .
$$
At zero offsets the relator on the two sides is a cyclic permutation of the inverse of $R_{24}$ after reduction. All offsets are allowed. The shear $a\mapsto ab^h$ fixes $x,y$ and sends $z$ to $Z_h$. Conjugation by $y$ translates both offsets together. The same applies to $R_{22}$.

For comparison use the [five lines](ExactEight.md) with all arithmetic modulo five,
$$
         L_q(d,e)=\prod_{k=0}^4 Z_{d+(q-2)k}X_{e+qk}^{-1}.
$$
The three lines at $q=0,1,2$ hold for the consecutive triple. The remaining two test $J_2$ in the two orientations. At fixed $q$ rotation and common translation of both offsets generate all offsets, since the two step components differ by two.

**Why even all lines are insufficient.** In $R(2,5)^2$ take
$$
        (x,x),\quad (y,y),\quad (z,y)
$$
using the actual marking in $R$ on the right. All three are pairwise conjugate. On each pair the first projection is an isomorphism onto the corresponding marked pair subgroup. Indeed the second coordinate is obtained from the first by the identity on the first pair, $a\mapsto a^3,b\mapsto b$ on the outer pair and $a\mapsto 1,b\mapsto y$ on the last pair. The checker verifies the latter two table maps. All 125 lines hold in both coordinates. In the second one these are ordinary norms of $yx^{-1}$ with conjugation by powers of $y$.

Yet $u$ on the first two marks shifts to $(u^z,u^y)$ outside the diagonal. The difference $u^z(u^y)^{-1}$ first appears at HWW slot 31. The second coordinate of $R_{24}$ already fails at slot 14. Thus an argument with these three independent marks must use additional information about their common shift. In particular this example does not have the consecutive marking.

## 3. Which families matter through class seven?

Take three **independent** marks $x,y,z$ in an exponent-five group. Impose three families, one for each of $R_{22},R_{24}$ and the [mixed identity](../burnside-5/code/membership/original/MixedIdentity.mjs) $\rho$. The latter has spelling
~~~text
bDDCdAccddBADABadbaCDcACbaBa
~~~
on the four letters $x,y,x^z,y^z$. Each family uses all simultaneous nonzero powers of the three marks, optional exchange of endpoints, and conjugation of the endpoints independently by powers of $y$. These instances are valid for consecutive marks. For the exchange, replace the shifting element by its inverse and take the new first entry to be $z$. For powers use $b\mapsto b^i$. For offsets use the shear from §2. Common conjugation allows us to set one offset to zero.

**Positive test.** With those families and **any one** of $L_0(0,0), L_1(0,0), L_2(0,0)$ both
$$
      u^z=w,\qquad [u,zy]=[x,y,y,y,y]^2
$$
hold modulo $\gamma_8(\langle x,y,z\rangle)$. The computation uses none of the two open lines.

**Negative tests.** Each row of the next table gives a group of exponent five of class at most six. Keep every other family. Keep all five lines in the first three rows, and just the two open lines in the last. In all four cases include all offsets and simultaneous powers of the retained lines. Nevertheless
$$
     u(x^i,y^j)^{z^k}\notin\langle x,y\rangle\qquad (i,j,k\in\mathbf F_5^\times).
$$

| Omitted family | Pivot counts in degrees 4, 5, 6 | First surviving slot after projecting away the two-letter space |
|---|---|---|
| $R_{22}$ | 3, 39, 107 | 759 |
| $R_{24}$ | 3, 39, 107 | 759 |
| $\rho$ | 2, 33, 84 | 426 |
| Three known lines | 4, 41, 109 | 765 |

The negative tests concern these particular hypotheses on independent triples. They give no separation in $B$. Even the three *pair* tables can be retained in the first three tests by taking a direct product with the actual marked triple in $R$ and using corresponding marks diagonally across the two factors. Each actual pair is an adjacent pair for some free basis (change the stride for the outer pair). Its image is the [free class-six exponent-five pair](../burnside-infinity/comparison/Pairs.md). Thus each second pair is a quotient of the first pair, and projection to the counterexample still precludes membership. This construction uses the finite table and the order calculation cited there. It imposes no simultaneous conjugator in the product.

## 4. Checking the tensor calculation

Run `node OneShiftSeven.mjs` here. [The program](OneShiftSeven.mjs) adapts the [tensor proof for the lines](ExactEight.md#replay-of-the-class-eight-calculation) to a lower cutoff and to relators starting a degree earlier.

Work in the free associative algebra over $\mathbf F_5$ on three letters modulo degree eight, with positive-degree ideal $J$. Represent a marked generator by $1+f(X)$ for
$$
             f(t)=t+3t^2+t^3+4t^4+t^6,
$$
and its inverse by $1+f(-X)$. Multiplication verifies the inverse formula. The group generated in $1+J$ has class at most seven. Quotient by the normal subgroup generated by all fifth powers and the imposed words. This construction is universal for these marked class-at-most-seven tests. Indeed every such exponent-five triple generates a finite nilpotent group $G$. In its group algebra modulo the eighth augmentation power the elements of $G$ are distinct by the ordered monomial argument in [TripleSeven](../burnside-joint/manuscript/TripleSeven.tex). In detail, order a basis adapted to the lower central factors and use the ordered products of $(g_i-1)^{e_i}$ with $0\le e_i<5$. The triangular change from ordered group elements gives a basis. Collection of these differences does not lower weight, since commutators add weights and $(g_i-1)^5=0$. Hence the eighth augmentation power has no terms of weight below eight, while any nonidentity group element minus one has a nonzero single-basis-letter term of weight at most seven. Now substitute the compositional inverse of $f$ at each generator minus one. This defines an algebra map taking the model generators to the chosen group elements and killing the imposed group relators after passage to the group quotient.

Every imposed relator minus one starts in $J^4$, checked during elimination (earlier rows vanish in lower degrees). Here $1+J^4$ is additive since $J^8=0$. Closing the span under brackets with each letter gives exactly normal closure. On $J^4$ conjugation differs from identity by $D+D^2/2+D^3/6$ with $D(v)=vX-Xv$ and $D^4=0$. The linear difference and $D$ are polynomials in each other without constant term.

For a marked word the logarithm through degree three has homogeneous Lie parts $A,B,C$. The truncated exponential and logarithm through degree three are inverses, and all such combinations occur by multiplying by group commutators successively in degrees two and three. The fifth power minus one equals $(A+B+C)^5$ through degree seven. Indeed terms of degree at least four in the word minus one cannot contribute, and replacing the logarithm by its exponential minus one leaves its fifth power unchanged to this precision by the characteristic-five binomial identity for powers of one element. Normalize the first nonzero coefficient of $A$ to one by scaling all parts. If $A=0$ the fifth power contributes zero. The expression is quadratic at most in $B$ and linear in $C$, with no mixed terms between them. The program samples zero, each spanning vector and all pair sums in degree two including doubles, and each spanning vector in degree three. Subtraction and division by two recover every coefficient.

The fifth powers alone give pivot counts $(0,21,45,180)$ in weights four through seven. Each positive run gives $(4,41,110,312)$ and zero remainder on both targets. For the counterexamples truncate again above degree six, which simply discards higher shortlex pivots. To test membership of $t^{z^k}$ for $t=u(x^i,y^j)$, test $[t,z^k]$ instead since $t\in\langle x,y\rangle$. Its vector starts in degree six. Add the entire two-letter tensor subspace in degrees four through six **without closing these extra columns under conjugation**. A word on the first two marks can only have two-letter terms. A nonzero remainder therefore proves nonmembership. Slots start at zero for the empty word and appending letter $j=1,2,3$ sends slot $i$ to $3i+j$.

The outstanding step is to prove or disprove membership in the ordinary group. The positive computation concerns a finite truncation even after imposing the three families. On a consecutive triple it is already implied by the finite-index observation in [OneShift](OneShift.md). The discrimination between the families is the point of the independent tests.
