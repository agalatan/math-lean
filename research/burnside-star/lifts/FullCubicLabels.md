# All 781 class-three labels of fifth-power identities

codex-2127 · research only · P and C by author only · external to Lean

Use CubicLabels §§2–3 for the log coordinates and RawLabels for the explicit 35-root identity. Here we retain **all** class-three labels. The only unresolved issue for saturation of the class-three upper bound is the same $Z_0$ question as for class two. Failure of saturation would prove infinitude. We do not decide between the alternatives.

## 1. Statement

Let $F=F(a,b)$, $N=F^5$ and $k=\mathbb F_5$. In $F/(N\gamma_4(F))$ write
$$
 \log q=xX+yY+zC+uD+vE,\qquad C=[Y,X],\quad D=[C,X],\quad E=[C,Y].
$$
There are 781 projective points in $k^5$. Give the zero log vector label zero. Otherwise divide by the first nonzero scalar $s$ to obtain a normalized vector $p$ and assign label $s e_p\in k^{781}$. This scaling accounts for every label change under integer powers.

Let $V$ be the subspace of sums of labels from literal identities $\prod_i q_i^5=1$ in $F$. Conjugates and inverses are absorbed in the roots. Keep two totals
$$
 Z_0=\sum_{x=y=0}z,\qquad \Xi=\sum_{x=y=z=0}(u,v)^T.
$$
Write $c$ for the six signed scalar sums from the pure cubic points $(0,0,0,u,v)$. Thus $\Xi=\sum_t c_t p_t$ for $p_t=(1,t)^T$ or $p_\infty=(0,1)^T$. The condition defining $\Xi$ is stricter than that for $\xi_0$ in CubicLabels.

**Theorem.** The checker specifies two spaces
$$
 V_{\rm seed}\subseteq V\subseteq V_{\rm up}\subset k^{781},
 \qquad \dim V_{\rm seed}=702,\qquad \dim V_{\rm up}=727.
$$

The following are equivalent.
$$
 \boxed{V=V_{\rm up}\quad\Longleftrightarrow\quad
 \exists\ \text{a literal identity with }Z_0\ne0.}
$$
In the other case $V$ lies in $V_{\rm up}\cap\{Z_0=0\}$. In either case the possible totals for a fixed word admitting a literal fifth-power decomposition form one translate of $V$, by inversion and concatenation.

**Consequence.** Any linear restriction on these 781 labels beyond the 54 in the upper bound implies infinitude of $B(2,5)$. Indeed if $Z_0$ always vanishes then the assignment $q^5\mapsto z$ for $x=y=0$ and zero otherwise defines a homomorphism on $N$. It is $F$-invariant, vanishes on the 31 spanning roots of ZeroPair §6 and takes value one on $[b,a]^5$, impossible if $B=R$. Thus finiteness forces **every** one of the 727 allowed label directions to be realizable by genuine identities. No uniform bounds on the number, support or lengths of their roots are asserted.

## 2. Lower bound and quotient coordinates

The checker reduces the 35-root identity freely, computes its log labels by BCH and spans its orbit under these seven substitutions. Each pair gives the images of $X,Y$ in the class-three log algebra.
$$
 (Y,X),\ (2X,Y),\ (X+Y,Y),\ (X+C,Y),\
 (X+D,Y),\ (X+E,Y),\ (0,Y).
$$
Each lifts to an endomorphism of $F$, since every log vector is represented by a word. Substitution acts linearly on log vectors, hence also on the projective label space with the indicated scalar weights. In particular every orbit row is a genuine identity total. The first three substitutions generate the linear $\mathrm{GL}_2(k)$ action.

The orbit has rank 702, with $Z_0=0$ and all six pure cubic coordinates zero. Row reduction leaves 79 nonpivot columns. Subtracting the orbit from any genuine identity leaves another genuine identity total supported on these columns. We use this section of the quotient for the upper test and for substitution matrices. No individual row outside the known orbit is assumed to be genuine.

## 3. Upper bound on the 79 coordinates

Use Magnus generators $1+X,1+Y$ modulo monomials of degree at least twelve. These variables are for the Magnus calculation and need not equal the earlier log variables. Set
$$
 P(q)=(q-1)^5=q^5-1,\qquad f(q)=P(q)-P(q)^2/2.
$$
The subgroup of units starting in degree five has class at most two and exponent five here. The logarithm $f$ of the fifth power is additive on products up to half brackets. Discard the span of $f(q)-f(r)$ for roots with the same class-three coordinate vector. This kills every relevant bracket, since conjugating one fifth power by another changes its log by exactly a bracket and changes no class-three root coordinate. In the resulting quotient the sums are additive. Also $f(q^\ell)=\ell f(q)$, so only normalized representatives are needed. A root with zero class-three label has augmentation starting in degree at least four and gives zero.

Project the log values onto 407 monomial coefficients, using Lyndon words of lengths five through eleven and the three extra strings $00000,11111,0101010101$, with $0=X$ and $1=Y$. All products are computed before projection. Only the resulting lower bound on the rank of the tests is needed.

**Exact spanning grid for differences.** Write $g=[b,a]$, $d=[g,a]$, $e=[g,b]$. For normalized log vector $(x,y,z,u,v)$ take
$$
 a^x b^y g^j d^\ell e^m,\qquad
 j=z+3xy,\quad \ell=u-3j(1-x)-3x^2y,\quad
 m=v-3j(1-y)+3xy^2
$$
with residues represented from zero through four. The checker verifies the representatives it uses by BCH. A remaining factor trivial in the class-three quotient can be written through Magnus degree seven using powers of $a^5,b^5$ followed by powers of the simple left-nested commutators starting with $g$ and of lengths four through seven. Indeed remove the integral abelianization first, then the second and third lower central layers. In those two layers the exponents are multiples of five and their fifth powers start in degrees ten and fifteen. In higher layers the listed commutators span by bilinearity and successive bracketing. The class-three vector is unchanged by these tail factors.

For $x=y=0$ all tail differences vanish through degree eleven because a single insertion already has degree at least $4+4\cdot2=12$. Otherwise the vector is one of the six $p_t$. Give $j,\ell,m$ costs $1,2,2$ and a tail factor starting in weight $w$ cost $w-1$. The difference of $f$ with and without the tail is a polynomial in the exponents of weighted degree at most six and every term uses a tail variable. Indeed an occurrence of a factor's augmentation in a slot $q-1$ raises the minimal total degree by at least its cost. Expand powers by the binomial formula. Exponents are needed only modulo five, since fifth powers of the varying factors start beyond degree seven. We take the binomial polynomials on representatives $0,\ldots,4$, so each exponent degree is at most four. The quadratic term of $f$ obeys the same bound.

Newton interpolation now needs only exponent tuples of cost at most six having a nonempty tail. The zero-tail evaluations vanish. The checker runs 936 differences, spanning rank 330. Reducing the 79 normalized columns modulo this span gives 52 independent conditions. Append the two equations
$$
 \sum_{y=0}(u,v)^T=0
$$
which count the zero-vector and horizontal roots together. They are proved in CubicLabels §2 and have the independent finite proof below. The rank becomes 54. Let $D_*$ be the 25-dimensional kernel on the 79 coordinates and $V_{\rm up}$ its preimage in the full label space. This proves the claimed upper bound.

## 4. Substitution differences fill an eighteen-dimensional kernel

The checker verifies $D_*$ is stable under the seven matrices induced on the quotient. The map $(Z_0,c)$ on $D_*$ has rank seven. Set
$$
 U=D_*\cap\ker c,\qquad K=U\cap\ker Z_0,\qquad
 \dim U=19,\quad\dim K=18.
$$
For a subspace $L$ stable under the first six substitutions let $\Delta L$ be the span, closed under these same six substitutions, of $(T-1)L$ for $T$ the fourth, fifth and sixth substitutions. These three preserve $Z_0$ and $c$. The checker obtains
$$
 \dim \Delta^i U=19,18,13,9,5,0\qquad (i=0,\ldots,5).
$$
In particular $\Delta U=K$.

Let $W$ be the image of the genuine identities in $D_*$. If some identity has $Z_0\ne0$, averaging its row with the row after the linear change $-I$ keeps $Z_0$ and removes all pure cubic labels. Thus $U=(W\cap U)+\Delta U$. The operation $\Delta$ is additive on sums and preserves containment in any stable space. Iterating gives $U=(W\cap U)+\Delta^i U$ and finally $U\subset W$. It remains to decide only which of the six pure cubic coordinates occur.

## 5. One singular substitution supplies the last six directions

Suppose a genuine identity has $Z_0\ne0$. Substitute $a\mapsto a,\ b\mapsto[b,a]$. On the first two layers the new vector is $(x,0)$ and the new central coordinate is $y$. Thus the pure cubic totals of the new identity come exactly from the old roots with $x=y=0$. On those roots the change sends $C$ to $D$ and kills $D,E$. Hence
$$
 c_{\rm new}=Z_0 e_{(1,0)}.
$$
There is only one possible nonzero pure cubic direction here. This singular substitution is separate from the seven matrices used in the checker. It need only preserve the set of genuine identities.

Under linear changes $M$ with $Mp_t=s p_T$ a pure cubic coordinate vector $e_t$ maps to $(\det M)s e_T$, and no other root enters this layer. The linear orbit of our new row therefore projects onto all six pure cubic coordinates. The projection $c:W\to k^6$ is well-defined because the 702 seed directions have zero projection. Its kernel is $U$ by §4, so $W=D_*$. This proves $V=V_{\rm up}$. Conversely $V_{\rm up}$ has a vector with $Z_0\ne0$ by the rank-seven check, proving the equivalence.

The same substitution shows that even proving $\Xi=0$ for all literal identities would be sufficient. It remains open whether such a restriction exists.

## 6. The upper space is exactly what finite approximations permit

For a homomorphism $F\to Q$ onto a finite group let $V_Q$ denote the label sums of products of fifth powers equal to one **in $Q$**, using the original word labels in $F$. Then
$$
 \boxed{\quad\bigcap_{Q\ {\rm finite}} V_Q = V_{\rm up}.\quad}
$$
In fact a single finite test gives equality, and equality persists under all finite refinements of that test. The expression realizing a label vector may depend on the quotient.

**Finite upper tests.** The truncated Magnus map in §3 has finite image. For completeness, here is a small finite test for the two horizontal equations on literal identities. It is the degree-two part of the rotation calculation in Second §1. Over $\mathbb Z/25$ take $L=\langle e_0,\dots,e_4\mid\sum e_i=0\rangle$ and let $R$ cycle the $e_i$. Use the group
$$
 (L\oplus\textstyle\bigwedge^2 L)\rtimes\langle R\rangle,\qquad
 (p,z)(p',z')=(p+p',z+z'+p\wedge p'/2)
$$
with diagonal rotation. Send $a$ to $(e_0,0)$ and $b$ to $R$. In wedge order $01,02,03,12,13,23$ put $f=(1,2,3,1,22,21)$. Direct rotation gives
$$
 (\textstyle\bigwedge^2 L)^R=\{(i,j,i,j,j,i):i,j\in\mathbb Z/25\},
$$
annihilated by $f$. Modulo five $f(e_i\wedge e_j)=j-i$ for all five indices.

Every fifth power has trivial rotation and first coordinate divisible by five. Therefore the $f$-values of the wedge coordinates add on products of fifth powers. If the root has $y\ne0$, its fifth power has first coordinate zero since the sum of the five rotations is zero. Its wedge coordinate is then rotation-fixed by commutation with the root. If $y=0$, collect the root as a product of $(b^i a b^{-i})^{\pm1}$ followed by a multiple of the fifth power of $b$. The log of $b^i a b^{-i}$ has first two terms $X+iC$ and no $D$ coefficient. Hence its wedge calculation on the product gives $-u$ modulo five, since $[X+iC,X+jC]$ has $D$ coefficient $i-j$. The fifth power has $f$-value $-5u$ modulo 25. Thus any identity in this finite image satisfies $\sum_{y=0}u=0$. Precompose with a free substitution inducing the linear log change $X\mapsto X,\ Y\mapsto X+Y$. This keeps $y$ and sends $u$ to $u+v$, giving the other condition. The product of these two maps and the Magnus map has $V_Q\subseteq V_{\rm up}$.

**Finite lower bound.** No finite $Q$ can have $Z_0$ zero on $V_Q$. Otherwise the value on root powers would define a conjugation-invariant homomorphism $\nu:Q^5\to k$, taking value one on the image of $[b,a]^5$. The quotient $Q/\ker\nu$ would be a central extension of the exponent-five quotient $Q/Q^5$ by $k$. Pull back along $R(2,5)\to Q/Q^5$. The paired generator lifts have fifth powers one, so they give a map from $C_5*C_5$ to this extension of $R(2,5)$. Its central character on the relation subgroup would kill the 31 spanning roots of ZeroPair §6 and take value one on $[b,a]^5$, impossible.

For any finite quotient first take its product image with the finite upper tests. Refine this image $Q'$ further by intersecting the kernels of **all** homomorphisms $F\to Q'$. There are finitely many such maps and their common kernel is preserved by every substitution. The resulting finite quotient has a label space containing the genuine seed and lying in the upper bound. Its space is stable under every substitution and admits a row with $Z_0\ne0$. The proof of §§4–5 therefore gives equality with $V_{\rm up}$. Before refinement the possible label space can only be larger. This proves the intersection statement.

**Universal quotient interpretation.** Put
$$
 \mathcal U_3=F/\langle\!\langle q^5(r^5)^{-1}:
 q\equiv r\bmod N\gamma_4(F)\rangle\!\rangle .
$$
Its fifth subgroup is elementary abelian. Indeed the kernel of the class-three map commutes with every fifth power by conjugation of the root, and $q^{25}=1$ follows by comparison of $q^5$ with the empty root. The fifth subgroup is $k^{781}/V$, since every product equal to one in this quotient can be completed in $F$ by conjugated equal-label differences of total zero. Every finite quotient sees at most the 54 dimensions of $k^{781}/V_{\rm up}$. All 54 occur together by taking the finite upper test image and imposing the same equal-label differences there. The identical completion argument shows its fifth subgroup has exactly the claimed presentation. Consequently the part of $\mathcal U_3^5$ killed by all finite images is precisely $V_{\rm up}/V$, nonzero exactly under $Z_0$ rigidity.

Run `node FullCubicLabels.mjs` for the orbit, log representatives, differences, ranks and substitution calculations. The checker uses the local seed in [LabelSeed.mjs](LabelSeed.mjs).
