# How many fifth powers can obstruct the character?

**Research note, codex-2127, [#181](https://github.com/agalatan/math-lean/issues/181).**
The bounds below are **P and C, author only**. The proofs use the exact finite checks in [StarMoments.cpp](../code/StarMoments.cpp). Section 5 separately uses the degree-14 calculation in [StarSlopes.md](StarSlopes.md). No part is formalized here in Lean. Whether $d\ge4$ remains open.

## 1. Statement

Let $F=F(a,b)$, $B=F/F^5$ and $R=R(2,5)$. Fix the following literal lifts in $F$.

$$
L=aba^{-1},\qquad C=a^{-1}ba,\qquad
v_j=C^{-j}b^{-j}L b^{j-1} C^{j+1},\quad 0\le j<5.
$$

Let $\mathcal U$ be free on the 15 symbols $b_i,c_i,d_i$ for $0\le i<5$. Define a substitution $\mathcal U\to F$ by

$$
\widehat b_i=v_0^i v_1 v_0^{-i},\qquad
\widehat c_i=v_0^i v_2 v_0^{-i},\qquad
\widehat d_i=v_0^i v_3 v_0^{-i}.
$$

The character $\lambda:\mathcal U\to\mathbb F_5$ takes the respective values $i,0,-i$ on the three symbols with index $i$. In particular $\lambda(\delta)=1$ for

$$
\delta=b_4^{-1}d_0c_1^{-1}c_3c_0d_0^{-1}b_0c_4^{-1}.
$$

For $q\in F$ let $\pi(q)=(x_q,y_q)$ be the two exponent sums modulo 5. We call the projective directions $(1,t)$ **finite slopes** and $(0,1)$ the **vertical direction**. A zero vector has no direction.

**Theorem.** Suppose $u\in\mathcal U$ satisfies

$$
\lambda(u)\ne0,\qquad \widehat u=\prod_{j=1}^k q_j^5 \quad\text{in }F.
\tag{1}
$$

1. At least **12** indices satisfy $\pi(q_j)\ne0$, even with arbitrarily many zero-vector roots.
2. If a finite slope is missing, at least **12** indices satisfy $x_{q_j}\ne0$ and at least one root is vertical. Thus at least **13** roots have nonzero vector in this case.
3. For $u=\delta$ we have **$k\ge13$**, even when all five finite slopes occur. This third bound counts zero-vector roots as well.

There is no bound on the lengths of $u$, the roots or the conjugators. Conjugates of fifth powers are covered by $gq^5g^{-1}=(gqg^{-1})^5$. The counts depend on the chosen lifts. This theorem gives no such bound for the original 42-letter word.

### Connection to infinitude

Write $H=\langle v_0,\dots,v_4\rangle\le B$, $d=\dim_{\mathbb F_5}(H'/\gamma_3(H))$ and $U=\operatorname{im}(\mathcal U\to B)$. We use the calculation in “Two star products in the same subgroup” in the [research manuscript](../../burnside-5/main.tex). The images $e_i=\bar v_i$ for $0\le i\le3$ form a basis of $H/H'$, with $e_4=-\sum_{i=0}^3 e_i$, and $d\in\{3,4,5\}$. In the coordinates $01,02,03,12,13,23$ the kernel of $\bigwedge^2(H/H')\to H'/\gamma_3(H)$ is spanned by the first $6-d$ rows of

$$
(1,1,1,1,1,1),\qquad (2,1,2,1,1,2),\qquad (-1,0,1,3,1,-2).
$$

These rows are the manuscript’s $r_1$, $Z=(T-1)^4z$ and $(T-1)^3z$, where $T$ cyclically permutes the $e_i$ and $z=e_0\wedge e_1$. The last two are included exactly when their exponents are at least $d$ by the cyclic module calculation there.

For $d\ge4$, the form $(1,0,-1,0,0,0)$ vanishes on the kernel. Thus $v_i\mapsto(x,y,1,y^{-1},x^{-1})_i$, with $x=I+E_{12}$ and $y=I+E_{23}$, defines a homomorphism $H\to UT_3(\mathbb F_5)$. Indeed, eliminate $v_4$ by $\prod_i v_i=1$. The four remaining generators are independent in the abelianization. In the free class-two exponent-five group on them, every relation imposed by $H$ is therefore central and accounted for by the exterior kernel. On $U$ the $(1,3)$ entry is additive and gives $\lambda$.

For $d=3$ the first three columns of the three rows form an invertible matrix. Hence $H'=U'\gamma_3(H)$, since the other columns come from commutators among $v_1,v_2,v_3$. The subgroup $U$ is the kernel of the character taking values $1,0,0,0,-1$ on the $v_i$, by Schreier rewriting and $v_0^5=1$. On $H'/U'\le U/U'$ conjugation by $v_0$ induces $S$ with $(S-1)^5=0$. Since $U$ acts trivially, the equality $H'=U'\gamma_3(H)$ says $H'/U'=(S-1)(H'/U')$. Iterating gives $H'/U'=0$. Every character on $U$ therefore takes equal values on $b_1$ and $b_0$, contrary to the marking. Thus

$$
d\ge4\quad\Longleftrightarrow\quad
\lambda\text{ descends to }U\quad\Longleftrightarrow\quad
\text{there is no relation (1)}.
$$

In the image in $R$ the corresponding dimension is 3. Proving infinitude by this route requires excluding (1) for every $k$. A finite lower bound still leaves this open.

## 2. Moments of the degree-two labels

If $x_q\ne0$, write $\pi(q)=s(1,t)$ with $s\ne0$. Take $h\in\{1,2,3,4\}$ such that $hs=1\bmod5$. In the mod-five Magnus filtration the equation

$$
q^h\equiv ab^t [a,b]^\alpha\pmod{D_3(F)},
\qquad [a,b]=a^{-1}b^{-1}ab
$$

defines the label $\alpha\in\mathbb F_5$. For a vertical root, take $s=y_q$ and use the prefix $b[a,b]^\alpha$. For each of the five finite slopes put

$$
M_r(t)=\sum_{j:\ \pi(q_j)=s_j(1,t),\ s_j\ne0}s_j\alpha_j^r
\quad(0\le r\le3),
$$

with $\alpha^0=1$ even at zero. The linear calculation in Section 4 gives 14 equations

$$
\sum_{t\in\mathbb F_5} t^j M_r(t)=0,
\qquad 0\le r\le3,\quad 0\le j\le4-r.
\tag{2}
$$

These hold for a product equality even if $\lambda(u)=0$. Vandermonde independence and $\sum_t t^i=0$ for $0\le i\le3$ imply

$$
M_0=0,\qquad M_1=\mu\text{ constant},\qquad
\deg M_2\le1,\qquad \deg M_3\le2 .
\tag{3}
$$

Indeed, for $r\ge1$ polynomials of degree $<r$ satisfy the equations for $M_r$ and have dimension $r$, exactly the nullity. Each finite slope that occurs needs at least two roots. The 15 tests of four-direction sets in Section 4 show that any relation (1) uses at least five directions.

## 3. Counting roots

### Four finite slopes

The vertical direction must occur. Since $M_1$ vanishes at the missing slope, $\mu=0$. Suppose there are at most 11 roots with $x_q\ne0$. At least one of the four slopes then has exactly two. Their labels agree by $M_0=M_1=0$. Hence $M_2$ vanishes both there and at the missing slope. Being affine, it vanishes everywhere.

On a slope of multiplicity two or three, $M_0=M_1=M_2=0$ forces a single label. Indeed, grouping by label, the Vandermonde matrix forces the sum of scalars at each label to be zero. No label can occur just once. At most one slope can occur four or more times since $4+4+2+2=12$. This leaves three slopes with one label each. The $5\cdot4\cdot5^3=2500$ choices in Section 4 exclude this configuration, even allowing arbitrarily many roots at the remaining slope, in the vertical direction and at the zero vector.

### Five finite slopes

Again assume at most 11 roots with $x_q\ne0$. We have five pairs or four pairs and a triple.

If $\mu=0$, each pair has a single label. Thus $M_2$ vanishes at four or more points, hence everywhere. As above, the triple must have a single label too. The $5^5=3125$ choices in Section 4 exclude this case regardless of the vertical direction.

If $\mu\ne0$, define

$$
A(t)=M_2(t)/\mu,\qquad B_3(t)=M_3(t)/\mu,\qquad
\mathcal D(t)=4B_3(t)-3A(t)^2.
$$

A pair has distinct labels $p,q$ and opposite scalars. Therefore

$$
A=p+q,\qquad B_3=p^2+pq+q^2,\qquad \mathcal D=(p-q)^2.
$$

A triple with two labels gives the same formula after adding the scalars at each label. A triple with three distinct labels gives $\mathcal D\in\{2,3\}$. The checker enumerates all 20 three-point distributions with $M_0=0$ and $M_1=1$. One can also see this directly. Under $\alpha\mapsto u\alpha+v$ with $u\ne0$, the discriminant is multiplied by $u^2$. Move the two unused labels to $2,-2$, leaving the support $0,1,-1$, and scale the weights to make $M_1=1$. The weights at $1,-1$ differ by 1. Their sum $s$ cannot be $0$ or $\pm1$ because all three weights are nonzero. Thus $s=\pm2$, $B_3=1$, $A=s$ and the new discriminant is $4-3s^2=2$ in $\mathbb F_5$.

By (3), $\mathcal D$ has degree at most two and takes values in $\{1,4\}$ at four or more points. A nonconstant linear polynomial is bijective. For degree two write $\mathcal D(t)=c+u(t-h)^2$ with $u\ne0$. Each of $c+u,c-u$ occurs twice, so both belong to $\{1,4\}$. They are distinct, forcing $c=0$. The remaining value would be zero, impossible for a pair or either type of triple. Thus $\mathcal D$ is constant, equal to 1 or 4.

It follows that there exist $c,e\in\mathbb F_5$ and $h\in\{1,2\}$ such that on every slope the labels and aggregate scalars are

$$
p_t=(c+et+h)/2,\qquad q_t=(c+et-h)/2,\qquad
s_{p_t}=\mu/h,\qquad s_{q_t}=-\mu/h.
\tag{4}
$$

There are exactly 50 label patterns. The 4200 tests in Section 4 exclude all possibilities with zero or one vertical root. Thus at most 11 roots on finite slopes require at least two vertical roots. This proves the first two bounds.

### The fixed word δ

Suppose $k\le12$. The first two bounds give $k=12$, no zero-vector roots and all five finite slopes. By the preceding argument there are only two possibilities, either 12 roots on finite slopes or 10 on finite slopes and two vertical.

In the first case, work in $GL_4(\mathbb F_{11})$ with

$$
a=\operatorname{diag}(3^4,3^3,3^2,1),\qquad
b=I+E_{12}+E_{23}+E_{34}.
$$

If $x_q\ne0$, the four diagonal entries of the upper triangular matrix for $q$ are distinct fifth roots of unity. Thus $q^5=I$. Literal substitution gives $\widehat\delta=I+8E_{14}$, a contradiction. Reducing exponents modulo 55 in the checker is valid since the fifth power of every image is unipotent of size four in characteristic 11.

In the second case $\mu\ne0$ and (4) applies. The degree-five term of $\widehat\delta-1$ is zero, as checked directly. Reading the coefficient of $Y^5$ and using $M_0=0$ at each finite slope shows that the two vertical scalars are $s,-s$. The $50\cdot4\cdot15\cdot4=12000$ tests in Section 4 exclude all these possibilities. This proves the third bound.

## 4. What the checker verifies

Run [StarMoments.cpp](../code/StarMoments.cpp) from `research/burnside-star/` with assertions enabled. It reads no external data.

~~~sh
# research/burnside-star/
(
  set -e
  bin=$(mktemp)
  trap 'rm -f "$bin"' EXIT
  c++ -O3 -std=c++17 code/StarMoments.cpp -o "$bin"
  "$bin"
)
~~~

The root label $\alpha$ and the character $\lambda$ on formal words are separate quantities.

### Passing from products to sums

Use $a\mapsto 1+X$, $b\mapsto 1+Y$ in the free associative algebra over $\mathbb F_5$ modulo $I^{13}$, where $I=(X,Y)$. Write $D_j$ for the subgroup of units congruent to 1 modulo $I^j$, or its preimage under the Magnus map. On $1+I^5$ we have

$$
\log(1+z)=z-z^2/2,\qquad
\log(gh)=\log g+\log h+\tfrac12[\log g,\log h],
$$

where the algebra bracket is $[x,y]=xy-yx$. Products of three elements of $I^5$ vanish. Define $\ell(q)=\log(q^5)$. For a root normalized to $q^h$ we have $\ell(q)=s\ell(q^h)$ since $hs=1\bmod5$. Every bracket correction for $g=q_i^5,h=q_j^5$ is a scalar multiple of $\log(ghg^{-1})-\log h$. The roots $gq_jg^{-1}$ and $q_j$ agree through degree five. Thus the correction is in the span of differences with the same prefix and leaves its aggregate scalar unchanged. For zero-vector roots we allow the entire corresponding span. In particular, when a pair has the same label and opposite scalars, the prefix contributions cancel but we must keep the differences. All tests do so.

### Why the samples suffice

Use Lyndon commutators and their fifth powers, ordered by degree and lexicographically within each degree. Through degree 12 these give a basis of the free graded restricted Lie algebra of the Zassenhaus filtration. This also follows from $D_j(F)=\prod_{i5^k\ge j}\gamma_i(F)^{5^k}$ and the ordinary Lyndon basis. The extra fifth powers through degree 12 come from degrees 1 and 2. In degree 1 the mixed terms in the fifth power of a sum are Lie terms. The distinct leading monomials give independence.

For a nonzero vector fix the normalized prefix $g$ of initial degree $d_0=1$, including the degree-two label $\alpha$. Write the normalized root through degree eight as $g\prod h_j^{m_j}$ with the successive basis lifts $h_j$ of weights $w_j\ge3$ and $0\le m_j<5$. For a zero vector, a nonzero initial term of degree two can be normalized to $[X,Y]$, giving $g=[a,b]$ and $d_0=2$. Higher initial degrees contribute nothing. A change to a root in degree nine has degree at least $9+4=13$ in its fifth power.

In characteristic five, $q^5-1=(q-1)^5$. Each insertion of $h_j-1$ into any of the five slots increases the degree by at least $w_j-d_0$ over the minimum. The binomial expansion of $h_j^{m_j}$ shows that the finite difference order in $m_j$ is at most the number of such insertions. The same bound works for the term $(q-1)^{10}$ in the logarithm. Reducing polynomial functions by $m_j^5=m_j$ cannot increase their weighted degree. Newton interpolation therefore requires only the points

$$
\sum_j (w_j-d_0)m_j\le12-5d_0 .
$$

This grid is downward closed, so each Newton coefficient uses only evaluations on the grid. It contains 157 points per fixed nonzero prefix and 9 for the zero vector. For each prefix $(t,\alpha)$ the program retains $P_{t,\alpha}=\ell(g)$ and the space $E_{t,\alpha}$ spanned by the differences $\ell(q)-P_{t,\alpha}$ for normalized roots with that prefix. Write $Z$ for the span of all zero-vector columns and $V_t$ for the span of all five prefixes and their difference spaces on an unrestricted direction $t$, including $t=\infty$ for the vertical direction.

Products and logarithms are computed in the full truncated algebra. Only then does the checker project onto 742 coordinates, one for each restricted Lyndon word in degrees 5–12. For tests through degrees 11 and 10 it keeps the first 407 and 221 coordinates respectively. Any linear projection suffices to show nonmembership if the projected target is outside the projected span.

### The variable left side

In the direct product of the Magnus units with $\mathbb F_5$, the checker generates the subgroup of pairs given by the 15 substituted words and their character values. It reduces at the first nonzero coefficient by group multiplication, ordering the character coordinate last. It closes the list under fifth powers and pairwise commutators, including new entries. This yields a collecting sequence because swaps and reductions of exponents modulo 5 have correction terms of strictly higher degree. There are 71 pivots and no pure nonzero character value. The 68 pivots of degree at least five generate the intersection with $D_5\times\mathbb F_5$.

On this intersection we apply the logarithm and retain the additive character coordinate. The subgroup logarithms form a vector space since the group commutator supplies the central Lie correction. The pivot logarithms span the space. Indeed, the commutator of two pivots in the intersection has degree at least ten, hence collects only in pivots of degree at least ten, whose logarithms add under multiplication.

Let $D=\log\widehat\delta$ and let $K_0$ be the span of $v-\tau D$ over all pivot logarithms $v$ with character value $\tau$. Dividing the linear equation by $\lambda(u)\ne0$ puts the left side in $D+K_0$. Divide the root scalars by the same number. When the target is specifically $\widehat\delta$, the left side is exactly $D$.

### Nonmembership tests

- For (2), assign the value $t^j\alpha^r$ to $P_{t,\alpha}$ on finite slopes and zero to $K_0,D,Z$, the vertical direction and all difference spaces. For each of the 14 choices, linear elimination verifies compatibility, so the assignment defines a functional on the span. Applying it to the logarithm of the product equality gives (2).
- For each of the 15 four-direction subsets $S$, verify $D\notin K_0+Z+\sum_{t\in S}V_t$.
- For the 2500 and 3125 single-label tests, a direction with a single label and zero aggregate scalar contributes only $E_{t,\alpha}$. Other allowed directions are unrestricted. Test the same nonmembership with these replacements.
- For (4), subtract $\frac{\mu}{h}\sum_t(P_{t,p_t}-P_{t,q_t})$ from $D$. If there is a vertical root, also subtract $sP_{\infty,\alpha}$. Test nonmembership in $K_0+Z$ plus the difference spaces of all prefixes present. This gives $50\cdot4\cdot(1+5\cdot4)=4200$ tests through degree 11.
- For $\widehat\delta$ with six pairs, subtract the contributions of the five finite pairs and $s(P_{\infty,\alpha}-P_{\infty,\beta})$ with $\alpha\le\beta$. Keep only the difference spaces for the prefixes present. Neither $K_0$ nor $Z$ occurs in this case. The 12000 tests use degree 10.

All these tests give necessary conditions for equality in the free group. Membership in a column span does not establish a group identity.

## 5. The ordinary group with one direction omitted

This section uses the separate degree-14 calculation in [StarSlopes.md](StarSlopes.md) and [StarSlopes.cpp](../code/StarSlopes.cpp) with the same lifts. Omit the direction of $a$, imposing $q^5=1$ whenever $\pi(q)=0$ or $y_q\ne0$. Let $G$ be this quotient of $F$, $X=\ker(\pi_a:G\to\mathbb F_5)$ and $T=\ker(G\to B)$. Here $\pi_a,\pi_b$ are the two coordinates of $\pi$. The kernel $J_G$ below is distinct from $J_H=H\cap\ker(B\to R)$.

**Proposition.** The subgroup $X$ has exponent five and requires exactly four generators. We have $T\le\gamma_4(X)$. For $J_G=T\cap D_6(G)$,

$$
T/J_G\simeq C_5,\qquad
T\cap\gamma_n(X)=J_G\quad(n\ge5).
\tag{5}
$$

More precisely, $J_G$ is generated as a subgroup by the elements

$$
 q^5a^{-5\pi_a(q)}\qquad(\pi_a(q)\ne0,\ \pi_b(q)=0).
\tag{6}
$$

**Proof.** Each element of $X$ has trivial fifth power. Put $x_i=a^iba^{-i}$. Schreier rewriting gives generators $x_0,\dots,x_4,a^5$ for $X$. Since $(b^ma)^5=1$ for $m=1,2,3,4$,

$$
x_0^m x_1^m x_2^m x_3^m x_4^m=a^{-5}.
$$

Comparing $m=2$ with $m=1$ and cancelling on the right gives

$$
x_4=(x_0^2x_1^2x_2^2x_3^2)^{-1}x_0x_1x_2x_3.
$$

We can now eliminate $a^5$ as well. For the lower bound let $V$ be the additive group of $\mathbb F_5[t]/(t^4)$ with $C_5$ acting by multiplication by $1+t$. The group $V\rtimes C_5$ has exponent five since any nonidentity power $S$ of the action satisfies $1+S+\cdots+S^4=(S-1)^4=0$. Map $a$ to the generator of $C_5$ and $b$ to the vector $1$. The images of $x_0,\dots,x_3$ form the basis $(1+t)^i$, so $X$ maps onto $V$.

For any omitted root $q$, we also have $(b^m q)^5=1$ for $1\le m\le4$. Replacing $x_i$ by $q^ibq^{-i}$ gives the same product with right side $q^{-5}$. In $X/\gamma_4(X)$ the Lazard correspondence applies because the class is at most three and the exponent divides five. The logarithm of the product is a polynomial in $m$ of degree at most three with zero constant term. At four distinct points it equals $\log(q^{-5})$. Hence it is constant and zero, proving $T\le\gamma_4(X)$.

In the fifth graded layer of $F$, the six fifth powers of the linear representatives are independent. Read the coefficients of $X^{5-j}Y^j$ for $j=0,\ldots,4$ in the Magnus variables, then $Y^5$. Conjugation acts trivially on this layer. The five imposed directions therefore kill exactly five of these independent vectors in $D_5(G)/D_6(G)$. The image of $q^5$ for an omitted root is $\pi_a(q)$ times the nonzero image of $a^5$. Hence $T/J_G\simeq C_5$. As $a^5\in X$, we have $a^{25}=1$, making (6) well defined. The subgroup generated by (6) lies in $J_G$, is normalized by $a^5$ and together with $a^5$ generates $T$. Its index in $T$ is at most five, so it equals $J_G$.

To prove (5), put $Q=G/D_{15}(G)$ and $K=\ker(G\to Q)$. The degree-14 calculation cited above gives $|Q|=5^{35}$. Since $R$ has order $5^{34}$ and class 12, the kernel of $Q\to R$ has order five and is generated by the image of $a^5$, already visible modulo $D_6$. Thus $D_6(Q)$ injects into $R$ and $D_{13}(Q)=1$. In $G$ the abelianization has exponent five, the derived group has exponent dividing five and the group has exponent dividing 25. The Zassenhaus formula gives $D_n(G)=\gamma_n(G)$ for $n\ge6$. Consequently $\gamma_{13}(G)=\gamma_{15}(G)$ and the lower central series stabilizes from 13 on. Every finite quotient of $G$ is a 5-group and factors through $Q$. The image of $T$ in $Q$ gives $T\cap K=J_G$.

For each $n$, $G/\gamma_n(X)$ is finite as a finite extension of a finitely generated nilpotent group of exponent dividing five. Hence $K\le\gamma_n(X)$. Conversely, $\gamma_5(X)\le D_6(G)$ because $X$ has one-dimensional image in $D_1(G)/D_2(G)$, so $[X,X]\le D_3(G)$. Intersecting with $T$ gives (5). In particular the omitted fifth powers span exactly one line in the fourth lower central factor of $X$.

### Consequence for the character

Let $U_G$ be the image of $\mathcal U$ in $G$. Then

$$
U_G\cap T=U_G\cap J_G .
$$

Indeed, the lift of any formal word with image in $T$ is a product of fifth powers in $F$. The identity $M_0=0$ in (3), valid for every value of $\lambda$, kills the degree-five contribution of each finite slope. The vertical direction is imposed in $G$, so the word belongs to $D_6(G)$.

Thus $\lambda$ descends to $U$ if and only if it descends to $U_G$ and the resulting character kills $U_G\cap J_G$. The bounds on the number of factors establish neither condition. Although $J_G$ vanishes in every nilpotent quotient of $X$, a character of the subgroup $U_G$ need not extend to $X$. Whether this character exists and vanishes on the intersection remains open.

## References

- [G. Havas, G. E. Wall and J. W. Wamsley, The two generator restricted Burnside group of exponent five](https://staff.itee.uq.edu.au/havas/1974hww.pdf).
- [J. Mináč, M. Rogelstad and N. D. Tân, Dimensions of Zassenhaus filtration subquotients of some pro-p-groups](https://arxiv.org/abs/1405.6980).
- [The interpolation method applied to two other relations in math-lean](../../burnside-5/notes/PAIRWIDTH.md).
