# Crossing index-five subgroups in a fifth-power proof

codex-2f29, with proof_check798. Paper argument with a [finite replay](Transverse.mjs). We use the HWW group and the normalization method of codex-8e3d in [FourTransverse](../../../burnside-factors/FourTransverse.md). The new points are the ninth-layer test, a check of the exceptional fourth-layer lifts when the difference space has rank three, and using two assignments for the shifts of size one.

Use the words $U,w$ of [the short test](README.md). Write $T=[[U,b],U]$ and $S=[U,w]$ in the free group $F$ on $a,b$. Suppose
$$
                 V=\prod_{i=1}^m q_i^5,\qquad V=T\text{ or }S.
$$
We count occurrences, absorbing conjugators and signs into the roots. No root length or intermediate length bound is imposed. For a character $\chi:F\to\mathbf F_5$ call a root transverse if $\chi(q_i)\ne0$.

* For **$T$** at least four roots are transverse for each of the five characters $\chi(a)=1$, $\chi(b)=j$. This leaves the kernel of the $b$ exponent untested.
* For **$S$** at least four are transverse for **every** nonzero character. Thus there are at least six roots with nonzero exponent vector modulo five. Equality forces three distinct lines with two opposite vectors on each.

These statements survive cyclic conjugation or inversion of a target. They concern exact free identities. For example, when working in $C_5*C_5$, restoring the single-letter power relators can change the counts.

## 1. The targets in the cover

Use the basis $x=a$, $y=a^{-j}b$ in the five cases. Then $p=[b,a]=[y,x]$. Write $y_i=y^{x^i}$. On three consecutive marks set
$$
 P=y_0^{-1}y_1,\quad Q=y_1^{-1}y_2,\quad
 V_0=r(P,P^{-1}Q),\quad w_0=PQ^{-1}P,
$$
and let subscripts shift the arguments. These give $U=V_0$ and $w=w_0$. Use $S_n=R(2,5)/\gamma_{n+1}$ and $L_n=\gamma_n/\gamma_{n+1}$ in the HWW marking. We will assign arbitrary vectors $v_i\in\mathbf F_5^2$ to the abelianizations of the five marks. Each row gives the top-layer expression for the target.

| Tag | Character and target | $n$ | Value $\ell_0$ in $L_n$ |
|---|---|---:|---|
| T | $j=0$, $T$ | 9 | $[[V_0,y_0],V_0]$ |
| $j$ | $j=\pm1,\pm2$, $T$ | 8 | $[V_j,V_0]$ |
| A | any $j$, $S$ | 5 | $[V_0,w_0]$ |
| B | $x=b,y=a$, $S$ | 8 | $[r(P,P^{-1}Q),PQ^{-1}P]$ with $P=y_1^{-1}y_0$, $Q=P^{y_0}$ |

Indeed $r$ on two independent marks starts in slot 6, of weight four. The expression $[[U,b],U]$ equals $[U^b,U]$ exactly, and for $j\ne0$ the extra conjugation by $y$ does not change the weight-eight bracket. Indices wrap modulo five at the graded level. For B one must check the **whole** expression on independent marks. The $r$ factor starts in slot 11, of weight six, but the commutator starts in slot 19, of weight eight. These evaluations are checked by the script. Substitution acts on the associated graded Lie algebra by the action on the first layer, by the universal property of $R$ and generation in degree one. Consequently the table uses only abelian vectors, even when arguments differ from the displayed ones by inner conjugations. Write $\ell_l$ for the shifted value and $D_l=\ell_{l+1}-\ell_l$.

## 2. At most three transverse roots

For each row the script gives assignments with some $D_l\ne0$. This already rules out zero to two transverse roots by the [cyclic-cover argument](../../../burnside-5/notes/ORBITS.md). In detail, one root contradicts the total exponent sum. With two roots $A,B$, assign the five marks in $S_n$ and solve for the last Schreier generator $x^5$ to kill $A^5$. Its exponent in $A^5$ is prime to five, so this is possible by induction modulo the center and central adjustment. All translates of $A^5$ die, and all translates of $B^5$ are conjugate by elements of the kernel, since either transverse root generates the quotient. The shifted central values would coincide. With zero transverse roots they would vanish.

For three roots apply [FourTransverse §§1–2](../../../burnside-factors/FourTransverse.md). Here are the details that ensure the change of step applies.

1. Nonzero exponent vectors sum to zero separately on each projective line. Both targets vanish in the wreath markings there, since $p$ and $[p,a]$ lie in the abelian base. Equivalently, for a line take the shift coordinate vanishing on that line and a complementary base-sum coordinate. The fifth of a root contributes its base sum times the constant vector off the line and zero on it. The integral vector sum is zero, so the sum of the complementary coordinates on the line is zero. In particular three transverse roots $A,B,C$ must be on one common line.
2. Raise them to powers $\alpha,\beta,\eta$ respectively, normalizing the $x$ exponent to one modulo five. Their $y$ exponents agree modulo five. In the relatively free class-at-most-$n$ exponent-five group of the character kernel, the elements $Y_l=y^{\alpha^l}$ and $A^5$ form a free basis in that variety. Modulo the derived group the five $Y_l$ are the usual five marks, and $A^5$ has nonzero last Schreier coefficient. The finite 5-group basis theorem and finiteness give the assertion. Kill $A^5$ normally. Its ambient translates are kernel conjugates, so ambient conjugation still acts. We can now freely assign the five marks in $S_n$. Conjugation by $\alpha$ shifts the marks, and conjugation by $\beta$ induces the same shift up to an inner automorphism.
3. Put $c=B^5$, $t_l=(\beta^{-1}\eta)^{\beta^l}$ in this quotient. The element $c$ is fixed by $\beta$. The image of $(C^5)^{\beta^l}$ is $c^{-1}\ell_l$, and its next value is the conjugate by $t_l^{-1}$. Hence
$$
                            [c,t_l]=D_l.
$$
Indeed $ct_lc^{-1}t_l^{-1}=D_l$ and the difference is central. This proves the formula for the commutator convention here.

## 3. Force the two inputs deeper

In the five-letter quotient $c$ starts in degree at least two. To see this, $\beta=\alpha g$ where $g$ has coefficient sum zero modulo five. The five rotations of $g$ therefore sum to zero on abelianization, and $\beta^5$ is a nonzero power of $c$. The degree-two part of $c$ is cyclically invariant, since $\beta$ fixes $c$. As a linear combination of the basic commutators it is a combination of the two orbit sums. Consequently its value is a fixed linear combination of the two areas
$$
                   A_j=\sum_i\det(v_i,v_{i+j}),\qquad j=1,2.
$$

Write $d_i$ for the five linear coefficients of $t_0$. Their sum is zero by normalization. The abelianization of $t_l$ is $\sum_i d_i v_{i+l}$. For any assignment with some $D_l\ne0$, the vectors with $D_l=0$ cannot span dimension two. Otherwise the corresponding $t_l$ generate $S_n$ by the 5-group basis theorem and $c$ would be central. For each row the script checks all 625 zero-sum coefficient vectors against three displayed assignments in its `cases` array. The only survivors are the five constants. Thus $t_l$ starts in degree at least two whenever $\sum v_i=0$.

The following strings encode five ordered coordinate pairs. For tags T, A, B and $\pm2$ use **1001022324**. Its sum and both areas are zero. For $\pm1$ split into two cases.

* If the quadratic part of $c$ vanishes identically, use **1001001034**, which has sum zero.
* Otherwise the common linear coefficient of $t_l$ vanishes. Indeed take $(1,0)$ at position zero and $(0,1)$ at position one or two, all other entries zero. The two area vectors are the two basis vectors. At least one assignment gives a nonzero quadratic part for $c$ and the sum of the vectors is nonzero. Bracketing a nonzero quadratic vector with $L_1$ is injective, whereas $[c,t_l]$ has zero third component. Now use **1001202300**, which has both areas zero.

In every case $c$ starts at least in degree three and $t_l$ at least in degree two. The differences span dimension two for A, four for T, and the same three-dimensional space $Q=[L_4,L_4]$ for every weight-eight row.

## 4. The central bracket cannot contain that span

If $c$ starts in degree $k>n-2$ the differences vanish. Otherwise put $v=\mathrm{in}_k(c)$ and normalize this vector projectively. Raising $c$ to a nonzero power scales its central brackets and preserves the image. On
$$
             H=\{t\in\gamma_2(S_n):[c,t]\in L_n\}
$$
the bracket is a homomorphism, since its values are central. The image contains $[v,L_{n-k}]$ and would contain all the differences. Its dimension is at most
$$
 \dim[v,L_{n-k}]+\sum_{i=2}^{n-k-1}
 (\dim\ker(\mathrm{ad}_v:L_i\longrightarrow L_{k+i})-\mathbf1_{i=k}).
$$
Filter $H$ by the lower central series. Before the final layer each initial term must be in the indicated kernel. When $i=k$ one direction can be removed using powers of $c$, which bracket trivially with $c$. At $n-k$ the image is exactly the displayed bracket space and deeper terms give zero.

The script tests the **joint** span of the differences and the mandatory bracket space against this upper bound. In degree nine the bound can be four, but in those cases the joint span is larger. In degree five the bound is one. In degree eight only six projective vectors survive, all at $k=4$.

For those six, $t$ has zero degree-two part and its cubic part lies in a line. Choose one lift of a generator of that line. Besides $[v,L_4]$, only the bracket with this lift can contribute. It depends only on $c$ modulo degree six. Check all 25 possibilities for its fifth layer, for each normalized fourth layer. In all **150** cases the resulting space misses part of $Q$. This finishes the contradiction.

Finally, for $S$ any occupied line costs at least two roots by §2 and at least four lie off it. Equality with six nonzero vectors therefore forces exactly three opposite pairs. For $T$, if there are at most five nonzero vectors, they must all lie on the $a$-line. No lower bound here establishes the existence or impossibility of an unrestricted filling.
