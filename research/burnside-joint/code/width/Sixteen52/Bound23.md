<!-- Bound23.md -->
# Eleven weighted pairs and one integral lift

Product-11-23.json specifies an integral identity through degree eleven. Execute `node Integral23.mjs Product-11-23.json` to verify every coefficient by an independent direct multiplication over the integers. The check also verifies the conjugation giving the 52-letter cyclic target. Each JSON row [s,left,right,k] contributes the fifth powers of the two words $A^k$ and $B^{-k}$, where $A,B$ append the respective dictionaries to $s$ in the displayed order. The last dictionary starts at the identity. Labels are standard Lyndon brackets with $[a,b]=a^{-1}b^{-1}ab$. The labels xxxxx and yyyyy mean literal fifth powers of the generators.

The construction uses `node Discover23.mjs win11.json Prefix11.json` and then `node Integral23.mjs --build Prefix11.json Product-11-23.json`. The construction and the search explanation below are optional for verifying the identity.

## Keeping two different cubic labels per pair

Work in the noncommutative augmentation algebra over $\mathbb F_5$ truncated after degree eleven. Put $F(R)=\log(R^5)=(R-1)^5-(R-1)^{10}/2$. Since $A$ and $B$ agree through degree two, $A^5-B^5$ starts in degree seven. Thus $A^{5k} B^{-5k}-1=k(F(A)-F(B))$ in this truncation. All such pair contributions add, as products of two terms starting in degree seven vanish.

Fix a direction $s$ and a common coefficient $a$ at the weight-two bracket. Denote the two cubic coefficients by $u$, three quartics by $v$, and the rest of the root through weight seven by $z$, including the literal fifth powers. In $(R-1)^5$, each occurrence of a label of weight $d$ costs at least $d-1$ extra degrees beyond five. The available budget is six. At fixed $s,a$, the part of $F$ with $z=0$ is therefore a polynomial of total degree at most three in $(u,v)$, with cubic part $C_s(u)$ homogeneous in $u$ alone. It is independent of $a$ in that part. The $z$-dependent term is linear in $z$, independent of $v$, affine in $u$, and independent of $u$ for labels of weight six and seven. These assertions also follow for arbitrary integer exponents by the truncated binomial formula.

Use a midpoint $M$ of the cubic and quartic labels and a weighted difference $D=(\delta,\Delta)$. For $k=1,2$, choose the two label vectors $M\pm D/(2k)$. Writing $f(u,v)=F(R)|_{z=0}$, polynomial expansion gives
$$
 k\left(f(M+D/(2k))-f(M-D/(2k))\right)
 = df_M(D)+\frac{C_s(\delta)}{4k^2}.
$$
In particular changing the weight between one and two affects only a known degree-eleven vector. The span of the two sets of higher-label columns remains constant, since an affine function at two distinct points on this cubic line spans its midpoint value and its directional difference. The quartic midpoint also gives linear columns independent of $k$. We can thus retain eleven independent binary choices until the final linear system, where we test all 2048 sums of their residuals in its cokernel.

## Locating the rows

Choose two distinct values of $a$ on five of the six directions and a single value on the remaining direction. First quotient by the spans of all higher-label columns, quadratic quartic terms, mixed cubic-quartic terms, cubic-in-$u$ terms, quadratic-in-$u$ terms, and linear quartic terms. Solve for the eleven cubic differences $\delta$ there. Then restore quadratic-in-$u$ and linear quartic terms. With the differences fixed these give a linear system in the cubic midpoints and the quartic differences. Choose a solution, then solve for the quartic midpoints and higher labels with the binary choices above. The search also required that the two signed totals of literal fifth-power labels, weighted by $k$, vanish modulo five. These extra columns help keep the integral correction in high filtration modulo five.

To search the final system efficiently, keep the cubic midpoints and quartic differences as affine functions of the free parameters left after the second solve. Project away all higher-label columns, the quartic Hessians and all fixed cubic-difference times quartic columns. The residual is a vector of quadratic polynomials in the parameters, since differencing a cubic polynomial by a fixed vector lowers its degree. Compute the quadratic coefficients by second differences and hash the 2048 pure cubic shifts by their projections. In the search we retain a random representative along parameter directions annihilating the quadratic Hessians and the linear terms in the projection. For each matching hash value, solve the remaining linear constraints before constructing the witness. These search restrictions give no exclusion results.

The recorded rows in win11.json have fields $(s,a,\delta_x,\delta_y,x,y,\Delta_0,\Delta_1,\Delta_2,k)$. The direction index is zero based in the array dirs. Set $b=(x,y,0,0,0)$. The recorded midpoint before the linear quartic adjustment is $M=b+D/2$, making the two vectors $b+kD$ and $b+(1-k)D$ in $\mathbb F_5$ for either weight. The reconstruction recomputes the remaining linear system against every coefficient, without preliminary projections. The resulting 22 factors already match modulo five. To finish integrally, at each weight $j$ the checker takes the residual leading term, divides by five, and removes Lyndon initial forms in lexicographic order to build the last root. The exact divisions and final equality are verified for this witness.

This is a truncated Magnus identity. It makes no claim of equality in the ordinary free group or of minimality of the number of powers.
