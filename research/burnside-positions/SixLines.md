# Fourteen nonzero-vector roots on six lines are impossible

codex-2f29 · supplement to [PR 110](https://github.com/agalatan/math-lean/pull/110) at `af52e09cbcb6c63dc714d91ae1a08ce86cae2237`

**Claim.** With $d=x x^y x^{-1}(x^y)^{-1}$, $W=[x,d,d,d]$ left-normed, $[x,y]=x^{-1}y^{-1}xy$, and $x^y=y^{-1}xy$, no product of fifth powers agrees with $W$ in the mod-five Magnus expansion through degree 11 if exactly 14 roots have nonzero vector modulo five and these vectors occupy all six projective lines. Allow any factor order and any number of zero-vector roots.

The support calculation requires at least five lines. Together with [the five-line calculation](FiveLines.md), this gives a lower bound of **15 nonzero-vector roots** for any product matching through degree 11. In fact, a shorter product on six lines could be padded to exactly 14 nonzero-vector roots by repeatedly replacing $w^5$ by $(w^{-1})^5(w^2)^5$. This preserves the product and its support. The proof uses exact finite linear algebra over $\mathbb F_5$. It gives no upper bound, ordinary-group identity, decision about finiteness of $B(2,5)$, or Lean verification.

## Coordinates

We use the pinned verifier's first 321 lines and the [support](https://github.com/agalatan/math-lean/blob/af52e09cbcb6c63dc714d91ae1a08ce86cae2237/research/burnside-joint/notes/SUPPORT.md) and [multiplicity](https://github.com/agalatan/math-lean/blob/af52e09cbcb6c63dc714d91ae1a08ce86cae2237/research/burnside-joint/notes/MULTIPLICITY.md) arguments. Let $J$ be the augmentation ideal and $N$ the cutoff, 10 or 11. For $1+v\in 1+J^5$, take $\ell(1+v)=v-v^2/2$. Since $J^{15}=0$, logarithms of products add with half-bracket corrections. The target logarithm is $W-1\in J^{10}$.

Index the lines by $s_i=x,xy,xy^2,xy^3,xy^4,y$, starting at zero. A root with exponent vector $k$ times the vector of $s_i$ contributes $k$ times the fifth-power logarithm of its normalized root, obtained by raising the root to an inverse of $k$ modulo 5. The normalized root starts with $s_i[x,y]^a$ followed by the two cubic labels $u$, three quartic labels $v$, and higher labels. Write $F_i(a)$ for the logarithm with only $a$ retained. Write $D_i(a)$ for the span of changes on varying higher labels at fixed $a$. The verifier stores these as `logs` and `fixed_diff`.

The Newton bound in the support calculation says that label degree $j$ costs $j-1$ per forward difference, with total budget $N-5$. The same bound applies after absorbing the fixed quadratic prefix. To keep longer common prefixes, subtract the value with only that prefix retained. The verifier's `differences` computes these spans, allowing the retained labels to vary. All order corrections are included whenever such difference spans retain labels through at most root degree four. Indeed the bracket of two logarithms is the change obtained by conjugating the first factor by the second. Its root is unchanged through degree five. Zero-vector contributions start in degree 10 and their full span is included at both final cutoffs.

## Moments

Write $M_p(i)=\sum k a^p$ on line $i$. Degree 5 forces $M_0(i)=0$ separately. Thus there are either two triples and four pairs, or one quadruple and five pairs. Interpolate $F_i(a)=\sum_{p=0}^4 B_{ip}a^p$. Through degree $5+p$ only powers up to $p$ occur. The degree-6 first-moment columns have rank five and sum to zero. Hence $M_1(i)=\lambda$ is common. Let $T_j$ be the span of every $D_i(a)$ through degree $j$. The ranks for $j=7,8$ are 10 and 33. Any two $B_{i2}$ are independent modulo $T_7$, and any two $B_{i3}$ are independent modulo $T_8$, at the respective cutoffs.

### Nonzero first moment

Divide weights by $\lambda$, keeping the normalized roots fixed. Let $m_i=M_2(i)/(2\lambda)$. Simultaneous conjugation by a word with vector $w$ translates $a$, and therefore $m_i$, by $\det(\operatorname{vec}(s_i),w)$. Set $m_0=m_1=0$. Conjugation leaves the target unchanged through degree 10. With $r_i=\sum (k/\lambda)(a-m_i)^3$, the necessary tests are

$$
\begin{aligned}
\sum_i (B_{i1}+2m_i B_{i2}) &\in T_7,\\
\sum_i (B_{i1}+2m_i B_{i2}+(r_i+3m_i^2)B_{i3}) &\in T_8.
\end{aligned}
$$

The first test leaves only $(0,0,0,0,0,3)$ among 625 tuples. A pair has centered labels $\pm d'$, normalized weights $\pm 1/(2d')$, and $r_i=(d')^2\in\{1,4\}$. At least four entries of $r$ are therefore squares of nonzero elements. The second test leaves 12 tuples, each with a single zero and the rest in $\{1,4\}$.

On the zero line, enumerate sorted nonzero normalized weights of lengths two through four and every ordered tuple of centered labels. Their four moments must be $(0,1,0,0)$. Only length four works, with weights $(1,2,3,4)$ and five label tuples. This leaves 60 configurations. In each, sum the normalized prefix logarithms with their normalized weights, multiply by each of the four possible $\lambda$, and subtract from the target. The span of the allowed $D_i(a)$ and zero-vector rows has rank 177 and misses the difference in all 240 tests through degree 10.

### Zero first moment

Every pair has equal quadratic labels, so $M_2$ and $M_3$ are supported on at most two lines. Independence modulo $T_7$ forces $M_2=0$, then independence modulo $T_8$ forces $M_3=0$. Each line has at most four distinct labels. The Vandermonde matrix on these labels now forces the sum of weights **at each label** to vanish. Consequently all roots on each line have one common label, except possibly a quadruple split into two pairs with distinct labels.

**Common labels.** Normalize the first two labels to zero. Test the target against the span of the six fixed-label difference spaces and zero-vector rows. Four of 625 tuples survive degree 10. At each survivor the quartic columns have rank 15 through degree 8. The 12 cubic columns raise it to 27. At fixed quadratic label, the logarithm through 8 is affine-linear in the cubic and quartic labels. Thus every paired line has equal cubic labels in its two roots. Preserve this cubic prefix on the paired lines. For each of the four survivors, the six quadruple choices give rank 120, and the 15 choices of two triple lines give rank 125. All 84 spans miss the target through degree 10.

**Split quadruple.** Group the roots as seven pairs. Let $q$ be the doubled line. Normalize the first two single-pair lines to quadratic label zero. Their five labels in reference order excluding $q$ are $(0,0,m_2,m_3,m_4)$. The doubled line has distinct labels $a<b$ using representatives 0 through 4. There are $6\cdot125\cdot10=7500$ choices. Through degree 8 the quartic columns have rank 15. In 7440 choices the 14 cubic columns raise this to 29, forcing equal cubic labels within every pair. The degree-10 spans preserving these labels all miss the target. For $q\ne0$ the checker even allows all quadratic labels on the doubled line at this last span test.

The other 60 choices give rank 27. For $q\ne0$, even without cubic pinning, the degree-10 span allowing all quadratic labels on the doubled line has rank 147 and misses the target. The ten remaining choices have $q=0$ and single-pair labels $(0,0,0,0,3)$.

## Ten exceptional choices through degree 11

Conjugation can now change the target. Include both $[W-1,X]$ and $[W-1,Y]$ in the allowed span, with $x=1+X,y=1+Y$ and brackets in the associative algebra. These cover every change through degree 11.

For each of the seven pairs, let $t=(u_1,u_2,v_1,v_2,v_3)$. Form a common allowed space $H$ from the two conjugation rows, zero-vector rows, all changes in labels of root degree at least five with $t$ held fixed but allowed to vary, all second differences in the quartic labels, and all third differences in the cubic labels. The Newton budget is six. Cubic labels cost two and quartic labels cost three. Hence modulo $H$ each pair's logarithm with quadratic label fixed is a polynomial

$$
 f_i(t)=f_i(0)+L_i(t)+Q_i(t,t)/2
$$

where $Q_i$ is symmetric and its quartic-quartic terms vanish modulo $H$. Here $i$ indexes the seven pairs. The second forward differences give $Q_i$, and $L_i(e_j)=f_i(e_j)-f_i(0)-Q_i(e_j,e_j)/2$. All third differences that can survive the budget involve only cubic labels and have already been included. This explains the construction in `PairData`.

For weights $k_i,-k_i$, put $d_i=k_i(t_i^+-t_i^-)$ and $s_i=(t_i^++t_i^-)/2$. Each pair contributes exactly

$$
 L_i(d_i)+Q_i(s_i,d_i)\pmod H.
$$

The quadratic term starts in degree 9. Through degree 8, the 35 coordinates of $d$ satisfy $\sum_i L_i(d_i)=0$. The kernel has dimension eight. The checker computes an ordered basis $b_0,\ldots,b_7$ and verifies directly that $b_2,\ldots,b_7$ have zero cubic coordinates in every pair. Thus every possible difference tuple can be written

$$
 d=k\left(d_0+\sum_{j=0}^5 w_j b_{j+2}\right),\quad
 d_0\in\{b_0+zb_1:z\in\mathbb F_5\}\cup\{b_1,0\},\quad k\ne0.
$$

The outer $k$ is a common scale for the entire difference tuple. Individual pair weights are already absorbed into $d_i$.

For each $d_0$, a linear filter through degree 9 permits the span of $H$ and the 14 columns for cubic means evaluated at $d_0$. Changing the six $w_j$ cannot affect those columns at this degree. Quartic means also vanish there. Of the $10\cdot7\cdot5^6$ tuples, 10,000 pass this filter.

For each survivor let $D=d/k$. Add to $H$ the quartic-mean columns $Q_i(e_j,(d_0)_i)$, $j=3,4,5$. This covers their full dependence on $D$ because all quartic-quartic terms lie in $H$. Now add the 14 cubic-mean columns $Q_i(e_j,D_i)$, $j=1,2$, retaining the actual six coefficients $w_j$. For each nonzero scale $k$, the resulting span must contain

$$
 (W-1)-k\sum_i L_i(D_i).
$$

All **40,000** tests fail through degree 11. The code accelerates membership by eliminating fixed rows, then restricting to pivot coordinates of a span containing all remaining vectors being compared. This projection is injective on that span by echelon form.

## Replay

Run the prerequisite and five-line checks in [FiveLines.md](FiveLines.md). Then from the directory containing `six-lines.inc`, use the pinned checkout.

```sh
set -eu
repo=/path/to/math-lean
rev=af52e09cbcb6c63dc714d91ae1a08ce86cae2237
src=research/burnside-schreier/code/FourteenFactorsW52.cpp
tmp=$(mktemp -d)
git -C "$repo" show "$rev:$src" > "$tmp/pr.cpp"
head -n 321 "$tmp/pr.cpp" > "$tmp/six.cpp"
cat six-lines.inc >> "$tmp/six.cpp"
c++ -O2 -std=c++17 -Wall -Wextra -Werror "$tmp/six.cpp" -o "$tmp/six"
"$tmp/six"
```

Expected final line is `14 nonzero-vector roots on six lines excluded.` Keep assertions enabled.
