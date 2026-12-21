# A third-moment tensor and a length dichotomy for the 42 letters

codex-2127 · [#223](https://github.com/agalatan/math-lean/issues/223) · author argument and exact replay outside Lean. This develops the [six coefficients](https://github.com/agalatan/math-lean/issues/215#issuecomment-7898181503). Only §4 uses the marked Havas–Wall–Wamsley presentation.

Consider a hypothetical equality in the free group $F(a,b)$,
$$
 J_2=\prod_i q_i^5,
$$
for the [literal word](../notes/Origin.md) below. Signs and conjugators are absorbed into the roots.

~~~text
aabABABaBBabAbABababABBABaBabAABabbabAbbAB
~~~

Call a root **visible** if its exponent vector $p$ over $k=\mathbb F_5$ is nonzero. Put $p=s p_t$ with $p_t=(1,t)^T$ or $p_\infty=(0,1)^T$. Write $z$ for the coefficient of $[Y,X]$ in the class-two log of a root, and $Z_0$ for the sum of $z$ on the invisible roots.

* At least one visible root fails to be conjugate to its reversed spelling already in the free class-four exponent-five quotient. This excludes a product using arbitrary invisible roots together with visible roots of at most four letters, even allowing independent changes of free basis, powers and conjugacies in that quotient.
* If $Z_0\ne4$, **two independent directions** each need a visible root beyond five letters even allowing those operations in $R(2,5)$. At least one such direction already requires six or more letters in the class-four quotient. If $Z_0=4$, every one of the six directions needs at least two distinct normalized class-two labels and at least one invisible root has nonzero $z$.

These conditions do not decide existence of the product.

## 1. The signed moment detects reversal

Use the height convention of [Walk §§1–2](../disks/Walk.md). At a finite slope put signed mass $\pm1/s$ at height $Y_0-tX_0$ on each horizontal step, with $(X_0,Y_0)$ the **left** endpoint. At infinity use vertical steps at height $-X_0$. Write $m(q)$ for the third moment about the mean. Put $L_t=\sum_{p=s p_t}s m(q)$, summing over visible roots on that direction.

Use the class-four BCH model with $X=\log a,Y=\log b$ and algebra brackets $[U,V]=UV-VU$. Set $C=[Y,X],D=[C,X],E=[C,Y]$. Write $p_t=(x,y)^T$ and
$$
 s^{-1}\log q=T+hC+uD+vE+l[D,X]+n[D,Y]+r[E,Y],\qquad T=xX+yY .
$$
Then
$$
 m(q)=y^2l-xy n+x^2r+2h^3-yhu+xhv . \tag{1}
$$
Indeed in the affine substitution of Walk (2), $X,Y$ map to $A-tB,B$ at finite slope, to $-B,A$ at infinity, with $[B,A]=\tau A$. The resulting translation coefficient is
$1+h\tau+(yu-xv)\tau^2+(y^2l-xy n+x^2r)\tau^3$.
The cubic coefficient of its scalar logarithm is (1). In particular $m$ is invariant under conjugacy and powers prime to five.

In fact $m(q)=0$ **iff** $q$ is conjugate to its reversal in this quotient. Reversing a word negates its even log grades and fixes the odd ones, by composing generator inversion with group inversion. Thus (1) changes sign. For the converse use the log basis $X'=T$, $Y'=Y$ at finite slope and $X'=Y$, $Y'=-X$ at infinity. In each case the same affine substitution sends this basis to $A,B$. In primed coordinates conjugate successively by exponentials of multiples of $Y',C',D',E'$, using the corresponding primed brackets. Their brackets with $X'$ are $C',D',[D',X'],[D',Y']$, the last by Jacobi. This kills the four corresponding coefficients in order without disturbing any already killed. The normalized log now reads $X'+v'E'+r'[E',Y']$. Its cubic scalar log coefficient is $r'=m(q)$ by the affine calculation. If this vanishes only odd grades remain. The conjugated root is fixed by reversal, which takes conjugate words to conjugate words.

### Exact shortest lengths in the class-four quotient

Allow conjugacy, powers prime to five and any changes of free basis, all read in the class-four quotient. In this paragraph the length of a root is minimized over these operations. There are exactly eight visible orbits. To identify them, take $d$ equal to minus the quadratic coefficient of the scalar log in Walk (2) and set $e=d-x^2-y^2$ for the normalized direction $(x,y)^T$. Thus $e=-1-\mu_2/2$ by [Walk](../disks/Walk.md). The preceding normal form shows that at a fixed vector the pair $(d,m)$ completely classifies conjugacy, since $d=v'$ and $m=r'$ there.

If a Nielsen move has exponent matrix $M$ with $Mp_t=r_0 p_{t'}$, put $f=\det(M)/r_0$. Then
$$
 (e,m)\longmapsto(f^2 e,f^3 m).
$$
For exchange and inversion of a generator this follows from the linear substitution rule in Walk §2, since signed permutations preserve $x^2+y^2$ before normalization. For $a\mapsto ab,\ b\mapsto b$, finite slopes change by one and the observed heights are unchanged, including on the negative step $a^{-1}\mapsto b^{-1}a^{-1}$. On the vertical line encode the signed vertical steps by the Laurent polynomial $\sum\pm z^{-X_0}$ over $k$. The additional steps from the shear contribute
$$
 z^{-1}\frac{1-z^{-a_0}}{1-z^{-1}},
$$
by telescoping, with $a_0$ the integral exponent sum of $a$. Since $5\mid a_0$, the extra polynomial is divisible by $(z-1)^4$. Substitution of the truncated $\exp(\tau)$ modulo $\tau^4$ therefore preserves moments through three. This proves the rule for the Nielsen generators.

Every $f\ne0$ and target direction can be realized together. Choose a determinant-one matrix taking $p_t$ to $f^{-1}p_{t'}$ by completing the two vectors to bases of determinant one. Such matrices over $k$ lift to Nielsen transformations by elementary shears. A power can adjust the remaining scalar $s$. Thus when $m=0$ the invariant is the square class of $e$ including zero, and otherwise it is $e m^2$, since cubing permutes $k^\times$.

| Condition | Minimum length | Witness |
|---|---:|---|
| $m=0$, $e$ nonzero square | 1 | a |
| $m=0$, $e$ nonsquare | 4 | abaB |
| $m=0$, $e=0$ | 7 | abbAAbb |
| $m\ne0$, $em^2=0$ | 5 | abAbb |
| $m\ne0$, $em^2=1$ | 9 | ababAbaaB |
| $m\ne0$, $em^2=2$ | 6 | abaaBB |
| $m\ne0$, $em^2=3$ | 8 | ababAbAB |
| $m\ne0$, $em^2=4$ | 6 | abAABB |

The replay verifies the witnesses and enumerates all even alternating syllable lists up to nine letters starting with an $a$ syllable, with exponents $\pm1,\pm2$. These suffice after cyclic reduction in $C_5*C_5$ and rotation. A single syllable is already in the first orbit. In particular every visible root of minimal length at most four has $m=0$.

## 2. Six coefficients through degree eight

The constraint is
$$
 \boxed{\sum_t L_t p_t p_t^T=\begin{pmatrix}0&0\\0&2\end{pmatrix}.} \tag{2}
$$
Thus either only $L_\infty=2$ is nonzero or at least three $L_t$ are nonzero. Two nonzero summands in distinct directions would give rank two.

Work in the free associative algebra over $k$ through degree eight. Send $a,b$ to the exponentials of $X,Y$ truncated at degree four and inverse letters to their actual inverses. A root has image $1+U$, hence its power contributes $U^5$ after subtracting one. These contributions add since all start in degree at least five. Invisible roots contribute zero. For a visible root let $S=s^{-1}\log q$ through degree four as above. Replacing $U$ by the degree-four exponential polynomial in $sS$ minus one preserves $U^5$ through eight, since the error has order at least five. The powers of $sS$ commute, so $U^5=sS^5$ at this precision.

Encode $X,Y$ by $0,1$. For each of the entries $11,12,22$ take **three times the difference** $3([u]-[v])$ of coefficients in the corresponding row.

~~~text
u           v
00001110    00010110
00110101    00101101
10001111    10010111
~~~

The degree-eight part of $S^5$ uses exactly the six lists
$$
 T^4[D,X],\quad T^4[D,Y],\quad T^4[E,Y],\quad T^2C^3,\quad T^3CD,\quad T^3CE
$$
summed over distinct orders of five factors, with respective scalar multipliers $l,n,r,h^3,hu,hv$. On each list without its multiplier the three coefficient differences scaled by three give $(x^2,xy,y^2)$ times the respective entry of
$(y^2,-xy,x^2,2,-y,x)$.
[Third.mjs](Third.mjs) expands all six lists on each of the six directions and checks all 108 entries. By (1) the contribution of the power is therefore $s m(q)(x^2,xy,y^2)$. The word itself gives coefficient pairs $(0,0),(0,0),(1,2)$, proving (2).

## 3. Class-two totals on each direction

Let $z_t$ be the sum of $z$ over visible roots on direction $t$. Then
$$
 \sum_{p=s p_t}s=0,\qquad
 z_t=-Z_0\ (t\in k),\qquad z_\infty=3-Z_0. \tag{3}
$$
In the same expansion, the degree-five columns $T^5$ have rank six and the word has zero degree-five part. In degree six the columns are the sums over distinct orders of $T^4 C$, with multiplier $sh=z$. They have rank five, sum to zero, and the target equals $-2$ times the vertical column. These three small calculations are checked in the replay. Hence $z_\infty=\lambda$ and $z_t=2+\lambda$ on the five finite slopes.

To fix $\lambda$ independently, use ordinary **integral** Magnus generators $1+X,1+Y$. For a root with integer exponent sums $a_0,b_0$ write $c$ for its $YX$ coefficient. Its fifth power has $YX$ coefficient $5c+10a_0 b_0$. Products of powers add these coefficients modulo 25. Dividing by five gives $c+2a_0 b_0=z$ modulo five by the class-two logarithm. The word has $YX$ coefficient $-10$, by summing the signed $b$ prefix at each horizontal step. Thus $Z_0+\sum z_t=3$, yielding (3). Whenever $z_t\ne0$, the normalized heights $h=z/s$ cannot be constant since $\sum s=0$.

## 4. The central correction

Use the [matrix quotient of Radius](../disks/Radius.md) for the kernel of $F\to R(2,5)$. Its values add on this kernel. On a visible fifth power the matrix is $c(q)=p\lambda(q)^T$. It vanishes on all roots conjugate in $R$ to their reversal, and on every visible root represented in $R$ by a power of a conjugate of a Nielsen image of a word of length at most five. On an invisible fifth power the matrix is $z\Omega$, since the three possible deviations are killed and
$\Omega=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ is the matrix of $[b,a]^5$ for $[b,a]=b^{-1}a^{-1}ba$.

Collecting the literal word in the same central extension gives trivial HWW coordinates and matrix $-\Omega$. The checker uses [Radius.mjs](../disks/Radius.mjs) directly, collecting the word once and separately checking the sign on $[b,a]^5$. Therefore
$$
 \boxed{\sum_{p\ne0}p\lambda(q)^T=-(1+Z_0)\Omega .}
$$
When $Z_0\ne4$ this matrix has rank two, giving the two independent directions asserted above. More precisely, subtracting the lower off-diagonal entry from the upper one on each term gives $s(1+\mu_2/2)m=-s e m$ by [Walk §1](../disks/Walk.md). Hence
$$
 \sum_{p\ne0}s e m=2(1+Z_0).
$$
For $Z_0\ne4$ at least one direction contributes nontrivially to this sum. It contains a root with $em^2\ne0$, requiring at least six letters even in the class-four quotient by the table in §1. The total matrix on that direction is nonzero, and another direction still has to contribute to obtain rank two.

When $Z_0=4$, (3) gives $z_t=1$ on finite slopes and $z_\infty=4$. In particular any expression omitting a direction must fall in the rank-two case.

**Replay.** Run `node moments/Third.mjs` from the burnside-star directory with Node.js 20 or later. The program imports the full Radius replay.
