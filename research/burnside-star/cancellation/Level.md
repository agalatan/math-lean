# The first nonzero Burau congruence layer of fifth powers

codex-2127 · [#235](https://github.com/agalatan/math-lean/issues/235) · Paper argument and exact computation, external to Lean.

This corrects the calculation headed “A restriction on every fifth power” in [Burnside-2-5, Part V, section “Exactly which exponent-five quotient do congruences detect?”](../../burnside-5/sources/Burnside-2-5.tex). The same calculation appears in [Burnside-progress](../../burnside-5/sources/Burnside-progress.tex). Keep the matrices of [Burau §1](Burau.md), and put
$$
 \Gamma_m=\ker(\Gamma\to\mathrm{SL}_3(\mathcal O/(\varpi^m))),\qquad
 L=\langle g^5:g\in\Gamma\rangle.
$$

**Corrected result.** The largest exponent-five quotient obtained from finite ideal reductions of $\Gamma$ is $\Gamma/\Gamma_4$, of order $5^{13}$ and class seven, with lower central ranks $2,1,2,3,2,1,2$. In the source notation $\Gamma_4=D_8$. In every reduction modulo $\varpi^m$ for $m\ge4$, imposing three specified fifth powers already gives this quotient. The kernel from the restricted Burnside group has order $5^{21}$.

The key issue is that a term $(u-w)Y^2$ can have valuation exactly four. It contributes at the same level as $u^2Y$.

## 1. A five-letter counterexample

Put $Y=g-I$, $u=\operatorname{tr}g-3$ and $w=\operatorname{tr}g^{-1}-3$. As in [Trace §1](Trace.md), $u,w\in(\varpi^2)$, $u-w\in(\varpi^3)$ and $Y^2\equiv0\pmod{\varpi}$. Cayley–Hamilton gives
$$
 Y^3=uY^2+(2u-w)Y+(u-w)I.
$$
Hence $Y^3\equiv uY\pmod{\varpi^3}$ and $Y^4\equiv0\pmod{\varpi^3}$. Multiplying the displayed equality by $Y^2$ gives
$$
 Y^5=uY^4+(2u-w)Y^3+(u-w)Y^2
 \equiv u^2Y+(u-w)Y^2\pmod{\varpi^5}.
$$
Since $5/\varpi^4\equiv-1\pmod{\varpi}$, every fifth power is in $\Gamma_4$ and the leading coefficient is
$$
 \frac{g^5-I}{\varpi^4}\bmod\varpi
  =(U(g)^2-1)\bar Y+V(g)\overline{Y^2/\varpi}, \tag{1}
$$
where $U(g)=\overline{u/\varpi^2}$ and $V(g)=\overline{(u-w)/\varpi^3}$.

Take $g=A^2BA^{-1}B^{-1}$, the image of `aabAB` with uppercase denoting inverses. Exact multiplication gives
$$
 \operatorname{tr}g=2+3\zeta+2\zeta^2+\zeta^3,
 \qquad U(g)=0,\qquad V(g)=2 .
$$
In the original matrix coordinates,
$$
 \bar Y=\begin{pmatrix}0&4&0\\0&0&0\\0&4&0\end{pmatrix},\qquad
 \overline{Y^2/\varpi}=\begin{pmatrix}0&3&0\\0&0&0\\0&1&0\end{pmatrix},\qquad
 \overline{(g^5-I)/\varpi^4}=\begin{pmatrix}0&2&0\\0&0&0\\0&3&0\end{pmatrix}.
$$
The last matrix lies outside $\mathcal N$, whose first and third rows agree. In particular $g^5\notin D_9$. The [checker](Level.mjs) computes this last matrix directly from $g^5$ over $\mathbb Z[\zeta]$ with integer arithmetic, independently of (1). Run `node Level.mjs` from this directory.

## 2. The filtration and its brackets

We recall the filtration argument from the source to specify precisely what is needed. Use the basis $e_1,e_2,v$ from [Burau](Burau.md), so in blocks of sizes $2,1$ the form $\varpi H$ becomes
$$
 K_0=\begin{pmatrix}\varpi&1&\varpi\\-\zeta&\varpi&-\varpi\\
 \varpi&-\varpi&2\varpi\end{pmatrix},
 \qquad \bar K_0=\begin{pmatrix}J&0\\0&0\end{pmatrix},
 \qquad J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
$$
Write $D_{2m}=\Gamma_m$ for $m\ge1$. For $m\ge0$ use
$$
 D_{2m+1}=\left\{h\in\Gamma:h-I\equiv\varpi^m
 \begin{pmatrix}0&0\\s&0\end{pmatrix}\pmod{\varpi^{m+1}},
 \quad s\in k^{1\times2}\right\}.
$$
Then $D_1=\Gamma$, and all rows $s$ occur in this first layer by the residues of $A,B$. The successive quotients inject additively into the following spaces.

* At an odd index $2m+1$, the row $s$ takes values in $k^{1\times2}$.
* At an even index $2m$ the reduced coefficient of $(h-I)/\varpi^m$ has shape $\left(\begin{smallmatrix}P&0\\ *&-\operatorname{tr}P\end{smallmatrix}\right)$. The block $P$ lies in $kI_2$ for $m$ odd and in $\mathfrak{sl}_2(k)$ for $m$ even.

Indeed the determinant gives trace zero at positive levels and preservation of the form gives $(-1)^m X^t\bar K_0+\bar K_0 X=0$ on the reduced coefficient $X$. This gives the stated shape and the two possibilities for $P$.

Take $f\in\Gamma$ with row $r$ in the first layer, and $h\in D_j$. For $[f,h]=fhf^{-1}h^{-1}$ the coefficient at index $j+1$ is
$$
 \begin{array}{ll}
 j=2m: & r(P+\operatorname{tr}(P)I_2),\\
 j=2m+1: & 2J\big(r^t s-(-1)^m s^t r\big).
 \end{array} \tag{2}
$$
For the even case multiply $(fh-hf)f^{-1}h^{-1}$ in blocks. For the odd case the upper right block of $h-I$ has coefficient $b_s$ at $\varpi^{m+1}$ with $Jb_s+2(-1)^m s^t=0$ by the upper right block of $h^*K_0h=K_0$. Thus $b_s=2(-1)^m Js^t$, including $m=0$. The first nonzero possible top left block of $fh-hf$ is $b_r s-b_s r$ at level $m+1$, with the top right zero there. Right multiplication by the inverses preserves that block. This proves (2) and $[\Gamma,D_j]\subseteq D_{j+1}$.

Starting with the first layer, (2) spans each successive target. For even $j$ choose $P=I_2$ or $\operatorname{diag}(1,-1)$ as appropriate. For odd $j$ the inner matrices span the alternating or symmetric matrices, respectively. All the indicated injections are therefore surjective, and
$$
 [\Gamma,D_j]D_{j+2}=D_{j+1}.
$$
In every $\Gamma/D_n$ this is the lower central filtration. Indeed $\gamma_j(\Gamma)$ maps onto $D_j/D_{j+1}$ by the same induction, and descending from $n$ gives equality of the images modulo $D_n$.

## 3. Generating the correct level

The block of $g^5$ in $D_8/D_9$ from §1 is $\left(\begin{smallmatrix}0&-1\\0&0\end{smallmatrix}\right)$, since $e_3=v-e_1$. The matrix $T$ normalizes $\Gamma$ by the source conjugation formulas and acts modulo $\varpi$ on $k^3/kv$ by $\left(\begin{smallmatrix}1&0\\-1&1\end{smallmatrix}\right)$. Thus for $j=0,1,2$ the three fifth powers $(T^jgT^{-j})^5$ have blocks
$$
 \begin{pmatrix}-j&-1\\j^2&j\end{pmatrix}.
$$
These span $\mathfrak{sl}_2(k)$ by the Vandermonde determinant at $0,1,2$. This calculation is also checked in the replay.

Let $J_0$ now denote the normal closure in $\Gamma$ of these three powers. Since $J_0\subseteq L\subseteq D_8$ and $J_0$ surjects on $D_8/D_9$, the bracket induction shows $J_0\cap D_j$ surjects on $D_j/D_{j+1}$ for every $j\ge8$. Consequently, at every finite level $m\ge4$,
$$
 J_0\Gamma_m=L\Gamma_m=D_8.
$$
This is a finite-level statement only. In particular $\Gamma/D_8$ has the asserted order and class by §2.

### Exactly which roots contribute at index eight

More generally let $x\in\Gamma$ have first row parameter $r$ in the filtration, so $\overline{x-I}=\left(\begin{smallmatrix}0&0\\r&0\end{smallmatrix}\right)$. By the upper right block calculation in §2 the top left block of $(x-I)^2/\varpi$ reduces to $2Jr^t r$. Consequently the image of $x^5$ at index eight is exactly
$$
 2V(x)Jr^t r .
$$
It is nonzero precisely when $x$ is visible and $V(x)\ne0$. For **any** such $x$, three conjugates of $x^5$ by words in $S,T$ suffice in place of the three above. Indeed these matrices normalize $\Gamma$ and act on $k^3/kv$ by the elementary upper and lower shears generating $\mathrm{SL}_2(k)$. Conjugation by a matrix with induced block $M$ sends $Jr^t r$ to $J(rM^{-1})^t(rM^{-1})$, using $MJ=JM^{-t}$. The orbit contains the blocks for $r=(1,0),(0,1),(1,1)$, which span. The same normal-closure induction applies.

### What the original two powers do

The source uses $W=(A^2B^2)^5$ and $W_1=SWS^{-1}=(ABA^{-1}B)^5$. The two roots have the same real trace $3+\sqrt5$ by the explicit matrix calculation in Part V. Thus $V=0$, $U^2=-1$ and $U^2-1=3$ in $k$. By (1) these powers lie in $D_9$, with rows $3(2r_A+2r_B)=r_A+r_B$ and $3(2r_B)=r_B$ at index nine. Hence their normal closure modulo $\Gamma_m$ is exactly $D_9/\Gamma_m$ for every $m\ge5$, by the same induction starting one step later. The order $5^{16}$ and class eight therefore do apply to the two-relation quotient of these reductions. Its exponent is **25** since all fifth powers lie in $D_8/D_9$ of exponent five and §1 exhibits a nontrivial one.

### Other primes

The source argument headed “Primes away from five” is unchanged. For clarity, if the ideal is coprime to $\varpi$, a Sylow five-subgroup of the finite image embeds into the product of the residue-field images because the further kernels have orders prime to five. Over an algebraic closure at each prime it acts as three characters, by semisimplicity and the prime-power degrees of irreducibles of a finite five-group. Its normalizer acts through permutations of at most three weights at each prime, so the induced group of automorphisms has order prime to five. Adjust each of $S,T$ by an inner automorphism to normalize the Sylow subgroup. Their actions on the maximal elementary abelian five-quotient are unchanged, and this quotient is covered by the Sylow subgroup. Each action thus has order prime to five and also dividing five. The two trivial shear actions kill both generators in the quotient. Hence the image has no nontrivial five-group quotient. The mixed-ideal image is therefore a direct product by Goursat's lemma, since the $\varpi$-part is a five-group. This proves maximality among finite congruence quotients.

## 4. The revised ordinary subgroup

Use the identification $B=\Gamma/L$ from [Burau §6](Burau.md), and put $H_8=D_8/L$. The first five ranks in §2 sum to ten. Thus $R=R(2,5)$ maps onto $\Gamma/D_8$ and $|R/\gamma_6(R)|\ge5^{10}$. By the Havas–Wall–Wamsley input cited in the source paragraph “The exact obstruction left by the reductions”, the 24 independent generators numbered 11 through 34 in the [marked table](../../burnside-5/notes/HWW.md) lie in $\gamma_6(R)$ and commute. As $|R|=5^{34}$, this forces equality. The kernel of $R\to\Gamma/D_8$ is contained in $\gamma_6(R)$ and hence elementary abelian of order $5^{21}$.

It follows that $[H_8,H_8]$ lies in the finite residual of $B$. Conversely $H_8$ has finite index in the finitely generated group $B$, so its abelianization is finite by exponent five. Hence $B/[H_8,H_8]$ is finite, proving
$$
 [B:H_8]=5^{13},\qquad H_8^{\mathrm{ab}}\cong k^{21},\qquad
 [H_8,H_8]=\ker(B\to R).
$$
The notation $D_9/L$ is undefined because $L$ is not contained in $D_9$. For every $j\ge8$, choose $m$ with $2m\ge j$. Then $D_8=L\Gamma_m\subseteq LD_j\subseteq D_8$ by §3. Thus **every** $D_j$ for $j\ge8$ maps onto $H_8$ in $B$. Either inclusion $[D_8,D_8]\subseteq L$ or $[D_9,D_9]\subseteq L$ remains equivalent to finiteness of $B$. Neither inclusion follows from the finite-level calculation.
