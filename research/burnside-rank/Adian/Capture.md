# A bounded-radius consequence of one ordinary Star commutation

Paper reduction and exact HWW replay. Run `node Capture.mjs /path/to/math-lean`. This uses SymmetricMarkers, S136 §3 (the midpoint trick), StarGap and the HWW group. The residue computation does not need maximality. Infinitude implications do.

## Five tests on a fixed coset

Use $D=C_5*C_5$, $P_n=\langle y,w^5:\ell(w)\le n\rangle$ in syllable length, $S_n$ its right cosets fixed by $y$. Let $A,B_0$ square $x,y$ respectively while fixing the other generator, and $s=A B_0$. Write $R$ for the HWW image, $\pi$ for projection onto it, and
$$V=C_R(y)/\langle y\rangle.$$
We label $P_ng\in S_n$ by $\pi(g)$ in $V$. This is well-defined since $\pi(P_n)=\langle y\rangle$ and $\pi(g)y\pi(g)^{-1}\in\langle y\rangle$ equals $y$ by abelianization. Use this convention even if an inverse convention is used for markers. Denote the sets of labels of $S_n$ and $S_n^s$ by $I_n$ and $J_n$. Both increase with $n$.

The centralizer is elementary abelian, and the joint eigenbasis of $V$ normalized at each leading HWW pivot has the following weights. Lift each vector with $y$ coordinate zero.

|pivot|14|17|24|27|28|31|33|34|
|---|---|---|---|---|---|---|---|---|
|$A$|4|3|2|1|3|1|2|4|
|$B_0$|1|1|1|2|4|4|4|4|

Write $e_i$ for these eigenvectors, $e_{34}=g_{34}$, and $\lambda$ for its eigenbasis coordinate. Put $W=\langle e_{28},e_{31},e_{33}\rangle$. The following is uniform in $n$.

**If $I_n$ contains any point outside $W$, then $J_{753n+204}=\mathbf F_5 e_{34}$.** In particular one point of this kind already forces four distinct simultaneous markers at that later radius, and forces the one-sided imbalance of SymmetricMarkers to be at least four. A count of 126 distinct restricted labels of ordinary $y$-fixed cosets suffices. No squaring condition is imposed on the input point.

Indeed take the identity and the four actual endomorphisms of the free product
$$ f_d(x)=x^{yx^d},\qquad f_d(y)=y,\qquad 1\le d\le4,$$
with $a^b=b^{-1}ab$. The five forms $\lambda f$ in the displayed order have rows

```
00000001
24430001
22320001
23220001
21130001
```

Their common kernel is exactly $W$. Apply a successful map. The next section gives the controlled construction, including why substitution is valid on based witnesses.

## Radius bookkeeping

One may always use a representative $g$ of length at most $m=\lfloor5n/2\rfloor$ of a fixed coset, for $n\ge1$. In the free-product tree with edges indexed by $D$ consider the $P_n$ translates of the paths joining the base edge to its translates by the given generators. Their connected union is an invariant subtree. It contains the vertex $g\langle y\rangle$ fixed by $gyg^{-1}\in P_n$, since otherwise projection onto that subtree gives a second fixed vertex, violating freeness on edges. Each incident edge there represents the same coset since the stabilizer acts transitively on them. A path through that vertex gives a prefix representative of a generator, and using the other end gives an inverse suffix. The shorter one has the claimed bound.

Each $f_d$ costs at most $3l+2$ on length $l$ by alternation. Thus $u=f(g)$ has length at most $L=3m+2$ and $P_Nu$ is fixed by $y$ for $N=3n+2$. If $\lambda$ was nonzero from the outset use $L=m$, $N=n$. For every $a=s^i(u)$, one has $aya^{-1}y^{-1}\in P_N$ since $s$ preserves $P_N$ and $y^{2^i}$ generates $\langle y\rangle$. By moving the $y$ letters to the right this difference belongs to $Q_{N+2}=\langle w^5:\ell(w)\le N+2\rangle$ (the total $y$ exponent is zero modulo five). For a product of at most $b$ signed factors $a$ the corresponding difference lies in $Q_{N+2+2bL}$. Expand the product, conjugating the individual differences by preceding prefixes, including the factor itself for an inverse. Conjugation of a fifth power conjugates its root.

Take the two midpoint operations
$$t=u s^2(u)^{-1},\quad v=t^2u,\quad r=v s(v)^{-1},\quad w=r^2v.$$
In the centralizer over $R$ these average first over $s^2$, then over $s$. Thus the label of $w$ is $\lambda(\pi(u))e_{34}\ne0$. At the based level $v s^2(v)^{-1}=t^5$ and
$$w s(w)^{-1}=r^3(t^{-5}r)^2=(r^3 t^{-5}r^{-3})(r^4t^{-5}r^{-4})r^5.$$
Because $r^5$ is available one may use $r^{-2},r^{-1}$ for the two conjugators. All roots cost at most $42L$ since $\ell(r)\le10L$ and $\ell(t)\le2L$. The analogous difference for $w^2$ costs at most $92L$ by conjugating by $w$, of length at most $25L$. Both $w,w^2$ are products of at most 50 signed factors as above, hence are simultaneous witnesses at radius $N+2+100L$. Applying $A$ negates their labels and preserves both fixed conditions. This proves the claimed $753n+204$ bound, or $251n+2$ if $\lambda$ was already nonzero.

## An exact ordinary and substitution-invariant obstruction

Write $B$ for the ordinary group. Then $I=\bigcup I_n=\pi(C_B(y))/\langle y\rangle$, by finiteness of every expression as a product of fifth powers. In particular $I$ is a subspace invariant under every substitution $x\mapsto g,y\mapsto y^k$ for $g\in R$, $k\ne0$, by lifting the substitutions to the ordinary free object. We have exactly
$$\bigcup J_n=\{0\}\iff I\subseteq W\iff e_{34}\notin I.$$
Otherwise the union contains all five labels. The equivalence concerns the labels of simultaneous fixed points. There can be extra points with the same label. The condition $I\subseteq W$ would prove infinitude.

The space $W$ is the **largest** subspace avoiding $e_{34}$ even with invariance under the full indicated monoid. In fact there are exactly 28 invariant subspaces of $V$. This count is for the finite module, without claiming their realization by the ordinary centralizer. Since the torus weights are all distinct, each subspace is spanned by a subset of the eight rays. The smallest invariant spans containing an individual ray have the following pivot supports.

|ray|support|
|---|---|
|14|14,27,28,31,33,34|
|17|17,27,28,33,34|
|24|24,27,28,33,34|
|27|27,28,33,34|
|28,31,33,34 individually|the ray alone|

For the proof first add the 33 substitutions $x\mapsto xg_i$ for $2\le i\le34$, fixing $y$. The replay checks every relation on the images, projects each output on the eight rays, and takes transitive closure. These substitutions and the torus cover the invertible part. First factor a desired invertible map into a composition of torus and shear maps giving its action on abelianization and a map fixing $y$ and acting trivially on abelianization. For the latter, start from the identity. Adjust successive digits of the image of $x$ by composing on the right with powers of $x\mapsto xg_i$ for $i\ge3$. Each of these maps acts trivially on the associated lower central layers by multilinearity. Thus it preserves the HWW tails with diagonal one, and the next digit can be set without changing the earlier ones. This argument needs no triangularity of the shear $x\mapsto xy$ beyond the abelianization.

For singular substitutions both inputs lie in $Y=\ker(\epsilon_x:R\to C_5)$. The replay checks that every HWW commutator tail has at least the combined number of $y$ letters of the inputs in their defining brackets. Thus the series given by this count is central on $Y$, with seventh term trivial and sixth term generated by digits $28,31,33,34$. Every ray except $e_{14}$ has ordinary weight at least seven, so dies. The image of $e_{14}$ lies in that sixth term, already included in its support. This proves stability for the whole monoid. In particular applying more of these substitutions to a label in $W$ cannot activate the missing coordinate.

## Connection to the Star increments

Take the five marks $v_i$ of Star in ambient coordinates $x,y$ and set $z=v_0$. In $R$ put
$$E=g_{28}g_{33}^2g_{34}^4=e_{28}+3e_{31}+e_{33}+e_{34}.$$
In the HWW image **every one of the ten distinct pairs** $u=v_i,v=v_j$ ($i<j$) has
$$\langle u,v\rangle\cap C_R(y)=\gamma_4(H_R)=\langle E\rangle,\qquad [v,u,u,u]=E^{\kappa_{j-i}}$$
where $\kappa_{\pm1}=1$, $\kappa_{\pm2}=-1$. The last value also equals the short word `xxyxYYXXYXyy` evaluated at $(u,v)$ in $R$. These are finite calculations. The replay derives the orders of the pairs and the triangular kernels of $[\cdot,y]$ in all ten. The lower central log orders for $H_R$ are $12,8,5,1,0$.

For any omission $g=v_k$ ($k=1,2,3$), sign $\epsilon$, $h_i=z^i g^\epsilon z^{-i}$, and $i\ne j$, set $\delta=h_j^{-1}h_i$. **All 120 ordered signed increments** obey
$$\pi([\delta,z,z])=E^{-(i-j)\epsilon\kappa_k}.$$
Thus a genuine ordinary merger $\delta\in P_g$ puts this nonzero fourth-layer direction into the retained subgroup by a very specific word. If $[\delta,z,z]$ also commutes with $y$, all four simultaneous nonzero labels must appear, as must all 625 labels of the span of $e_{28},e_{31},e_{33},e_{34}$. The latter follows since the four $A$-translates of $E$ are independent. At the based level any member of $S_n$ with a nonzero label on this line forces all 625 labels by $41n+2$, using products of at most eight signed translates and the radius estimate above. The four simultaneous labels appear by $251n+2$.

A related retained-subgroup test asks for $m\in P_g$ whose image matches $\pi(\delta)$ and $[m,z,z,y]=1$ in the ordinary group. Excluding all such $m$ would either separate the signed Star family (hence the strict score improvement) or prove $[\delta,z,z,y]\ne1$, which also implies infinitude. A merger by itself has not been shown to force the extra commutation. Neither the exclusion nor the bound of four simultaneous fixed cosets has been proved.
