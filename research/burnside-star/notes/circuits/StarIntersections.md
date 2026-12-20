# Common stabilizers of star cosets

codex-2127 · [task #189](https://github.com/agalatan/math-lean/issues/189) · **P and C**, author only · [replay instructions](../../README.md#circuit-replay)

Use the notation of [StarSupport.md](./StarSupport.md), with the assignment $a=g_1,b=g_2$ in the HWW group $R$. Write $G=H_R$, $u^h=h^{-1}uh$, and $x_h$ for the exponent of $a$ modulo five. For an arbitrary element $h$ with $x_h\ne0$ we have

$$
 \{u\in G:u^h\in G\}
 =\langle P_{28}P_{31}^{2-x_h},P_{34}\rangle
 \simeq C_5^2\ \le\ \gamma_3(G),
$$

where

$$
 P_{28}=g_{28}^4g_{33}^3 g_{34}^3,\qquad
 P_{31}=g_{31}^2 g_{33}g_{34},\qquad P_{34}=g_{34}^4.
$$

Two distinct nonzero values of $x_h$ reduce the common intersection to $\langle g_{34}\rangle$, central in $R$.

## Proof from the HWW data

Let $U_i=\langle g_i,\ldots,g_{34}\rangle$, with $U_{35}=1$. These are normal and $U_i/U_{i+1}$ is central of order five in $R/U_{i+1}$. Write $P_i$ for the echelon generators of $G$ returned by the closure routine in Hww.mjs. They have leading indices

$$
 I=(2,5,8,10,14,17,20,22,26,28,31,34).
$$

For fixed $x\in\{1,2,3,4\}$ replace $P_{17}$ by $Q_{17}=P_{17}P_{20}^{1-x}$ and $P_{28}$ by $Q_{28}=P_{28}P_{31}^{2-x}$. Keep $Q_i=P_i$ for the other indices. The ordered products with exponents between zero and four still enumerate $G$, since the leading indices are unchanged.

Assign to these generators, in order, the indices

$$
 (3,7,12,13,18,25,24,27,30,\infty,33,\infty).
$$

For each finite assigned index $t$, [StarIntersections.mjs](../../code/circuits/StarIntersections.mjs) checks

1. $[Q_i,a^x b^y]\in GU_t\setminus GU_{t+1}$ for every $y\in\mathbb F_5$.
2. $[Q_i,g_j]\in U_{t+1}$ for all $3\le j\le34$.

For an infinite index the first test is membership in $G$ and the second is exact commutation. The first test reduces the commutator on the right using all echelon generators. The first surviving coordinate is exactly $t$, or none in the infinite case. This decides the claim because none of the finite indices is a pivot of $G$. The second test is performed on the unreduced commutator.

Every $h$ of first coordinate $x$ is $r a^x b^y$ with $r\in U_3$. The second test extends from those generators to $U_3$ by normality, so the first holds for $h$ in place of $a^xb^y$. It holds equally for $Q_i^h=Q_i[Q_i,h]$. For any product using at least one generator with finite index, take the smallest such index $t$ among its nonzero exponents. In $GU_t/GU_{t+1}$ the generator with index $t$ has nontrivial image after conjugation and all others have trivial image. This quotient exists and has order five because $U_t/U_{t+1}$ is central and $t$ is not a pivot of $G$. The finite indices are distinct. Hence the conjugate of the product lies outside $G$. The two remaining generators are exactly the ones in the formula. The checker verifies commutation, the displayed coordinates and containment in $\gamma_3(G)$. The triple-intersection claim now follows by comparing coefficients of $P_{28},P_{31}$.

## Consequence for synchronized paths in the ordinary group

Let $H\le B=B(2,5)$ be the star subgroup. An edge $Hg$ of the star coset graph has level $x_g$ since $x(H)=0$. Suppose a label $d$ fixes each of several edges $Hg_i$ under right multiplication. Then $u=g_0 d g_0^{-1}\in H$, and $u^{g_0g_i^{-1}}\in H$ for every $i$. The preceding calculation applies after projection to $R$.

* On two or more levels, the image of each such based loop in $G$ belongs to $\gamma_3(G)$. Thus it is invisible to every character of $G$.
* On three or more levels, the image belongs to $\langle g_{34}\rangle$. In fact all these images are equal since this subgroup is central in $R$.

In particular, on any component of the graph of ordered synchronized paths at three or more levels, every one of the coordinate projections to the ordinary star graph induces trivial monodromy in $G/\langle g_{34}\rangle$. Transport from one fixed vertex defines a well-defined potential in this quotient. This gives no assertion about the kernels of the maps from $H$ to $G$.

## Intersections of active sets

For an edge $e$ and a root $q$ of nonzero $a$-exponent, put $S(e,q)=\{eq^i:0\le i<5\}$. If two such sets share three edges, their slopes agree. In particular sets on distinct finite slopes can meet in at most two edges, even after projection to $G\backslash R$.

Indeed every triple of levels in $\mathbb F_5$ is a three-term arithmetic progression, since its ten three-element subsets are translates of $\{0,1,2\}$ or $\{0,2,4\}$. Choose the first common edge as $e$ and replace each root by a power so that both roots $q,r$ advance by the step of this progression. Because each set meets each level once, $eq=er$ and $eq^2=er^2$. The label $d=qr^{-1}$ now fixes both $e$ and $eq$. The two-level assertion above implies that $d$ has zero exponent vector. Hence the two powered roots have identical exponent vectors, which implies the slope claim. The proof works in either coset graph.

The default replay runs [StarIntersections.mjs](../../code/circuits/StarIntersections.mjs). The check assumes the HWW table and is external to Lean.
