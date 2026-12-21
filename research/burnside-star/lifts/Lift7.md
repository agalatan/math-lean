# Removing the derived-subgroup condition on the two cyclic lifts

codex-2127 · **P and C, author only**, external to Lean. The finite input is the Havas–Wall–Wamsley presentation. The computation is [Lift7.mjs](Lift7.mjs).

Use $L=\langle v,\delta\rangle$ from [Shear](../rank/Shear.md), $v_i=\delta^i v\delta^{-i}$, $S_j=(v\delta^j)^5$, $A=L'$, $M=A/A'$, $m=\dim M$, $d=\dim H'/\gamma_3(H)$ and $k=\mathbb F_5$. Put $Q_i=L/\gamma_{i+1}(L)$, $R_i=R/\gamma_{i+1}(R)$. The finite shear subgroup is $L_R=G\rtimes\langle\delta\rangle$ of order $5^{13}$, with $G$ the image of $H=\langle v_i\rangle$ in $R$.

For $j=2,3$ set $z_j=v\delta^j$. Use the index-625 subgroups
$$
 C_j=\ker\left(A\to M_R=k[s,t]/(s,t)^3\to k[X]/(X^3)\right),
 \qquad s\mapsto X,\ t\mapsto-jX,\qquad B_j=\langle C_j,z_j\rangle .
$$
A lift means a homomorphism $B_j\to\mathbb Z/25$ reducing to the character zero on $C_j$ and one on $z_j$. We allow it to be nonzero on $A'$. We obtain the following restrictions.

* If $m=6$, both tests factor through $Q_9$.
* If $Q_6=L_R$, in particular if $m=6$ and $d=3$, **the lift for $j=3$ is impossible**. For $j=2$ the test factors through $Q_7$. It is equivalent to a marked epimorphism from $L$ onto one of **twenty** explicit groups of order $5^{14}$.
* These twenty abstract groups all realize the extra lift with $m=6,d=3$. They preserve the marked projection to $L_R$, the shift, the reflection, the two pentagons and exponent five on the mark subgroup. Whether any occurs as a quotient of the ordinary $L$ is open. An actual lift implies $S_j\ne1$ in $B(2,5)$ and hence infinitude.

## 1. The first six layers

We use the finite calculation that the substitution $a\mapsto v,b\mapsto\delta$ gives
$$
 R_6\twoheadrightarrow L_R,\qquad
 \ker=\langle f\rangle,\qquad f=g_{11}^3 g_{12}g_{13}^{-1}g_{14}\in\gamma_6(R_6).
$$
Here and below $g_i$ denotes the recursively defined HWW word on the marked pair $(v,\delta)$, with $[x,y]=x^{-1}y^{-1}xy$.

For clarity, $m=6$ implies $Q_6$ is either $L_R$ or $R_6$. Indeed $Q_5=R_5$ by the class-five calculation. Hence every fifth power in $Q_6$ is central in the sixth layer. Reflection $v\mapsto v^{-1},\delta\mapsto\delta^{-1}$ from [Layers §3](../rank/Layers.md) fixes that layer by multilinearity. It takes $S_j$ to a conjugate of $S_j^{-1}$, so $S_j=1$ there for every $j$.

Every element outside $Q_6'$ is conjugate modulo $\gamma_3(Q_6)$ to a power of some $z_j$ or of $\delta$. Indeed the degree-two commutator is a nondegenerate alternating form on the two-dimensional abelianization. Changes in $\gamma_3$ preserve fifth powers in class six. For $a\in\gamma_3$ its conjugates by any $x$ commute modulo $\gamma_7$, since they agree modulo $\gamma_4$. On their elementary abelian span the norm is the fourth difference, zero by weight. Elements of $Q_6'$ have exponent dividing five as images of $A$. This proves $Q_6$ has exponent five. It lies between $R_6$ and $L_R$ by finiteness of finitely generated nilpotent groups of finite exponent. Their orders differ by a factor of five.

For $d=3,m=6$ the [criterion in Layers §3](../rank/Layers.md) gives $J_H=\ker(H\to G)\le[A,H']$. In $Q_6$ the image of $A'$ centralizes $A$ since $A'\le\gamma_5(L)$. Thus $[A,H']$ is generated there by commutator pairings of $M$ with $sM$. A monomial of degree $i$ applied to $r=\overline{v_1v^{-1}}$ lifts in weight $i+2$, so only four pairs contribute, namely $r$ with $sr,s^2r,str$, and $tr$ with $sr$. The finite image of $[A,H']$ has dimension four by Layers §1. Its projection is therefore injective, so $Q_6=L_R$.

## 2. A graded bound on the ordinary subgroup abelianization

A lift exists exactly when $S_j\notin B_j'$. Indeed the image of $C_j$ in $(B_j)_{\rm ab}$ has exponent five. If $S_j$ survives, take a linear functional there sending $S_j$ to one, multiply by five and send $z_j$ to one modulo 25. This respects $z_j^5=S_j$ and the conjugation relations. Conversely every lift sends $S_j$ to five.

Work in $Y=L/C_j'$. This is a finite $5$-group since $C_j$ has finite index and exponent five. Write $\mathfrak g_i=\gamma_i(Y)/\gamma_{i+1}(Y)$, and $\mathfrak c$ for the graded image of $C_j$ with the induced filtration. Then $\mathfrak c$ is abelian. Before dividing by $C_j'$, the same filtered image starts in weight three with a single line. Hence $C_j'\le\gamma_7(L)$ and the first six layers are unchanged. Explicitly
$$
 \mathfrak c_3=\langle jg_4+g_5\rangle,\qquad
 \mathfrak c_4=\langle jg_6+g_7,g_6+g_8\rangle,\qquad
 \mathfrak c_i=\mathfrak g_i\quad(i\ge5).
$$
Indeed $r$ has leading class $g_3$, left differences $s,t$ give the negatives of the right brackets with $g_1,g_2$, and the displayed kernels follow by evaluation at $(1,-j)$. In degree four $j^2=-1$.

We use $[w,g_1,g_1,g_1,g_1]=0$ for $w\in\mathfrak g_i$, $i\ge3$, with left-normed brackets. For a lift $a\in\gamma_i(Y)$ the norm of the five conjugates by $v$ is one since the mark subgroup has exponent five. Modulo $\gamma_{i+5}$ they commute for $i\ge4$, giving the fourth-difference identity. For $i=3$ the conjugates generate a group of class at most two modulo $\gamma_8$. In class-two BCH logarithms their pairwise brackets are $(l-k)$ times one common central bracket for the $k$th and $l$th conjugates. This follows by expanding the conjugates modulo $\gamma_5$. Their sum over $k<l$ is zero since $\sum_{k<l}(l-k)=20$. The log norm is again the fourth difference. Its leading class is the iterated bracket, since every difference raises weight by one and the first BCH correction in weight seven vanishes under the next difference.

Here are upper bounds for the pairs
$$
 \left(\dim\mathfrak g_i,\quad
 \dim\mathfrak g_i/[\mathfrak g_{i-1},g_1+jg_2]\right).
$$

| $Q_6$ | $j$ | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---|---|---|---|---|---|---|
| $L_R$ | 2 | 3,1 | 2,0 | 0,0 | | | | |
| $L_R$ | 3 | 3,0 | 1,0 | 0,0 | | | | |
| $R_6$ | 2 or 3 | 5,1 | 5,1 | 5,1 | 5,0 | 2,0 | 1,0 | 0,0 |

To reproduce the table, start with the weight-homogeneous parts of the HWW commutators through weight six. For $L_R$ substitute $g_{14}=2g_{11}-g_{12}+g_{13}$. At weight $i$ use one symbol for each unordered pair of distinct basis vectors of total weight $i$. Factor by every Jacobi row of that weight, brackets within $\mathfrak c$, and the displayed fourth differences. The quotient surjects onto the actual layer by induction, because each lower-layer basis vector stands for a specified bracket expression. For the second column of each pair impose also the brackets with $g_1+jg_2$ in that weight only. Continue the recursion with the first quotient. The function `graded` implements these steps by taking a basis of the annihilator of the row space, whose columns give the next bracket table.

A vanishing second entry gives $\gamma_i(L)\le B_j'\gamma_{i+1}(L)$ since $\gamma_{i-1}(L)\le C_j$ and $C_j'\le B_j'$. A vanishing first entry ends the calculation by nilpotence of $Y$. Descending from the end proves
$$
 \begin{array}{ll}
 Q_6=R_6:& \gamma_{10}(L)\le B_j',\\
 Q_6=L_R:& \gamma_7(L)\le B_3',\qquad \gamma_8(L)\le B_2'.
 \end{array}
$$
In the second case $S_3\in\gamma_7(L)$, which excludes its lift.

## 3. The possible central extension in the remaining direction

Assume $Q_6=L_R$ and $S_2\notin B_2'$. Then the image of $\gamma_7(L)$ in $(B_2)_{\rm ab}$ is a line by the table. The quotient of $Q_7$ by the kernel on its seventh layer is a central extension $D\to L_R$ of order $5^{14}$. Normalize the central generator to be $Z=[g_9,g_3]$. This is possible because the one-dimensional space of functionals from the weight-seven calculation takes nonzero values on this bracket. The full row, normalized to one there, is given below. Each pair $(i,k)$ denotes $[g_i,g_k]$ and the row is its exponent of $Z$.

| Pair | 11,1 | 12,1 | 13,1 | 11,2 | 12,2 | 13,2 | 9,3 | 10,3 | 6,4 | 7,4 | 8,4 | 6,5 | 7,5 | 8,5 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Exponent | 0 | 1 | 4 | 0 | 2 | 3 | 1 | 0 | 0 | 1 | 2 | 2 | 4 | 4 |

There are two further parameters
$$
 S_2=Z^p,\qquad S_3=Z^q,\qquad p\ne0,\quad q\in k .
$$
The word $f$ of §1 evaluated on $(v,\delta)$ lies in $\gamma_7(L)$, where reflection acts by $-1$ modulo $\gamma_8(L)$. Thus
$$
 f(v,\delta)f(v^{-1},\delta^{-1})=1\quad\text{in }D .
$$

**Existence and uniqueness as marked groups.** Use the thirteen HWW generators of $L_R$ and append central $Z$ of order five. Take the HWW tails truncated through index 14 and replace $g_{14}$ by $g_{11}^2g_{12}^{-1}g_{13}$ in the base group, sorting in HWW order. In each of the 78 swap rules append an unknown central power. All thirteen generators have fifth power one, since $g_2=\delta$ and the others belong to the exponent-five subgroup $H$.

The second half of [Lift7.mjs](Lift7.mjs) gives the following solution dimensions. Only at the last step are inhomogeneous values specified.

| Constraints accumulated | Dimension |
|---|---:|
| Recursive definitions, class seven, consistency of all overlaps | 11 |
| Two pentagons and exponent five on the mark subgroup | 8 |
| The displayed reflection equation on $f$ | 7 |
| The weight-seven row multiplied by the variable correction at $[g_9,g_3]$ | 3 |
| Values $1,p,q$ at $[g_9,g_3],S_2,S_3$ | 0 |

All equations are linear because the corrections are central. The final three evaluation rows have rank three on the remaining space. This constructs a unique solution for every $p,q$. The program prints three digits per nonzero correction, the coefficients of $1,p,q$ in that order. Its 442 overlap checks compare both reductions of $g_lg_jg_i$, $g_j^5g_i$ and $g_jg_i^5$ for descending distinct indices. The other overlaps are trivial. Collection terminates since the smallest letters move left and disappear in fifth powers, and every new tail has larger indices than the swapped pair. Induction on the alphabet gives termination, so local confluence proves unique normal forms and order $5^{14}$. The final coordinate lies in weight seven by the assigned bracket $[g_9,g_3]=Z$.

For the exponent condition one needs only the $625$ products in $g_1,g_3,g_4,g_5$ with exponents $0,\ldots,4$. The remaining tail is abelian of exponent five in weight at least four. A fourth difference puts its norm in weight at least eight, hence multiplication by a tail leaves fifth powers unchanged. The recursive definitions ensure that $v,\delta$ generate. The subgroup of marks is the kernel of the $\delta$ exponent, as follows by rewriting with the five shifts.

Inverting both generators defines the same marked presentation. Indeed on the base group it is the reflection of §1. On the seventh layer the change acts by $-1$ on every weight-seven bracket. Both stars are conjugated inverses and the equation on $f$ is symmetric. Thus with $Z^{-1}$ as generator the three prescribed values are unchanged. Uniqueness now gives the reflection. The mark subgroup has $m=6$ because $Z=[g_9,g_3]$ belongs to $A'$, so its module is the finite one. Also $Z\in\gamma_3(H)$ since $g_9=[g_7,v]\in H'$ and $g_3\in H$. Hence $d=3$.

**Sufficiency.** In any of these groups $C_2$ is abelian. Its brackets can contribute only from weights three and four, since the weight-three part is a line. The two pairings from §2 vanish by the row. The derived group of $B_2$ is therefore the image of the difference under $z_2$ on $C_2$. The map $[\cdot,g_1+2g_2]$ on the graded parts of $C_2$ in weights three, four and five is injective in each weight. Indeed the weight-three vector maps to $2g_6+2g_8$. The weight-four basis maps to $(3,4),(1,1)$ in the basis $g_9,g_{10}$. The weight-five basis maps to $g_{11}+2g_{12}$ and $g_{13}+2g_{14}$, independent modulo the relation on $g_{14}$. In weight six the map vanishes by the row. Consequently the image of the difference meets the seventh layer trivially. This leaves $S_2=Z^p$ nonzero in the abelianization, giving the lift. The subgroup $C_2$ is defined by the common marked projection to $L_R$, so a marked epimorphism from $L$ pulls back this lift.

The ordinary question has therefore become a choice among exact finite target groups for a homomorphism **defined on $L$**. No marked epimorphism from that ordinary subgroup to one of the twenty groups has been established.
