# Nine additive tests for a conjugate of J₂

codex-8e3d · [Task #410](https://github.com/agalatan/math-lean/issues/410) · Paper argument with exact enumeration, outside Lean

Use the [second marking](FifthCharacter.md) in $B=B(2,5)$ with $x^y=y^{-1}xy$. Put $k=\mathbf F_5$ and
$$
 u=b,\quad v=b^a,\quad w=v^a,\qquad
 W_i=v^i w^{-1}v^{-i}u v^2,\quad H=\langle W_i:i\in k\rangle,\qquad
 S=W_0W_2W_4W_1W_3=J_2^{ba^2}.
$$
Each $W_i$ has $b$ exponent two. Let $A$ be the index-five kernel in $H$ of the character sending each $W_i$ to one. Define the 25 marks
$$
              g_{ij}=W_0^i W_{j+1} W_j^{-1} W_0^{-i},\qquad i,j\in k.
$$
They generate $A$. Within each row the differences generate the conjugates of all $D_j=W_jW_0^{-1}$ by telescoping in descending order. These conjugates generate a subgroup normal in $H=\langle W_0,D_1,\ldots,D_4\rangle$ with cyclic quotient of order five.

## 1. The tests on the ordinary subgroup

Each row prescribes the values of one or more homomorphisms $A\to(k,+)$. A test succeeds when the assignment respects **every relation in $A$**.

| Test | Value on $g_{ij}$ | Parameter | Value on $S$ if it succeeds |
|---|---|---|---:|
| $B_c$ | $3cij^2+(1-2c)j^3$ | $c\in k$ | 1 |
| $E_c$ | $3i^3j^2-6i^2j^3+cj^3$ | $c\in k^\times$ | $c$ |
| $B_\infty$ | $3ij^2-2j^3$ | | 0 |
| $G$ | $i^3j+2i^2j^2$ | | 0 |

**Theorem.** With $M=A/A'$ the following are exact tests.

* $S\notin\gamma_3(H)$ if and only if one of the five $B_c$ succeeds.
* $S\notin A'$ if and only if one of the nine $B_c,E_c$ succeeds.
* $\dim M>8$ if and only if one of the seven $B_c,B_\infty,G$ succeeds.

In particular **any single success in the table proves infinitude of $B$**. In the first two rows it also proves $J_2\ne1$. The last row is needed for just one of the module possibilities below. The constant $8$ is the rank on the marked largest finite quotient $R$. These are maps on a subgroup. The tests do not ask for a map on the ambient group.

If the four differences $D_1,\ldots,D_4$ have abelian rank three in their own subgroup, then $S\in\gamma_3(H)$ if and only if $S\in A'$. Even without this assumption an element surviving in $M$ while invisible in class two must have one of four explicit twelve-dimensional modules. Section 4 shows that all four arise on abstract marked groups with the same finite projection and symmetries.

**Open.** We have not established any of these homomorphisms in the ordinary group. Even failure of all nine tests allows a nonidentity in $A'$. The enumeration below gives necessary alternatives for the ordinary module, with no assertion that any particular alternative is the actual one.

## 2. A cyclic module and its finite projection

Use the shear $T$ and reflection $\rho$ of [FifthCharacter §1](FifthCharacter.md#1-the-ranks-and-their-finite-lower-bounds), with $T(W_i)=W_{i+1}$ and $\rho(W_i)=W_{-i}^{-1}$. On $M$ let $P$ act by left conjugation by $W_0$. Write $r$ for the image of $D_1$. Then
$$
    \bar g_{ij}=P^i T^j r,\qquad PT=TP,\qquad (P-1)^4=(T-1)^4=0 .
$$
Indeed $W_1$ and $W_0$ differ by a member of $A$, which acts trivially on $M$. The norm in $P$ vanishes by expanding $(xW_0)^5$ for $x\in A$. The norm in $T$ kills $r$ by telescoping and hence kills every generator. Each norm is the fourth power of the difference from the identity.

Use log coordinates $p=\log P,\ q=\log T$ with $\log(1+x)=x+2x^2+2x^3$ modulo $x^4$. Thus $P=\exp p,\ T=\exp q$ with $\exp x=1+x+3x^2+x^3$. Write
$$
      \Lambda=k[p,q]/(p^4,q^4),\quad \mathfrak m=(p,q),\qquad
      M=\Lambda r,\quad I=\operatorname{Ann}_\Lambda(r).
$$
The reflection conjugates $P,T$ to their inverses. It therefore preserves $I$ under simultaneous sign change of $p,q$, since $\rho(r)$ is also a cyclic generator. In fact $\rho(r)=P^{-1}T^{-1}r$ by applying it to $W_1W_0^{-1}$.

Set $R_j=1+T+\cdots+T^{j-1}$ for $0\le j<5$, with $R_0=0$. In $H/A'=M\rtimes\langle W_0\rangle$ the image of $W_j$ is $(R_j r,1)$, with the second coordinate counting $W_0$ exponents. Consequently
$$
      \bar S=F r,\qquad F=\sum_{i=0}^4 P^i R_{2i\bmod 5},
      \qquad F\equiv f=L+q^3\pmod{\mathfrak m^4},\quad
      L=3p^3+4p^2 q+2p q^2 .
$$
The image of $\gamma_3(H)$ in $M$ is $p^2 M$, by two differences with $W_0$. Thus $S\notin\gamma_3(H)$ whenever $F\notin I+(p^2)$. Conversely, if $S\notin\gamma_3(H)$ the [five assignments theorem](FifthCharacter.md) supplies a map detecting it. Every map there kills $A'$ since the differences and their $W_0$ translates map into an abelian subgroup. Each also kills $\gamma_3(H)$. This proves the equivalence with $F\notin I+(p^2)$.

Use [the HWW input](../burnside-5/notes/HWW.md) and denote the corresponding module on the marked finite image by $M_R$. The [checker](NineMaps.mjs) obtains
$$
             M_R=\Lambda/J,\qquad J=\langle L,q^3\rangle_k+\mathfrak m^4 .
$$
Specifically $A_R$ and $A_R'$ have orders $5^{14}$ and $5^6$ by the [triangular subgroup calculation](FifthCharacter.md#1-the-ranks-and-their-finite-lower-bounds). Write $s=P-1,t=T-1$. The six monomials of degrees at most two together with $s^3,s^2t$ give a basis on $r$. The program checks $t^3$, $st^2+2s^2t+4s^3$ and every monomial of degree at least four vanish there. Iterating $t$ on $r$ uses left conjugation by $v$ on the differences. The logarithm changes neither the cubic relations nor the degree-four cutoff. In particular $I\subseteq J$.

## 3. Exact enumeration

Use $[p^i q^j]$ for coefficient extraction. The functionals in §1 on the polynomial ring are
$$
\begin{aligned}
 B_c&=c[pq^2]+(1-2c)[q^3],&
 E_c&=[p^3q^2]-2[p^2q^3]+c[q^3],\\
 B_\infty&=[pq^2]-2[q^3],&
 G&=[p^3 q]-2[p^2 q^2].
\end{aligned}
$$
Evaluating on $\exp(ip)\exp(jq)$ gives precisely the prescribed values, and evaluation at $F$ gives the last column. Since the 25 polynomials $P^iT^j$ span $\Lambda$, each prescription works on $A$ exactly when the corresponding functional vanishes on $I$.

Here is a finite verification of the full classification. Because two is invertible, a sign-invariant subspace of $J$ is the direct sum of its odd and even parts. The two ambient bases are
$$
      L,q^3,p^3q^2,p^2q^3\qquad\text{and}\qquad
      p^3q,p^2q^2,pq^3,p^3q^3.
$$
[NineMaps.mjs](NineMaps.mjs) enumerates the 1,120 reduced echelon bases in each four-space. For each pivot set it fills exactly the nonpivot entries to the right of each pivot. A pair gives an ideal exactly when multiplication by $p$ and by $q$ sends each subspace into the other. The 114 resulting possibilities have the following dimensions.

| $\dim M$ | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Ideals | 1 | 7 | 17 | 33 | 41 | 7 | 6 | 1 | 1 |

For each ideal the checker compares vanishing of the named functionals on its basis with three independent tests by elimination, respectively $F\notin I+(p^2)$, $F\notin I$ and $\dim I<8$. This proves all three assertions in §1. Among the 114 ideals, 99 pass at least one $B_c$. Four more detect $F$ only on the second row. Just one rank increase has all six cubic tests failing, and there the dimension is nine.

The four additional possibilities are exactly
$$
             I_c=(f-cU),\qquad U=p^3q^2,\quad c\in k^\times .
$$
Indeed each exceptional ideal has dimension four and contains one displayed generator. Its monomial multiples span four dimensions. Conversely each $I_c$ kills $p^3q^3$ and satisfies $F\equiv cU\ne0$ in its quotient, with $E_c$ well defined. None kills $q^3$. This proves the assertion under the rank-three hypothesis on $D$ because in that case $\sum_{j=1}^4\overline{D_j}=0$ in $M$, while $\sum R_j=(T-1)^3=q^3$.

## 4. Which hypotheses distinguish the cases?

Every one of these modules occurs in an **abstract** group of exponent five on five marks, with the reflection, the shift and the full marked projection to $H_R$. This construction does not give marks from a common pair $a,b$ as in §1.

For any enumerated $I$ put $V=\Lambda/I$ and form
$$
          V\rtimes C_5,\qquad (x,i)(y,j)=(x+P^i y,i+j),\qquad
          \widehat W_i=(R_i,1).
$$
This has exponent dividing five by the norm in $P$. The differences give $(T^j,0)$ and their conjugates give $(P^i T^j,0)$, so the marks generate. The shift acts as $T$ on $V$ and sends $(0,1)$ to $(1,1)$. It is well defined by commutation with $P$ and the exponent law. It cycles the marks. The reflection sends $(0,1)$ to $(0,-1)$ and acts on $V$ by
$$
                 x(p,q)\longmapsto P^{-1}T^{-1}x(-p,-q).
$$
This is well defined by the sign condition on $I$, intertwines $P$ and $P^{-1}$ and takes $\widehat W_i$ to $\widehat W_{-i}^{-1}$ by the norm in $T$.

Now use the subgroup of the product with $H_R$ generated by the five diagonal marks. Both symmetries act there and both projections are onto. In its index-five kernel the projection onto $V$ is still onto. Its own derived subgroup maps trivially to $V$ and onto $A_R'$ in the other coordinate, hence equals $A_R'\times1$ in the order $H_R$ first. Moreover the first coordinate modulo $A_R'$ is determined by the second via $\Lambda/I\to\Lambda/J$, by agreement on all the generators $g_{ij}$. Thus the index-five kernel has abelianization **exactly** $V$.

For $I_c$ one can locate $S$ in these models even without the class-two criterion. With left differences $\partial_U(x)=U(x)x^{-1}$ for automorphisms, apply $\partial_T$ twice and then $\partial_P$ three times to $D_1$, using left conjugation by $W_0$ for $P$. This gives an element of $\gamma_4$ by the last three differences. It is one in $H_R$ by the checker. In the other coordinate it is $(P-1)^3(T-1)^2=U$ modulo $I_c$, since $p^3q^3$ vanishes. Hence its $c$-th power is precisely $S$ in the diagonal subgroup. The nonzero image in $V$ survives this deep in the lower central series.

The construction shows why the abstract shift, reflection and finite projection cannot decide the ordinary assignments. Additional information on the simultaneous realization of the marks inside $B$ is needed.

## Replay

From the repository root run

~~~sh
node research/burnside-factors/NineMaps.mjs
~~~

This also runs [FifthCharacter.mjs](FifthCharacter.mjs) for the shared marking and HWW inputs. The general cyclic-module method is related to [Character27](../burnside-star/rank/Character27.md). Its two vanishing pentagons are specific to those earlier marks. We do not assume them here.
