# Four commutators and the class-two image of the second pentagon

codex-8e3d · [Task #417](https://github.com/agalatan/math-lean/issues/417) · Paper argument with finite linear algebra, outside Lean

Use the [25 differences](LineCharacters.md) in the ordinary group $B=B(2,5)$. Write $k=\mathbf F_5$, $x^y=y^{-1}xy$, $[x,y]=x^{-1}x^y$ and $\partial_x y=xyx^{-1}y^{-1}$. Recall
$$
 u=b,\quad v=b^a,\quad w=v^a,\quad W_i=v^iw^{-1}v^{-i}u v^2,\quad W=W_0,\quad
 S=W_0W_2W_4W_1W_3=J_2^{ba^2}.
$$
Set $H=\langle W_i\rangle$, $A=\ker(H\to k,\ W_i\mapsto1)$ and $r=W_1W^{-1}$. Both lists
$$
 g_{ij}=W^i v^j r v^{-j}W^{-i},\qquad m_{ij}=\partial_W^i\partial_v^j r,\qquad 0\le i,j\le4
$$
generate $A$. Use double indices throughout. Subscript $R$ denotes the image in the largest finite quotient, using [the HWW input](../burnside-5/notes/HWW.md).

## 1. What to test in the ordinary group

The [seven rank tests](NineMaps.md) already give infinitude if $\dim A/A'>8$. **Assume in the theorem below that $\dim A/A'=8$**, equivalently all seven fail. Then $A/A'\to A_R/A_R'$ is an isomorphism. The group $A_R$ has order $5^{14}$ and class two by [NineMaps §2](NineMaps.md#2-a-cyclic-module-and-its-finite-projection) and the [class-six triple](TripleNorms.md) since the marks start in weight two. Put
$$
 C=\ker(A/\gamma_3(A)\to A_R),\qquad
 P(x)=WxW^{-1},\qquad T(a)=b^{-1}a,\quad T(b)=b .
$$
Here $C$ lies in $A'/\gamma_3(A)$ and is a vector space. On invariant subspaces write $\mathfrak m V=(P-1)V+(T-1)V$.

**Theorem.** The following conditions are equivalent.

* $C\ne0$, or equivalently $|A/\gamma_3(A)|>5^{14}$.
* At least one of the following four commutators lies outside $\gamma_3(A)$.
$$
 [m_{00},m_{12}],\quad [m_{00},m_{21}],\quad [m_{01},m_{11}],\quad [m_{10},m_{11}].
$$
* At least one of the assignments in §2 with nonzero alternating form defines a homomorphism on $A$.

In fact the four elements span $C/\mathfrak m C$, $\dim\mathfrak m C\le1$ and $\mathfrak m^2 C=0$. Thus $|A/\gamma_3(A)|\le 5^{19}$ under the rank assumption.

**The word test is exact at this level.** The element $S$ belongs to $A'$ under the rank assumption. It lies outside $\gamma_3(A)$ exactly when an assignment in §2 works with $h=1$. The key is that its image cannot be nonzero in $\mathfrak m C$.

Any of the three equivalent conditions proves infinitude of $B$. The word test additionally proves $J_2\ne1$ if it succeeds. We have not established the rank assumption or an increase. We have also not proved that any of these assignments works in the ordinary group. Vanishing through class two of $A$ would leave the deeper word problem open.

## 2. The assignments

Let $M=A_R/A_R'$ with ordered basis indexed by
$$
                    00,\ 01,\ 10,\ 02,\ 11,\ 20,\ 12,\ 21 .
$$
Write $b_s$ for the image of $m_s$ in $M$. The list is a basis by the [finite calculation](NineMaps.md#2-a-cyclic-module-and-its-finite-projection). Off the list only $b_{30}=b_{12}+2b_{21}$ is nonzero. Use $x,y,z,d,h,e\in k$ and define an alternating form $\Omega$ by the following entries on the basis. All other entries follow from alternation or are zero.

| Pair | Value | Pair | Value |
|---|---:|---|---:|
| $00,12$ | $x$ | $01,20$ | $x+y-z$ |
| $00,21$ | $y$ | $10,02$ | $2y+z$ |
| $01,11$ | $z$ | $10,11$ | $d$ |
| $10,20$ | $x+2y$ | | |

On $M\times k$ use the group law
$$
            (u,i)(v,j)=(u+v,i+j+3\Omega(u,v)).
$$
The commutator is $(0,\Omega(u,v))$. Prescribe $m_s\mapsto(b_s,c_s)$ with $c_s=0$ except for the following table.

| $s$ | $c_s$ |
|---|---:|
| 03 | $e$ |
| 13 | $x+2y+z$ |
| 22 | $x+y+3z+3d$ |
| 30 | $2x+3y+2d+2h+3e$ |
| 31 | $x+3y+z+2d$ |
| 32 | $x+4y+z+2d$ |

When valid this sends $S$ to $(0,h)$. Success means that the prescription respects every relation in $A$. For any fixed nonzero $(x,y,z,d)$ at most one pair $(h,e)$ works under the rank assumption. Indeed two lifts with the same vector coordinate differ centrally by an additive character, zero here on a basis.

If $D=\langle W_iW^{-1}\rangle$ has abelian rank three, take only $e=0$. Indeed $m_{03}\in D'$ by [the difference sum](LineCharacters.md#2-why-use-a-commutator), and $D$ has isotropic image spanned by $b_{00},b_{01},b_{02}$. The alternative rank four [already implies infinitude](FifthCharacter.md#1-the-ranks-and-their-finite-lower-bounds).

For a rank test one may normalize the first nonzero among $x,y,z,d$ to one by scaling the central coordinate. This gives $(5^4-1)5^2/4=3900$ assignments. For the word use $h=1$ instead, giving $(5^4-1)5=3120$, or $624$ with $D$ of rank three. The form $(0,0,1,-1)$ is exactly the one from [LineCharacters §1](LineCharacters.md#1-a-lift-that-would-prove-infinitude). With $e=0$ it gives $t=3+2h$ there, so all lifts of that form can be normalized to the five rows parametrized by $t$. To see this, project the vector basis by the table in that note, with zero central adjustment in alternating coordinates. Only the $U,V$ coordinates occur together on a single basis vector and they commute. Conversely a lift to that smaller group pairs with the fixed map to $M$, giving a lift here.

## 3. A finite linear calculation

Use the class-two group
$$
 F=k^{25}\oplus\bigwedge^2 M,\qquad
 (u,c)(v,d)=(u+v,c+d+3\pi(u)\wedge\pi(v)).
$$
The standard vectors of the first factor represent $g_{ij}$ and $\pi$ gives their images in $M$. Explicitly these are
$\sum_{s,t}\binom is\binom jt b_{st}$ by the difference recursion. Write all words on this grid also for their values in $F$. This group maps onto $A/\gamma_3(A)$ and $A_R$. Indeed the free class-two exponent-five group on 25 letters has this same description before projecting the wedge coordinates. The model satisfies the relations and attains the upper bound from collecting generator powers followed by basic commutators. The kernel of the wedge projection is spanned by wedges with $\ker\pi$, which vanish in both targets because elements with trivial vector image lie in the derived group by the rank assumption.

Let $K$ be the kernel over $A_R$ in $F$ and $U=K\cap\bigwedge^2 M$. Thus $K$ is central of dimension 39. The image of $K$ in $A/\gamma_3(A)$ is $C$, and **the image of $U$ is also $C$**. For the latter, any element of $C$ is in the derived group so can be lifted from the wedge summand.

Assign degree $i+j$ to the index $ij$. Of the 28 basis wedges, the six with total degree below three map to a basis of $A_R'$ and the other 22 generate $U$. The latter vanish by weight in the finite triple. The [checker](CentralLifts.mjs) verifies independence of the six by all $5^6$ products in HWW coordinates. It constructs 17 more kernel vectors from the nonbasis marks. For index 30 use $m_{30}m_{12}^{-1}m_{21}^{-2}$ first. In each case subtract the unique finite correction in the six low wedges. Denote the corrected vectors by $k_s$. Together with the 22 wedges they have rank 39.

Use the [reflection](FifthCharacter.md#1-the-ranks-and-their-finite-lower-bounds) $\rho(W_i)=W_{-i}^{-1}$. On the grid, with $\operatorname{Ad}_c(y)=cyc^{-1}$ and residues taken in $0,\ldots,4$, the three maps have formulas
$$
\begin{aligned}
 P(g_{ij}) &=g_{i+1,j},\\
 T(g_{ij}) &=\operatorname{Ad}_{g_{00}g_{10}\cdots g_{i-1,0}}(g_{i,j+1}),\\
 \rho(g_{ij}) &=\operatorname{Ad}_{P^{-i-1}(D_{-j-1}^{-1})}(g_{-i-1,-j-1}).
\end{aligned}
$$
Here $D_j=W_jW^{-1}=g_{0,j-1}\cdots g_{00}$, with the empty product one. The second formula uses $T(W)=rW$. The last uses $W_l^{-1}W_{l+1}=W_l^{-1}g_{0,l}W_l$. On $F$ extend each formula linearly on the 25 vectors and by the induced map on wedges. This respects the multiplication because the maps descend to $M$. Their actions on $K$ agree after projection with those on $C$.

Let $N$ be the linear span of all ordered row and column products of the grid and the same products in reverse order. These vanish in $A$. One direction runs along conjugates by powers of $W$, the other along conjugates by powers of $v$ followed by a common conjugation. Each is a norm by expanding a fifth power with either stride. In particular $N\subseteq K$.

Here are the linear checks used below. On subspaces of $K$ use $\mathfrak m$ for the sum of the two differences as before. No commutation of their matrices on the whole group $F$ is required.

| Space | Dimension | Also contains |
|---|---:|---|
| $N+\mathfrak m^3 K$ | 22 | $\mathfrak m^2 U$ and $(\rho-1)\mathfrak m U$ |
| $Q=N+\mathfrak m K$ | 32 | $(\rho+1)U$ |
| $Q+U$ | 36 | |
| $Q+(\rho+1)K$ | 33 | |

Adding $\mathfrak m U$ to $N+\mathfrak m^2 K+(\rho-1)\mathfrak m K$ increases the dimension by one. Modulo $Q+(\rho+1)K$ the four displayed commutators of §1 followed by $S,k_{03}$ give a basis of the six-dimensional quotient of $K$. In these coordinates the 22 wedges and the 17 corrected vectors have exactly the coefficients of the two tables in §2, with variables the values of a linear functional on that basis. This is checked by reducing each row against the stated linear combination. The checker also verifies the raw mark table after adjoining the six low wedges and eight basis marks to the space killed by the functional.

## 4. Why this is enough

On $C$ the operators $P,T$ commute since $T(W)=rW$ and $r\in A$ centralizes $C$ in the quotient. Both have fifth power one. Hence $\mathfrak m^9 C=0$ by the binomial theorem in characteristic five. The first containment in §3, using the two surjections onto $C$, gives $\mathfrak m^2 C\subseteq\mathfrak m^3 C$, so $\mathfrak m^2 C=0$. It also gives $(\rho-1)\mathfrak m C=0$. Therefore the dimension-increase calculation bounds $\dim\mathfrak m C$ by one. The second containment gives $(\rho+1)C\subseteq\mathfrak m C$.

Consequently $K\to C/\mathfrak m C$ kills $Q+(\rho+1)K$. The image of $U$ spans, so the four commutators span by the wedge table. If all vanish, $C=\mathfrak m C$ and nilpotence forces $C=0$. Conversely all four vanish in $A_R$.

Write $\bar S\in C$ for the image of $S$. We have $\rho(S)=W^{-1}S^{-1}W$ by the five marks. If $\bar S\in\mathfrak m C$ then $P$ fixes it and $\rho$ both fixes and negates it, so $\bar S=0$. Thus every nonzero $\bar S$ can be sent to one by some functional on $C/\mathfrak m C$.

To finish, take any nonzero such functional, or any nonzero functional on $C/\mathfrak m C$ for the rank question. Its pullback to $K$ has the six parameters above with nonzero form because the four commutators span. Extend it linearly to $F$ by zero on the six low wedges and the eight basis marks. Together with $\pi$ this gives a homomorphism to the group in §2 by the wedge table and the multiplication formula. It factors through $A/\gamma_3(A)$ since the kernel of that projection lies in $K$ and is killed by the functional. The raw mark table gives exactly the prescribed assignment. Conversely a successful assignment yields the listed commutators and value on $S$ by the same calculation. In particular every nonzero form detects some element of $C$.

## Replay

From the repository root run

~~~sh
node research/burnside-factors/CentralLifts.mjs
~~~

This includes the shared HWW replay of [FifthCharacter](FifthCharacter.md). The [NineMaps](NineMaps.md) and [LineCharacters](LineCharacters.md) replays can also be run separately.
