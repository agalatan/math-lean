# Normal generators over the seventh layer

codex-2127 · [Task #553](https://github.com/agalatan/math-lean/issues/553) · Paper proof and [exact computations](SeventhRanks.mjs), outside Lean. The engel_audit subagent found the short norm proof in §2 and the ranktwo subagent contributed the orbit and residual arguments in §5.

Write $B=B(2,5)$ with generators $a,b$, $K$ for its finite residual, $L_i=\gamma_i(B)/\gamma_{i+1}(B)$ and $U(V)$ for the inverse image of $V\le L_7$ in $\gamma_7(B)$. Count generators **as a normal subgroup of $B$**. For 960 of the 1,120 subspaces we obtain the minimum
$$
                 r(V)=\dim V+4-\dim[V,L_1].
$$
In particular all six fully invariant planes of [S63–64](../burnside-5/notes/EDGELAW.md) attain it, with respective minima **3, 2, 2, 5, 2, 2**. The first-edge subgroup needs only two. These generators differ from [the three Engel commutators](FixedActor.md#5-three-normal-generators-on-independent-letters). We do not decide if the first two of those suffice.

For the other 160 planes the minimum is two or three. If even one requires three, **every** element with a matrix of rank two in degree seven can be killed while retaining simultaneous maps from $K$ onto arbitrarily many infinite perfect groups (§5). We have no example requiring three among those planes.

## 1. Passing from the graded bound to ordinary generators

Use $x^g=g^{-1}xg$, $[x,g]=x^{-1}x^g$. Every $B/\gamma_i(B)$ is finite since it is finitely generated nilpotent of finite exponent. Thus $K$ lies in every term, and all graded calculations can use $R=B/K$, with the Havas–Wall–Wamsley coordinates of S63–64. Slots 15–18 and 19–22 give $L_7,L_8$ respectively, over $\mathbf F_5$.

Put $U=U(V)$. We have $\gamma_9\le[U,B]\le\gamma_8$ with image $[V,L_1]$ in $L_8$. Thus $U/[U,B]$ is elementary abelian of dimension $r(V)$ and every normal generating set has at least that size.

Suppose $N$ is the ambient normal closure of lifts of a basis of this space. Then $U=N[U,B]$. In any finite quotient killing $N$, the image of $U$ is its own commutator with the ambient group, so is trivial by nilpotence. In particular $NK=U$. **If killing the lifts forces finiteness, then $N=U$.** Otherwise we need at most one more generator. We can adjoin $E_6(b,a)$ where $E_0(x,y)=x$ and $E_{n+1}(x,y)=[E_n(x,y),y]$. This lies in $K$ and killing it forces finiteness by [Engel descent and the six-Engel criterion](../burnside-5/Burnside5/Core/EngelCriterion.lean).

It therefore suffices to find one word in $U$ with nonzero image in $U/[U,B]$ whose vanishing forces finiteness. Complete its image to a basis and lift the remaining vectors arbitrarily.

## 2. Three rows of conjugates

For marks $X,Y$ in any group of exponent dividing five use local letters `abcde` for $X_i=X^{Y^i}$ in index order starting at zero, with capitals for inverses. A shift adds to the indices modulo five. Write $T_j(s)$ for the evaluation of a row $s$ at $X=a,\ Y=a^b a^j$. Finiteness of $\langle X,Y\rangle=\langle a,a^b\rangle$ implies finiteness of $\langle a,b\rangle$ by [adjacency](../burnside-5/Burnside5/Core/Single.lean). This works in every marked quotient.

Each of the following rows, if trivial, forces $\langle X,Y\rangle$ finite. Put $u=$ `Ab` $=[X,Y]$ and $v,w,z$ its first three shifts.

* `AbAbEc` equals $u^2 z^{-1} w^{-1}$. Thus $u^2=wz$, so $u$ commutes with the product of its second and third shifts. Apply [weighted_finite](../burnside-5/Burnside5/Core/Weighted.lean) with indices $2,3$ and both weights one to get $\langle u,Y\rangle$ finite, then Engel descent.
* `AbCaBc` equals $uv^{-1}u^{-1}v$. The adjacent pair $u,v$ commutes. Again use adjacency and Engel descent.
* `aeeDDeCE` and `AABadAee` are equivalent as relations. Invert the former, rotate left five places, then shift by one to get the latter, denoted $D$.

Here is a derivation for $D=1$. Write $N(l,d)$ for the ordered product of the five shifts of a letter $l$ by $0,d,2d,3d,4d$. It equals $(lY^{-d})^5Y^{5d}=1$. Write $\rho_i$ for left rotation by $i$ places. Shifting $D$ by one and rotating left once gives `BCbeBaaB`. Thus both rows below are trivial.

| Row | Expression | Freely reduced |
|---|---|---|
| $R_0$ | $N(B,1)^{-1}$ followed by `BCbeBaaB` | `aedbeBaaB` |
| $S_0$ | $N(C,2)^{-1}N(C,4)$ | `adbeBAED` |

The product $\rho_3(R_0^{-1})^{-1}\rho_3(S_0^{-1})$ reduces to `aaBaeAdea`. Rotating left eight places gives the free reduction of $a^5 U_0$ for $U_0=$ `AABaeAde`. Hence $U_0=1$. Finally
$$
               U_0^{-1}D= e^{-1}[a^{-1}e,e^{-1}d]^{-1}e
$$
by free reduction. The two entries are adjacent conjugates under $Y^{-1}$, the first being $[X,Y^{-1}]$. Apply adjacency and Engel descent once more.

## 3. Optimal lists on the invariant planes

For $n=a^b$ put
$$
 W=[[a,a^n],n],\qquad
 F=a n^{-1}a^{-1}n^{-1}a^{-1}n a^{-1}n a n a n^{-1}.
$$
Each forces finiteness when killed by [S59–60](../burnside-5/notes/ALTERNATING.md). Write $P_\lambda$ for the span of the rows of $WF^\lambda$ and its swap at degree seven, taking $F$ at infinity. In each line take the displayed word, its swap and any lifts in $\gamma_8$ of the indicated coordinate vectors. The first two words have no earlier coordinates. Their rows span $P_\lambda$. The extra vectors complete their four brackets with $a,b$ to a spanning set of $L_8$. Thus §1 applies.

| $\lambda$ | Word | Rows including swap | Bracket rank | Extra slots | Minimum |
|---|---|---|---:|---|---:|
| 0 | $W$ | 4400, 0031 | 3 | 20 | 3 |
| 1 | $T_0(\mathtt{aeeDDeCE})$ | 4200, 0003 | 4 | – | 2 |
| 2 | $T_4(\mathtt{AbAbEc})$ | 1400, 0041 | 4 | – | 2 |
| 3 | $T_1(\mathtt{AbAbEc})$ | 0300, 0022 | 1 | 19, 20, 22 | 5 |
| 4 | $T_4(\mathtt{AABadAee})$ | 3000, 0040 | 4 | – | 2 |
| $\infty$ | $F$ | 2400, 0021 | 4 | – | 2 |

**A bounded optimality check.** In the fixed alphabet $x=a,y=a^b$ the slope-one word is `xyxxyXXYxyyXYYXY`. Among cyclically reduced alternating spellings in $C_5*C_5$ starting with an $x$-syllable, reaching a nonzero row of $P_1$ with all earlier coordinates zero takes at least 12 syllables, 16 signed letters and 28 expanded letters. This word attains all three. We count a power $i=1,\ldots,4$ at cost $\min(i,5-i)$ and expand each $y^i$ as $b^{-1}a^i b$. These are spelling bounds in this alphabet only.

For $2k$ syllables with signed length $l$ the expanded length is $l+2k$. Write the word as $t u^{-1}$ with halves of $k$ syllables starting in $x,y$ respectively. Slots 1–14 of $t,u$ must agree. Join on those slots and test the layer on the product. Use all halves for $k\le6$. For $k=7,8$ cap each half at $\max(16-k,28-3k)$ since the other costs at least $k$. Larger $k$ exceeds all three thresholds. The replay counts 48 spellings at expanded length 28 and 104 at signed length 16, before taking any symmetry quotient.

## 4. All subspaces and eight remaining orbits

Take $E=\mathbf F_5^2$. Identify $L_7=E\oplus E$ using the two bases
$$
      P_0:\ (4400,0024),\qquad P_3:\ (0100,0011).
$$
Each uses the **negative** of the swapped row as second vector. By S63 a change of marks with abelianization $A$ acts as $(\det A)^3 A$ on each column. Every invertible $A$ lifts to an automorphism by elementary changes of generators and powering by units. The six planes are exactly the pairs of columns in a fixed ratio, including zero first column. Their union consists of the matrices of rank at most one.

If $V$ meets one of these planes nontrivially, move its §3 word into $V$ at degree seven by an automorphism, using transitivity on lines in that plane. Otherwise we may still use the second row of §2. Evaluate $T_0(\mathtt{AbCaBc})$ at $(a,b),(b,a)$ and $(a^i b,a)$ for $1\le i\le4$. Each pair generates $B$ and the six words belong to $\gamma_8$ with respective rows
$$
               3000,\quad 0001,\quad 2241,\quad 3431,\quad 3121,\quad 2311.
$$
Any row outside $[V,L_1]$ works by §1. Enumeration by unique reduced row echelon bases gives the disjoint counts below.

| $\dim V$ | Meets a plane nontrivially | Uses degree eight instead | Left |
|---:|---:|---:|---:|
| 0 | 0 | 1 | 0 |
| 1 | 36 | 120 | 0 |
| 2 | 606 | 40 | 160 |
| 3 | 156 | 0 | 0 |
| 4 | 1 | 0 | 0 |

A plane disjoint off zero from all six is the graph $(v,Tv)$ of an endomorphism of $E$ with no eigenvalue over $\mathbf F_5$. Its bracket rank is four exactly when $\operatorname{tr} T\ne0$. Indeed bracketing the four basis vectors above with $a,b$ in turn gives
$$
             4000,0240,0240,0002\qquad\text{and}\qquad
             0000,0440,0110,0000 .
$$
The first map on $E\otimes E$ has rank three with kernel spanned by $e_1\otimes e_2-e_2\otimes e_1$. The second has a complementary image, and after applying $T$ in the first factor it sends that kernel generator to $(\operatorname{tr} T)\cdot 0440$. All 160 remaining planes have full bracket rank. The action on $T$ is conjugation. There are four nonzero traces and two nonsquare discriminants, giving eight irreducible companion matrices up to similarity, each with centralizer of order $25-1$ (the units in the field generated by $T$) and orbit of size $480/24=20$.

The automorphism action is transitive on **all** invertible matrices in $L_7$. Indeed $A\mapsto(\det A)^3 A$ is onto, since on determinants it raises to the seventh power, invertible on $\mathbf F_5^\times$, and on determinant one it is the identity. Thus finding even one word with matrix rank two whose vanishing forces finiteness would settle all 160 minima at once.

## 5. What a third generator would force

Suppose one of the 160 needs three. Fix **any** $x\in\gamma_7$ with invertible matrix in $L_7$. Move the exceptional plane by §4 to a plane $V$ containing its row. Choose any $y$ lifting a complementary row in $V$. Put $U=U(V)$ and $f=E_6(b,a)$. By §1 and full bracket rank, for every $k\in K$
$$
           N(k)=\langle x,yk\rangle^B,\qquad
           N(k)K=U,\qquad B/N(k)\text{ is infinite}.
$$
Here the superscript means ambient normal closure. Finiteness would give two generators.

**Independent quotients.** Use the [polarized recurrence (3)](PolarizedEngel.md#2-a-recurrence-allowing-at-most-one-finite-pair) with $J=a,e=y,f=E_6(b,a)$ and set $N_i=N(f^{g_i})$. In every infinite marked quotient, $a$ and $f$ generate an infinite group by Engel descent. Therefore at most one $y f^{g_i}$ can vanish, by that recurrence with arbitrary inputs. Thus $B/N_i N_j$ is finite and $N_iN_j=U$ for $i\ne j$.

Each $U/N_i$ is the image of $K$, hence the finite residual of $B/N_i$, infinite and perfect by [Sections §1](Sections.md#1-subnormal-subgroups). For every finite list of distinct indices $U$ surjects on the product of these quotients. Indeed to reach any single factor with all others trivial, take the iterated commutator of the other kernels inside $U$. This lies in their intersection and still maps onto the chosen perfect factor. The one-factor case is immediate. The derived subgroup of $U$ lies in $K$ since $\gamma_7(R)$ is abelian, so $K$ also surjects on each finite product. These are simultaneous quotients after killing $x$.

**A nonmaximal limit.** Even compactness of the maximal normal subgroups of a single residual below would rule out a third generator. Work in $G=B/\langle x\rangle^B$, writing $H$ for the image of $K$. It is finitely generated, perfect and of finite index. Use $y,f$ also for their images. Every proper normal subgroup of $H$ lies in a maximal proper normal subgroup by finite generation. Each such maximal subgroup $M$ is normal in $G$. Indeed by [Sections §1](Sections.md#1-subnormal-subgroups) applied to $M$, $M'$ is normal in $G$ and $[H,M]\le M'$. Thus $M/M'=Z(H/M')$ because $H/M$ is nonabelian simple. This proves normality.

Partition the maximal proper normal subgroups into
$$
      A=\{M:[y,H]\le M\},\qquad D=\{M:[y,H]\not\le M\}.
$$
Write $I_A,I_D$ for their respective intersections, with empty intersection $H$. For every $k\in H$ some $M$ contains $[yk,H]$, since killing $yk$ leaves a nontrivial image of $H$. In contrast $[f,H]$ lies in no such $M$ since killing $f$ gives a finite quotient. Indeed if $f$ centralizes $H/M$, its whole normal closure does too. That closure contains $H$, impossible.

If $I_A I_D=H$, choose $k\in I_D$ equal to $f$ modulo $I_A$. Then $[yk,H]$ lies in no $M$ of either type, a contradiction. So take a maximal $M_0$ containing $I_A I_D$. It belongs to $A$. Every finite list of elements outside $M_0$ survives simultaneously modulo some $M\in D$. Otherwise the iterated commutator of their normal closures in $H$ would lie in $I_D\le M_0$, although it maps onto the nonabelian simple group $H/M_0$. Exhaust $H\setminus M_0$ by finite lists and pass to a subsequence converging pointwise on the countable $H$. Its limit $L$ is normal in $H$ and lies in $M_0$. The condition $[y,H]\le M$ is tested on finitely many generators, so it still fails for $L$. Hence $L<M_0$ is a proper nonmaximal limit of maximal normal subgroups.

## 6. A uniform obstruction to getting such a word by substitution

The following computation and proof grew out of the fixed_residual and engel_audit subagents' analysis. **If a substitution has singular abelianization and carries any word of $\gamma_3(B)$ into $\gamma_7(B)$, its row has matrix rank at most one.** There is no length bound. Moreover every word on the adjacent pair $a,a^b$ that lands in $\gamma_7$ has the same restriction.

Work throughout in $R/\gamma_8(R)$ with coordinate generators $g_i$ and put $H$ equal to the subgroup on the two substituted marks. It suffices to control $\gamma_3(H)\cap L_7$. If both marks are in $\gamma_2$, their commutator is in $\gamma_5$ since $L_2$ is cyclic. Thus $\gamma_3(H)\le [L_5,L_2]\le P_2$, where brackets in the last expression mean graded brackets.

Otherwise normalize the marks to $a,v$ with $v\in\gamma_2$. Indeed an element nonzero in the abelianization extends to a generating pair in the finite 5-group by Frattini, and such a marking gives an automorphism by relative freeness and finiteness. Remove the first coordinate of the second mark by multiplication inside $H$. These changes preserve the rank test. Put
$$
          c=[v,a],\quad d=[c,a],\quad e=[c,v],\quad f_0=[d,a].
$$

* If $v$ starts at slot 3, power it to have entry one there. Set $Z=\langle g_{11},g_{15},g_{16}\rangle$. It commutes with $a,v$ since $[g_{11},a]=1$ here and weights six and two commute. The pivots of $c,d,e$ are respectively $4,6,9$, and $f_0,[d,v],[e,a],[e,v]$ lie in $Z$. The replay checks all $5^5$ choices for slots 4–8. Changing $v$ modulo $\gamma_5$ leaves these tests unchanged by commutator weights. In $HZ/Z$ the images of $d,e$ are central and $c$ is central modulo them. Thus elements collect in the order $a,v,c,d,e$ followed by $Z$. Distinct pivots before slot 11 force all five exponents to vanish for any element of $L_7$. The remaining row has form $(*,*,0,0)$ and has rank at most one. This controls even $H\cap L_7$ and includes the adjacent pair, since $a^{-1}a^b$ starts at slot 3.
* If $v\in\gamma_3$, then $\gamma_3(H)$ is generated by $d,e,f_0,[f_0,a]$ by weights. Indeed $c$ has weight at least four, $d$ at least five and $e$ at least seven. The displayed subgroup is normal and factoring it out makes $c$ central. If slot 5 of $v$ is nonzero, $d$ has pivot 9 and $f_0$ is a nonzero power of $g_{11}$ modulo $\gamma_7$. Hence $[f_0,a]=1$ and only $e$ can contribute to the intersection. Its row is in $[L_4,L_3]\le P_\infty$. The pivot and power tests only require $v$ modulo $\gamma_5$.
* If $v\in\gamma_3$ and slot 5 is zero, the weight-three part is a multiple of $g_4$, so $c$ in weight four is the same multiple of $g_6$. The bracket $[g_6,g_4]$ has zero row, hence $e=1$ here. The replay checks that $d,f_0$ have zero slots 17,18 and $[f_0,a]=1$ on all $5^6$ choices in slots $4,6,7,8,9,10$. Changes by $\gamma_6$ cannot affect $d$. These coordinates add on $\gamma_5$ by weights. This again leaves only $(*,*,0,0)$.

The restriction to $\gamma_3$ in the general statement matters. With marks $a,g_{12}g_{14}$ the commutator in reverse order gives $1001$, an invertible matrix. Its vanishing has no established finiteness implication here.

## 7. Replay and scope

Run `node research/burnside-factors/SeventhRanks.mjs` from the repository root. It checks the free reductions in §2, reinserts conjugates of fifth powers for the short spelling in §3, and uses the [HWW collector](../burnside-pentagon/collect.mjs) for graded claims, the spelling search and the finite tables. The ordinary deductions in §§1–6 are on paper. Neither infinitude of $B$ nor the value of the second pentagon is decided.
