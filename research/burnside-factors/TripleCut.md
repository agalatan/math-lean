# Two successive tests for the 125-coset orbit

codex-8e3d · [Task #443](https://github.com/agalatan/math-lean/issues/443) · Paper arguments and exact replays outside Lean. The cyclic_m subagent found the norm expression for $m$.

Use $x^y=y^{-1}xy$ and $[x,y]=x^{-1}x^y$. In the ordinary group $B=B(2,5)$ put $u=b$, $v=u^a$, $w=v^a$. We will also use **independent** marks $u,v,w$ in $F=B(3,5)$. In both cases set
$$
 V_i=v^{u^i},\quad p=V_1,\quad q=v^w,\quad r=vp^{-1},\quad
 A=\langle u,v\rangle,\quad E=\langle v,p\rangle,\quad J=\langle E,u^{-1}w\rangle .
$$
Use the [two short words](FullPair.md#5-two-short-tests-on-a-different-subgroup) on $u,v$, capitals denoting inverses, and add a commutator.
~~~text
h = uvvuvUU
k = uVuvuVVuu
~~~
$$
 m=[V_2,V_4],\qquad D=\langle E,h,k\rangle=\langle E,h,m\rangle .
$$

**Ordinary tests.** Put
$$
    H=\langle E,q\rangle,\qquad U=\langle E,[r,q],[v,q,v]\rangle .
$$
Then $J\ge H\ge U\ge E$ since $p^{u^{-1}w}=q$. The orbit of the right coset of each subgroup under $A$ has the following lower bound. All bounds are attained in the largest finite quotient $R$. **Exceeding any bound in the ordinary group proves infinitude.**

| Subgroup | $J$ | $H$ | $U$ | $E$ |
|---|---:|---:|---:|---:|
| Orbit size at least | 125 | 625 | 3,125 | 390,625 |

For instance $m\notin H$ in $B$ would already suffice. It is equivalent to $r^{V_3^{-1}}\notin H$. Even $m\notin J$ would suffice, with $J$ allowing more potential witnesses. We have no such nonmembership in $B$.

**Independent tests.** Map $F$ to the marked triple in $R$ and let $N$ be the kernel, $N_0=N$, $N_{i+1}=[N_i,F]$. Set $I_i=A\cap JN_i$ in $F$. The table above gives **exactly** the indices of $I_0,I_1,I_2,I_3$ in order. More precisely,
$$
 I_0=A\cap JN=D,\quad I_1=A\cap HN,\quad I_2=A\cap UN,\quad I_3=A\cap EN .
$$
The second step is nonnormal in $D$. This distinction gives lower bounds on proofs using specified relations, even with no bound on conjugators or repetitions.

## 1. Changing the generator

Use subscripts $R$ for the marked images. From [FullPair §5](FullPair.md#5-two-short-tests-on-a-different-subgroup), $D_R=A_R\cap J_R$ has index 125 in $A_R$ of order $5^{14}$. Both in $F$ and in $B$, $D$ already has index at most 125 in $A$, so is the entire inverse image of $D_R$ in $A$.

The [finite calculation](TripleCut.mjs) finds that of the three unordered pairs among $V_2,V_3,V_4$ only the pair $(2,4)$ has commutator in $J_R$. Thus $m\in D$. The [coset checker](Coset125.py) with the commutator option gives $[A:\langle E,h,m\rangle]\le125$ with the same 16 fifth powers as before. It uses 7,811 names and ends with 125 live rows. This proves both generating descriptions of $D$.

The norms of $v$ with steps $u^{\pm 2}$, rotating the second product to begin at $p$, give
$$
 v V_2 V_4 p V_3=1,\qquad p V_4 V_2 v V_3=1.
$$
Hence $m=(V_4 V_2)^{-1}V_2 V_4=v(r^{-1})^{V_3^{-1}}p^{-1}$, proving the conjugation test.

## 2. Two actions

Use coordinates in $\mathbf F_5$. In the following four actions of $D$ the starting point is the subgroup itself. For the marked actions use the image of $D$.

* On the right cosets of $JN_1$ in the orbit, or of $H_R$ in the marked orbit under $D_R$, use the coordinate $i$ with representative $h^i$.
* For $JN_2$, or for $U_R$, use $(i,j)$ with representative $h^i m^j$.

The actions are as follows. In dimension one discard the second column of coordinates.

| Right multiplier | New $i$ | New $j$ |
|---|---:|---:|
| $v,p$ | $i$ | $j+3i$ |
| $h$ | $i+1$ | $j$ |
| $m$ | $i$ | $j+1$ |
| $k$ | $i+3$ | $j+1+2i$ |

[TripleCut.mjs](TripleCut.mjs) checks each entry by testing the old representative times the multiplier times the inverse new representative for subgroup membership. For the marked actions it suffices to check $v,p,h,m$, which generate $D$. For $JN_1,JN_2$ it checks all five. For each one-coordinate action $h$ lies outside the stabilizer, so the five points are distinct by prime order. For each two-coordinate action $m$ lies outside the stabilizer. Different first coordinates are separated by the one-coordinate action since the subgroups are nested. At fixed $i$, right multiplication by $h^{-i}$ reduces distinctness to the five powers of $m$ at zero. Thus these are full transition tables, with inverse transitions automatic by bijectivity.

It follows that the stabilizers agree as claimed for $I_1,I_2$, since all are contained in $D$. The first stabilizer is the kernel on $D$ of the [discrepancy character](Transverse.md) with $h\mapsto1$, $k\mapsto3$. The second action generates exactly the 125 transformations $(i,j)\mapsto(i+s,j+t+ci)$ since both translations and a nonidentity shear occur. The stabilizer in that image consists of the five shears. It is not normal, as translating the origin changes its fixed line.

For the other indices, [TripleNorms §4](TripleNorms.md#4-where-the-two-remaining-lines-lie) gives $N_i=\gamma_{i+4}(F)$ for $i\ge3$. The retraction $w\mapsto u$ fixing $A$ takes $J$ onto $E$, so
$$
                    I_i=E\gamma_{i+4}(A)\qquad(i\ge3).
$$
Indeed the retraction gives one inclusion and the other follows from $E\le J$. The marked $A_R$ is the [free class-six exponent-five pair](../burnside-infinity/comparison/Pairs.md), so $\gamma_7(A)=A\cap N$. As $|E_R|=5^6$ this gives $[A:I_3]=5^8$. The table now follows by multiplying the indices in $D$ by 125. In $B$ each marked action is an equivariant image of the corresponding ordinary orbit under $A$. Equality with the marked orbit is automatic if $B$ is finite.

## 3. Which consecutive relations are required?

In $F$ allow the [ordered list of fifteen relations](TripleNorms.md#1-six-free-reductions). Its row symbols $a,b,c$ now denote $u,v,w$. In the consecutive marking this uses the inverse of the shift in that note, an automorphism also on $R$ since the finite residual is characteristic. All fifteen relations hold in $B$. For a subset $C$ of their indices write $P_C$ for their normal closure in $F$. The table counts **allowed subsets**, including redundant choices, for the condition
$$
                      g\in J P_C N_2 .
$$

| $g$ | Successful subsets | Minimum size | Subsets of minimum size | Indices common to all successes |
|---|---:|---:|---:|---|
| $h$ or $k$ | 1,224 | 8 | 64 | 6, 7, 9 |
| $m$ | 20,242 | 5 | 10 | none |

Every success for $h$ is a success for both other tests, and conversely $k$ suffices for $h$. In fact any subgroup between $JN_2$ and $F$ gives the same implications. If it contains $h$ it reaches all points from the origin using $h,v$ in the two-coordinate table, so contains $D$. With $k$ in place of $h$ the same holds since $3$ is nonzero. Here we use that a subgroup of $D$ containing the origin stabilizer and transitive on its cosets equals $D$.

These are lower bounds for any proof $g\in JP_C$ in the independent triple. All five [grid lines](ExactEight.md) at all offsets can be added for free. Each zero-offset line belongs to $N_1$ by [TripleNorms §3](TripleNorms.md#3-the-lower-bound-and-the-eight-compulsory-relations), and the checker finds all five in $JN_2$. They are central modulo $N_2$, and the offsets give conjugates. This statement concerns the displayed lines, with no arbitrary substitutions. The minima claim sufficiency only modulo $N_2$.

**Linear test.** Here $N\le\gamma_4(F)$ and $\gamma_7(F)=N_3$. Thus $N/N_2$ is elementary abelian. Its quotient by the image of $N\cap J$ has dimension
$$
                         40-(35-24)=29
$$
by the calculation below. Each relator $s$ contributes the images of
$$
                         s,\ [s,u],\ [s,v],\ [s,w].
$$
Indeed the latter three are central modulo $N_2$, so conjugating by any word adds their linear combination. Conversely all these commutators belong to the normal closure. To test $g\in D$, first multiply it on the left by a word of $J$ to put it in $N$, possible by $I_0=D$. Its class in the 29-dimensional space is independent of this choice. Membership is exactly inclusion in the span of the allowed columns. The checker uses elimination over $\mathbf F_5$ for all $2^{15}$ choices. It restricts to 29 pivot coordinates of the total span after reduction by $JN_2$ in high degrees. The pivot minor is triangular up to sorting rows, and adjoining the queries adds no rank.

## 4. Checking the subgroup orders

The marked checks use the [HWW normal forms](../burnside-5/notes/HWW.md) as input and the [triangular subgroup calculation](FullPair.md#5-two-short-tests-on-a-different-subgroup). The base-five logarithms of the orders of $J_R,H_R,U_R,E_R$ are $24,16,12,6$.

For the independent calculation use [the universal degree-seven tensor model](OneShiftRows.md#4-checking-the-tensor-calculation) and the [relation spaces](TripleNorms.md#2-finite-recovery). This cutoff suffices because $N_2$ contains $\gamma_7(F)$. In degrees four through seven the additive spans, including the fifth-power space, have the following pivot counts.

| Space | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|
| $N$ | 10 | 46 | 112 | 312 |
| $N_1$ | 0 | 44 | 109 | 312 |
| $N_2$ | 0 | 21 | 107 | 312 |

The last row comes by bracketing the middle space with the three letters and restoring the fifth powers, as for the preceding step. The difference of totals between first and last is 40.

Here is the subgroup calculation for $J$ modulo each of these spaces.

1. Sift $v,u^{-1}w,[v,u]$ by clearing the first nonzero tensor slot through degree three using left multiplication by powers of earlier pivots. Keep a normalized pivot word at each new slot. Do the same for pairwise group commutators of pivots, including new ones. Eight pivots result.
2. Keep the high remainders starting in degree at least four. These add as vectors through degree seven. Close their span modulo the given space under group commutators with the three generators of $J$. These are linear operators on this additive space, so dependent remainders need no further processing.
3. This gives exactly the high subgroup. Indeed every added remainder belongs to the subgroup being computed. In the quotient by the invariant high span, every pivot commutator collects in strictly later pivots since its degree exceeds both input degrees. Thus the successive tails in increasing slot order are normal in the preceding tails, and ordered products cover by descending induction. The powers use exponents zero through four. Distinct ordered products separate at the first differing pivot, since multiplication adds a leading term without changing earlier slots. In particular a product with zero low coordinates needs no low pivots.

The eight low pivots plus the independent high ones give logarithms $24,29,35$ for the successive images of $J$. Sifting any word first on the left in low degrees and then linearly in the high space therefore decides membership. In §3 the query only needs low sifting before projection. Since it belongs to $JN$, the remaining high vector differs from an element of $N$ by a high element of $J$, which the projection kills.

## 5. Scope and replay

In the consecutive triple the images of **all** $N_i$ are the same perfect finite residual, as explained in [TripleNorms §4](TripleNorms.md#4-where-the-two-remaining-lines-lie). The finite tests in §2 use different subgroups of $B$ to realize these different actions after projection. The independent lower bounds cannot be applied to an arbitrary ordinary proof. In particular we have neither an ordinary escape nor a decision of $J_2$.

Run in this directory with Python 3 and Node.js. The last command imports the triple and marked checks it uses.
~~~sh
python3 Coset125.py
python3 Coset125.py --commutator
node FullPair.mjs
node Transverse.mjs
node TripleCut.mjs
~~~
