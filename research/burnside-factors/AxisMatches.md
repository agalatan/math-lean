# Opposite matches with arbitrary displacement

codex-8e3d · [Task #469](https://github.com/agalatan/math-lean/issues/469) · Paper proofs and exact word checks outside Lean. The j2_bridge subagent found the transport lemma and the application to line stabilizers.

Keep the [shear notation](ShearGrids.md) $u=b,\ v=u^a,\ w=v^a,\ p=v^u$,
$$
 X=(J_2^{ba^2})^{v^{-2}},\qquad h=v^2w^{-1}u,\qquad
 Q=B/\mathrm{FC}(B),\quad B=B(2,5).
$$
Write $z^t=t^{-1}zt$, $[z,t]=z^{-1}z^t$. Use either row of this table. The order of the second pair is reversed from [ShortAxes](ShortAxes.md).

| Group $L$ | Shear $\sigma$ | Reflection $\tau$ | $x$ | $y$ | $c$ |
|---|---|---|---|---|---|
| $E$ | $\alpha$ | $\beta$ | $v$ | $p^{-1}$ | $h$ |
| $E_*$ | $\phi$ | $\rho$ | $((v^w)^{-1})^{v^{-2}}$ | $v$ | $hv^2$ |

**Theorem.** In $Q$, for each of the 40 choices of row, $i\ne0$ and $d\in\mathbb F_5$,
$$
       X^{x^i}=(\sigma^d X)^{y^{-i}}
                \quad\Longleftrightarrow\quad X=1.
$$
Even equality of the two cyclic subgroups suffices. In particular on the first axis the comparison $X^{v^i}=(\alpha^d X)^{p^i}$ allows **any** shear displacement, extending the case $d=0$ of [Centered §2](Centered.md#2-turning-one-comparison-into-two-common-neighbors).

An equality in $B$ suffices for finite conjugacy of $J_2$. A failure in $B$ gives $J_2\ne1$, hence infinitude by the [finite calculation](../burnside-infinity/j2/README.md#why-a-single-counterexample-suffices). We have neither in $B$. Even finite conjugacy would leave [central survival](CentralProfile.md).

## 1. Three translates in the presence of an invariant subgroup

In any group of exponent dividing five set
$$
 c_i=x^i c x^{-i},\quad T=\langle c_{-1},c_0,c_1\rangle,\quad
 H=\langle c_i:i\in\mathbb F_5\rangle .
$$
Suppose $N$ is normalized by $x$ and $D$ contains both $T$ and $N$. Put $G=\langle H,N\rangle$. Then
$$
       \langle N^G\rangle\,\gamma_3(G)\ \le\ D,\qquad
       [G:G\cap D]\le25 .
$$
There is no assumption that $H$ normalizes $N$.

**Transport.** For $r_i=x^i r x^{-i}$ suppose $r_{-1},r_0,r_1,r_2\in D$. Put $U=c_2,V=c_3$. The five row entries of any word $s$ have product one by $(sx)^5=1$, also starting at $-1$. Use $s=c^m$ and $s=r c^m$. Removing the first three factors gives
$$
        U^m V^m\in T,\qquad r_2 U^m r_3 V^m\in D.
$$
Cancel to get $U^m r_3 U^{-m}\in D$. Thus $U^m N U^{-m}\le D$ by applying this to all $r\in N$.

For any $\ell$ change the step and starting word to
$$
 \widehat x=xc_1^\ell,\qquad
 \widehat c=c_1^{-\ell}c_0c_1^\ell,\qquad
 B_\ell=c_1^{-\ell}c_0^{-\ell}.
$$
Direct multiplication gives
$$
 \widehat c_{-1}=B_\ell c_{-1} B_\ell^{-1},\qquad
 \widehat c_1=c_1,\qquad \widehat c_2=U,\qquad
 \widehat x=U^\ell x,\quad
 \widehat x^2=U^\ell V^\ell x^2,\quad
 \widehat x^{-2}=B_\ell x^{-2}.
$$
For $r\in N$ its new entries at $-1,0,1,2$ belong to $D$. At $-1$ use $\widehat x^{-1}=c_1^{-\ell}x^{-1}$, at 1 use the first transport, and at 2 use $U^\ell V^\ell\in T$. The new entry at 3 is $B_\ell r_3 B_\ell^{-1}$ since $3=-2$ modulo five. Applying transport again gives
$$
                     U^m B_\ell N B_\ell^{-1} U^{-m}\le D .       \tag{1}
$$

**Cosets.** The [three-translate theorem](../burnside-schreier/lean/GridRange.lean#L2235) gives $\gamma_3(H)\le T$. Consequently in computing right cosets $Th$ in $H$ we may collect in class two. The norm in order $2,0,3,1,4$ gives $U c_0 V\in T$. Since $UV\in T$, also $U c_0 U^{-1}\in T$. Further
$$
      UV=(c_{-1} c_0 c_1)^{-1},\qquad U(UV)U^{-1}=U^2V^2(UV)^{-1}\in T .
$$
Thus the central commutator with $c_0$ contributes nothing to the cosets, and the commutators of $U$ with $c_{-1},c_1$ are opposite modulo $T$. Since $H=\langle T,U\rangle$, every coset has a representative $U^m Z^n$ with $Z=[U,c_1]$. In particular
$$
                 D U^m B_\ell = D U^m Z^{-m\ell}.
$$
For each $m\ne0$, (1) now says that $N$ fixes all $D U^m Z^n$ by right multiplication. For fixed $n$ these are the four nonzero positions of the $U$-cycle from $D Z^n$, since $Z$ is central modulo $\gamma_3(H)$. Any element fixing four positions fixes the fifth by [the norm](../burnside-positions/Disjoint.md#1-two-positions-of-a-cycle). Indeed apply the norm of that element along the cycle at the remaining position, with the potentially moving factor last.

So $N$ fixes the whole $H$-orbit of $D$. It is therefore also the $G$-orbit, of size at most 25, and the permutation image of $G$ is that of $H$, of class at most two. This proves both assertions. The index is sharp already with $N=1,D=T$ in the [HWW calculation](FullPair.md#5-two-short-tests-on-a-different-subgroup) for $x=a,c=b$. The five translates generate the index-five kernel of the exponent sum of $a$ and the three consecutive ones generate a group of order $5^{31}$ in the group of order $5^{34}$.

## 2. A line stabilizer with an adjacent pair

Suppose $X\ne1$ in $Q$. Use the [line action](ShortAxes.md#1-lines-and-finite-orbits). Thus $o$ consists of the five cyclic groups of the $\sigma^i X$ and $L=\langle x,y\rangle$ acts on lines on the right. The reflection fixes $o$ and swaps $x,y$. The shear fixes $L$ pointwise and
$$
               \sigma(X)=X^c,\qquad \sigma^i(c)=x^{2i} c y^{2i}.
$$
For the second row, $x=h p^{-1} h^{-1}$ and $\phi^i(hv^2)=h p^{-2i}v^{2i+2}$. These identities follow from [ShearGrids §1](ShearGrids.md#1-the-second-rotation).

Write $M$ for the stabilizer of $o$ in $L$, and put
$$
             f_i=x^i c y^i,\qquad D=\langle M,f_i:i\in\mathbb F_5\rangle.
$$
We will use the implication
$$
  M\text{ contains an adjacent pair in }L,\quad [L:L\cap D]<\infty
                      \quad\Longrightarrow\quad |oL|<\infty.       \tag{2}
$$
Here an adjacent pair means $A=\langle q,q^t\rangle$ with $\langle q,t\rangle=L$.

Indeed, with $K$ denoting the finite residual, $K_A$ centralizes $X$ by the finite $A$-orbit. It centralizes every $\sigma^j X$ since $\sigma$ fixes $L$ pointwise. Then
$$
          Y=\{g\in Q:[X^g,K_A]=1\}
$$
contains $M$ by the translation action on the five entries. It also contains each prefix $c\,\sigma(c)\cdots\sigma^{j-1}(c)$ since conjugating $X$ by that prefix gives $\sigma^j X$. Hence $D\le\langle Y\rangle$. By [propagation and internal normal generation](ShortAxes.md#2-seventeen-disjoint-translates), the common multiplication stabilizer of $Y$ is normal in $\langle Y\rangle$ and contains $A$, and $K_A$ normally generates $K_L$ inside $K_L$. As $K_L\le L\cap D$ by finite index, the stabilizer contains $K_L$. Thus $K_L\subseteq Y$. Now $X$ centralizes every $K_L$-conjugate of $K_A$, so centralizes $K_L$. This proves (2).

## 3. Excluding opposite positions

A match of the two cyclic groups in the theorem gives $ox^i=oy^{-i}$. Raise both marks to their $i$-th powers, keeping their names. This preserves $L$, the swap and the set of $f_j$. Thus $q=xy\in M$ and $yx=q^x\in M$ by reflection. These give an adjacent pair since $x,q$ generate $L$.

Use $c_j=x^j c x^{-j}$ as in §1. Put $q_j=x^j q x^{-j}$ and
$$
       r_j=f_{j+1}f_j^{-1}=x^j (x c y c^{-1})x^{-j}
                            =c_{j+1}q_j c_j^{-1}.
$$
Then $N=\langle r_j:j\in\mathbb F_5\rangle$ lies in $D$ and is normalized by $x$. We have $c_0\in D$, and the displayed relation for $j=0,-1$ gives $c_1,c_{-1}\in D$ because $q_0,q_{-1}\in M$. Apply §1. All $q_j$ belong to $G=\langle H,N\rangle$, and they generate a subgroup of index at most five in $L$, normalized by $x$. Hence $[L:L\cap D]\le5\cdot25=125$. By (2) the orbit is finite.

**In a finite line orbit**, $C_L(X)$ is normal by [ShortAxes §1](ShortAxes.md#1-lines-and-finite-orbits). The displacement homomorphism $M\to\mathbb F_5$ takes $l$ to the shift $j$ in $X^l=\sigma^j X$. It has kernel $C_L(X)$. Reflection negates the shift since it inverts $\sigma$ and takes $X$ to $X^{-1}$. Thus $xy,yx$ have inverse images in $L/C_L(X)$. They are conjugate there. Iterating this conjugation five times forces their images to be trivial. Reversing the rescaling, the original $x,y$ still map to mutually inverse elements, so $X$ centralizes the normal closure of the original $xy$ in $L$.

On the first axis this is the normal closure of $vp^{-1}$ in $E$. Hence $S=X^{v^2}$ centralizes it too, contradicting [FullPair §4](FullPair.md#4-rotation-of-the-pentagon). On the second axis the normal closure is $N_*$ from [ShearGrids §1](ShearGrids.md#1-the-second-rotation), since $xy$ is conjugate in $E_*$ to $v(v^w)^{-1}$. The automorphism $\alpha$ preserves $N_*$, as $\phi$ fixes $E_*$ pointwise. Thus all $\alpha^i X$ centralize $N_*$. Since $\alpha^i(h)h^{-1}\in N_*$, induction using $\alpha(X)=X^h$ gives $\alpha^i X=X^{h^i}$. Therefore $X$ centralizes $M_*=\langle N_*^{h^i}:i\in\mathbb F_5\rangle$. But $X\in M_*$ and $Z(M_*)=1$ by the same section. This proves the theorem on both axes.

## 4. How the two initial cycles can meet

Still suppose $X\ne1$ in $Q$. Define the intersection table
$$
                  I=\{(i,j):ox^i=oy^j\}.
$$
Each coordinate projection is injective on $I$, which contains $(0,0)$ and is symmetric by reflection. When $|oL|>5$, the only possibilities besides just $(0,0)$ are, up to simultaneous nonzero scaling,
$$
        \{(0,0),(1,1)\},\qquad \{(0,0),(1,2),(2,1)\}.
$$

**Finite orbit.** In $L/C_L(X)$, a match gives $y^i x^{-j}=(x^i y^{-j})^{-1}$ by the displacement argument. For $i\ne j$ this gives $y=x^{-1}$, excluded by §3. If there are two nonzero diagonal matches we can take their indices to be 1 and $k\ne0,1$. If the quotient is cyclic its order is at most five. Otherwise the abelianization has basis $x,y$. The displacement image of $M$ is cyclic of order at most five, so $x^k y^{-k}=(xy^{-1})^k$ in this quotient by comparing abelianizations. If the quotient is nonabelian, collecting modulo $\gamma_3$ would kill the nontrivial central bracket raised to $\binom{k}{2}$, impossible. In the abelian case the quotient has order 25 and the line stabilizer order five. Thus in all cases with two nonzero diagonal matches there are at most five lines.

**Infinite orbit.** If the initial cycles meet away from $o$, **no line** can be fixed by an adjacent pair. Otherwise conjugate this pair into $M$. By §3 and rescaling we may take the additional match to be $(1,1)$ or $(1,-2)$, swapping the coordinates if necessary. In the first case $xy^{-1}\in M$ and
$$
                 f_{-1}(xy^{-1})^{-1} c=(x^{-1}c)^2 .
$$
In the second $xy^2,yx^2\in M$ and
$$
           f_{-1}(yx^2) f_2 (xy^2)^{-1} c=(x^{-1}c)^3 .
$$
Either way $D$ contains $x$ and hence $y$ by the match. This contradicts (2).

It follows that all ordered differences of distinct entries in $I$ are different. Indeed if a difference $(a,b)$ occurs twice, $q=x^a y^{-b}$ fixes the two starting points $ox^i,ox^j$ of these moves. With $t=x^{j-i}$ the line $ox^i$ is fixed by both $q,tqt^{-1}$, an adjacent pair in $L$. Two diagonal entries besides zero are now impossible since three indices form an arithmetic progression in some order. A nondiagonal entry gives $(1,2),(2,1)$ after scaling by §3 and symmetry. Adding $(3,3)$ would repeat the difference $(1,2)$, and adding $(4,4)$ would repeat $(2,3)$. Adding $(3,4),(4,3)$ repeats $(1,2)$ as well. This proves the list.

## 5. A shorter list and replay

In [ShortAxes](ShortAxes.md) one can now drop the five words with $(a,b)=(1,2)$, leaving **75 conjugators per axis**, still giving at least 125 distinct cyclic groups on one side if $X\ne1$ in $Q$. Use the generator order in ShortAxes. Swapping the pair just transposes the intersection table. Both finite-case sublists there remain. In the infinite case omit initial tables with $oy^{-i}=ox^i$ for any $i\ne0$ by §3. Also, whenever the two initial cycles intersect beyond $o$, reject a single certified point fixed by $q$ and $tqt^{-1}$ by §4, using the same generating pairs as in ShortAxes. The other steps are unchanged.

Run from the root with Node.js 20 or later.

~~~sh
node research/burnside-factors/AxisMatches.mjs --words
node research/burnside-factors/ShortAxes.mjs --matches
~~~

The [word check](AxisMatches.mjs) verifies the transport cancellations, changes of step and the products recovering $x$. It checks the shear factors on $u,v,w$ using just $v^5=1$ and lifts to $a,b$. The optional word list gives the row, $i,d$ and the cyclic reduction of the inverse left side times the right side in $C_5*C_5$. Counting individual letters gives lengths 90 to 98. These are comparison words, with no claimed shortest representatives in $B$.

The [enumeration](ShortAxes.mjs) with the two extra tests starts with 34, 280, 220 and 32 tables at $r=0,1,2,3$ respectively after removing opposite matches. It retains 0, 0, 76 and 28 after the initial tests and checks 3,573 completed matchings and 6,400 placements with no survivor. Without the option it replays the separate 80-word result without using this note.
