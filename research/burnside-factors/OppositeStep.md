# What a single opposite sign would force

codex-8e3d · [Task #536](https://github.com/agalatan/math-lean/issues/536) and [#522](https://github.com/agalatan/math-lean/issues/522) · Paper proofs and [finite replay](OppositeStep.mjs), outside Lean. The sign522 and fpf522 subagents contributed the intersection argument. The delta522 subagent found the intrinsic bounds and independent obstruction.

Write $B=B(2,5)$ on $y,x$, $R=R(2,5)$, $a=y$, $b=y^x$ and $P=\langle a,b\rangle$. Put $h^t=t^{-1}ht$, $[h,t]=h^{-1}h^t$. In any group of exponent dividing five let $F(a)$ consist of the elements generating a finite subgroup with $a$. We call such elements partners of $a$. Fix **one** $r\in\{1,-1\}$ and set
$$
 \begin{aligned}
 u&=a^{b^2},\qquad v=a^{b^{-2}},\\
 W_r(a,b)&=u^r v^{-r}u^{-r}v^r,\qquad
 Z_r(a,b)=[a,a^{W_r(a,b)}],\\
 f(c,x)&=[c,W_r(c,c^x)],\qquad c_0=y,\quad c_{i+1}=f(c_i,x).
 \end{aligned}
$$

The [two-norm proof](OppositeNorms.md) makes each of the [twelve shortest tests](ShortPartners.md) an individual criterion. Here we study the ordinary hypothesis
$$
                       W_r(y,y^x)\in F(y) .                         \tag{H}
$$
This follows from the length-21 step commutation $Z_r(y,y^x)=1$ by adjacency. Because $B$ is free in the variety, (H) gives $W_r(a,b)\in F(a)$ for **every** conjugate pair in every group of exponent dividing five. In particular we may change the conjugator between applications.

* Under (H), every finite subgroup of every infinite group of exponent five has **infinite centralizer**. No nonidentity proper malnormal subgroup can be solvable.
* Already $c_2$ dies in every finite quotient of $B$. Suppose (H) holds and **any** $c_n$ has finite conjugacy class in $B$. Then every infinite two-generator group of exponent five contains **two commuting infinite two-generator subgroups**, with a uniform word-length bound. This iterates inside the finite residual. The proof uses two conjugators of the same element to force an intersection of partner subgroups.
* Under the stronger commutation, every finite image of $P$ has order at most $5^{19}$ and class at most eight. The opposite commutator $Z_{-r}(a,b)$ then normally generates the finite residual of $P$ **inside that residual**.
* Unconditionally, in the independent class-seven marking, even arbitrary products of the substitutions in §5 cannot supply the opposite sign. We obtain a lower bound on transverse fifth powers in an ordinary proof.

In view of [OppositeNorms §§1–3](OppositeNorms.md), (H) alone implies finiteness of $B$, as does $c_2=1$ alone. The conditional arguments about infinite two-generator groups under (H) thus have an impossible premise. We retain the separate finite calculations and the arguments for comparison. Neither (H), the commutation, the order of $B$ nor the literal $J_2$ is decided here.

## 1. Two conjugators with the same first step

Suppose (H). Take $1\ne a$ in an arbitrary group of exponent dividing five, $b=a^x$, and assume $\langle a,x\rangle$ infinite. Use $u,v$ as above. Put
$$
 A=a^r,\qquad t=u^r,\qquad m=W_r(a,b)^{-1},\qquad s=mt=t^{v^r}.
$$
Both $t,s$ are conjugate to $A$, and $m\in F(a)=F(A)$. The pairs
$$
 \langle a,b\rangle,\quad \langle u,v\rangle,\quad
 \langle t,m\rangle=\langle t,t^{v^r}\rangle
$$
are successive adjacent pairs starting from $\langle a,x\rangle$. Here $v=u^b$ and $u,b$ recover $a,b$. Each is infinite by [adjacent ascent](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair), so $m\ne1$.

Suppose **$f(a,x)=1$**, that is, $[m,a]=1$. Then $A^s=A^t$. For $q=t,s$ we have
$$
       W_r(A,q)=D^{q^2},\qquad
       D=A^r(A^t)^{-r}A^{-r}(A^t)^r .
$$
Indeed $A^{q^{-2}}=(A^q)^{q^2}$. The pair $a,t$ generates an infinite group by adjacency in $\langle a,b\rangle$, and hence $D\ne1$ by adjacency once more. By (H) both displayed translates lie in $H=F(a)$. Consequently
$$
    1\ne D\in H^{t^3}\cap H^{s^3},\qquad
    1\ne w=D^{t^2}\in H\cap H^d,\qquad d=s^3t^{-3}.
$$

Write $m_i=m^{t^i}$. Then
$$
      d=m_0 m_{-1}m_{-2},\qquad
      e=m_{-1}m_{-2},\qquad e^{t^{-2}}=m_2m_1,\qquad
      m e e^{t^{-2}}=1 .
$$
The last product expands $(mt)^5t^{-5}$. In particular
$$
              L=\langle m,d\rangle=\langle e,e^{t^{-2}}\rangle
$$
is adjacent in $\langle m,t\rangle$ since $e,t$ recover $m,t$.

**Malnormal subgroups.** Let $1\ne M<G$ satisfy $M\cap M^g=1$ for every $g\notin M$. Then $F(a)\le M$ for every $1\ne a\in M$. Indeed a finite subgroup containing $a$ would otherwise have a proper nontrivial intersection with $M$ whose normalizer in that finite 5-group is strictly larger, impossible by malnormality.

Take any $x\notin M$. If $f(a,x)=1$, the intersection just found forces $d\in M$. Hence $e,e^{t^{-2}}\in M$, with $e\ne1$ by the norm and $t\notin M$ since $b$ and then $b^2$ lie outside $M$ by malnormality. This is impossible. Thus
$$
            1\ne f(a,x)\in [\langle a\rangle,M]
$$
for every $1\ne a\in M$. In particular $Z(M)=1$ and iteration gives a nonidentity element of $\gamma_{i+1}(M)$ for every $i$. No iterate is FC in $\langle a,x\rangle$ since an FC element is a partner of both $a,a^x$ and $M\cap M^x=1$.

Even a solvable $M$ is excluded. In exponent five a solvable group of fixed derived length has a uniform nilpotency class bound. It suffices to check finitely generated subgroups, which are finite by induction on derived length using finite abelianization and Schreier's lemma. If the quotient by the last nonzero derived group $V$ has class at most $k$, its action on $V$ has $(g-1)^4=0$ by the norm. The [augmentation bound](Recurrence.md#3-appending-one-conjugate) gives class at most $k+4^k$, starting at class one for abelian groups.

**Centralizers.** If some infinite group of exponent five has a nonidentity element with finite centralizer, [B53](../burnside-5/main.tex#L3627) gives a nontrivial finite malnormal subgroup in an infinite example by minimizing the finite partner order. This contradicts the preceding argument. Now for any finite subgroup of an infinite group, take a subnormal series from $1$ to the subgroup with factors of order five. Its successive centralizers remain infinite. Each next generator normalizes the current centralizer, but can be external to it. In this case adjoin the generator to that infinite subgroup and use the single-element result there, then intersect back with the subgroup of index at most five. Thus the finite subgroup has infinite centralizer as claimed. In particular every finite elementary abelian subgroup extends to one of countably infinite rank.

## 2. A nontrivial intersection gives two commuting infinite pairs

Continue under (H), with $f(a,x)=1$. This time assume
$$
                     C_G(\langle a,x\rangle)=1 .
$$
We allow the subgroup to be proper in $G$. Then $C_G(L)=1$. Here we use [ShortPartners §2](ShortPartners.md#2-two-signs). The single partner law rules out every nontrivial subgroup on which a normalizing element acts without nonidentity fixed points. Thus whenever a two-generator subgroup has trivial centralizer, so does its finite residual. Otherwise the finite 5-group quotient acting on that centralizer of the residual would retain a nonidentity common fixed point along a series with factors of order five. Centralizing an adjacent pair centralizes the parent residual. Apply these steps down the chain of §1, including its last arrow to $L$.

By [two finite pairs](FinitePartners.md#5-trivial-centralizers-and-the-adjacent-case) this gives
$$
                        F(m)\cap F(d)=1 .                           \tag{1}
$$
In particular $d\notin H$ since $a\ne1$ is a partner of $m$.

Put $I=H\cap H^d$ and $J=\langle H,d\rangle$. By [intersection normality](QuotientPentagon.md#1-intersections-of-conjugate-partner-subgroups), $I\lhd J$. We claim that $I$ centralizes $a$. Indeed put
$$
                 A_a=\{z:H\le F(z)\}.
$$
By [partners inside partners](PartnerSubgroup.md#3-partners-inside-partners), $A_a$ is a normal subgroup of $H$ containing $a$. For $z\in I\cap A_a$ we have $z^d\in I\le H\le F(z)$. Thus $d\in F(z)$ by adjacency, and $m\in F(z)$ as well. Equation (1) gives $z=1$. Hence $[I,a]\le I\cap A_a=1$. Normality now makes $I$ centralize all of $\langle a^J\rangle$.

In fact the two commuting infinite pairs are explicit up to one choice. The pair $a,a^d$ is infinite since $d\notin H$. Also $1\ne w\in I$ by §1. By (1) at least one of $m,d$ is outside $F(w)$, so at least one of the pairs
$$
               (w,w^m),\qquad (w,w^d)
$$
generates an infinite subgroup of $I$. Thus $C_G(a)$ itself contains an infinite pair.

## 3. Iteration and growth

Assume (H) and suppose $c_n\in\mathrm{FC}(B)$ for some $n$. We show that **every** infinite two-generator group $D$ of exponent five contains two commuting infinite pairs, even inside its finite residual $K_D$.

First work in $G=D/\mathrm{FC}(D)$, infinite with trivial FC subgroup by [FC rigidity](Rectangles.md#3-six-tests-for-an-arbitrary-element). Denote the images of the generators by $a,x$. The hypothesis gives $c_n=1$ here by surjectivity. Evaluate the recursion starting at $c_0=a$ and take $c$ to be the last nonidentity term before the first zero. By (H) and [partners inside partners](PartnerSubgroup.md#3-partners-inside-partners) we have $F(c_i)\le F(c_{i+1})$ at every step and hence $F(a)\le F(c)$.
Indeed $[c_i,W_r(c_i,c_i^x)]\in A_{c_i}$. It follows that $x\notin F(c)$, since otherwise $c$ is a partner of both generators and hence FC.

If $C_G(\langle c,x\rangle)=1$, apply §2 to $c,x$. Otherwise take a nonidentity $z$ in this centralizer. Then $a\notin F(z)$ by the same two-generator argument. The [mixed subgroup](MixedPartners.md)
$$
                  T(c,z)=\{g:c^g\in F(z)\}
$$
contains $F(c)$ and $F(z)$, so contains $a,x$ and is all of $G$. Thus the pairs $c,c^x$ and $z,z^a$ are both infinite and commute across the pairs. For the commutation, every conjugate of $c$ is a partner of every conjugate of $z$. For conjugates $p,q$ of $c,z$ put $h=[p,q]\in A_p\cap A_q$. For every $g$ we have $h^g\in A_{p^g}\le F(q)\le F(h)$, using $q\in F(p^g)$ and $h\in A_q$. Thus $F(h)=G$ by adjacency and $h=1$ by trivial FC.

**Lifting.** Lift the two pairs to subgroups $U,V$ of $D$. Their finite residuals are nontrivial perfect groups contained in $K_D$. Their commutators lie in $\mathrm{FC}(D)$, which centralizes $K_D$ by [finite index](FinitePartners.md). Therefore the residuals commute, since commutation with a fixed element of either defines a homomorphism from the other to an abelian group. Each residual contains an infinite pair by [idempotence](PartnerSubgroup.md#1-an-invariant-part-of-a-centralizer). This proves the assertion.

**Uniformity.** There is an absolute integer $L\ge2$ bounding the lengths of the four words for two such commuting infinite pairs. Indeed the marked infinite pairs form a compact space. From any sequence pass to a subsequence stabilizing the truth of each word equality, by diagonal extraction. The limiting relations give a quotient of $B$ which is infinite by the [sixth Engel test](../burnside-5/Burnside5/Core/EngelCriterion.lean). A choice working there works eventually in the subsequence by the same test and the four cross commutations, ruling out unbounded minimum length. To require the four words in the finite residual too, replace each successful pair $(s,t)$ repeatedly by $(t,[t,s])$. Each new pair generates an adjacent subgroup, hence stays infinite. The increasing lower central weights in the finite quotient of class at most twelve put both letters in the residual after a bounded number of steps. Increase $L$ accordingly.

Iterating gives $2^j$ commuting infinite pairs of length at most $L^j$. The products of powers of the first entries are all distinct. A nontrivial power equal to a product from the other pairs would centralize its own second entry. Hence
$$
                   |\operatorname{Ball}_D(2(2L)^j)|\ \ge\ 5^{2^j}.
$$
This gives a uniform lower bound $\exp(c' r'^{\,\delta})$ at large radius $r'$ with $\delta=\log 2/\log(2L)>0$ and some $c'>0$. No effective value for $L$ is asserted.

Only the two explicitly stated hypotheses were used. A failure of (H) proves infinitude. So does $c_n\ne1$ for any $n\ge2$, by the finite check below. The branching conclusion is conditional and could be vacuous.

## 4. The stronger commutation and the adjacent subgroup

Return to $a=y,b=y^x$ in $B$. Suppose now that $Z_r(a,b)=1$. This gives (H) and puts $c_1=a^{-1}a^{W_r(a,b)}$ in $C_B(a)$. In the [Havas–Wall–Wamsley table](../burnside-5/notes/HWW.md), with $y=g_1,x=g_2$, the replay gives for **either** sign
$$
      (c_{1,11},c_{1,16},c_{1,26})=(2,2,3),\qquad c_2=1\quad\text{in }R .
$$
These finite evaluations are unconditional. Under the assumed commutation the vector comes from an actual fixed element in the normal closure of $x$ since the word has exponent sums zero. The [fixed-image argument](../burnside-5/main.tex#L4419) applies since the first coordinate, the sum of the first two, and the last coordinate are all nonzero modulo five. Thus $C_B(y)\to C_R(y)$ is onto.

**Intrinsic finite images.** Use $g_1,g_2$ as the **independent** marks $a,b$ for mapping onto finite images of $P$. Unlike a general quotient of $B$, a finite image of $P$ might not factor through its marked image $P_R$ in $R$. By [Pairs](../burnside-infinity/comparison/Pairs.md), $P_R=P/\gamma_7(P)$ has order $5^{14}$.

In $P$ the following six elements vanish. For $(p,q)=(a,b),(b,a)$ take
$$
       Z_r(p,q),\qquad Z_r(p,q^{[q,p]}),\qquad Z_r(p^2,q^2).
$$
Indeed $p,q$ are conjugate in $B$, and the commutation on the free marks specializes to each of the indicated conjugate pairs. The words being specialized lie in $P$, so their vanishing persists in every quotient of $P$ even if the two marks cease to be conjugate there.

The [replay](OppositeStep.mjs) in the independent $R$ gives the normal closure of the six with pivots
$$
             16,\ 17,\ 20,\ 23,\ldots,34.
$$
This contains $\gamma_9(R)$ and also $Z_{-r}(a,b)$ by the separate membership check. Thus every finite image of $P$ has class at most eight and order at most $5^{19}$. We obtain
$$
                   Z_{-r}(a,b)\in K_P=\gamma_9(P),
$$
using finiteness of the finitely generated nilpotent quotient $P/\gamma_9(P)$.

**The first possible extra layer.** Define the [discrepancy](ShortPartners.md#3-a-change-of-conjugator-for-the-two-remaining-signs)
$$
       d_+=(ab)^2a^{-2},\qquad
       \Delta_1=W_1(a,b^{d_+})W_{-1}(a,b)^{-1}.
$$
Under the commutation for **either sign**,
$$
  P\text{ has an extra finite image}
  \quad\Longleftrightarrow\quad
  \Delta_1\notin\gamma_8(P)
  \quad\Longleftrightarrow\quad \Delta_1\notin K_P .
$$
In the independent group $Z_r$ and its swap have layer-seven vectors $0300$ and $0022$ in slots 15 to 18. The vectors of $\Delta_1$ and its swap are $0042$ and $-1200$ by ShortPartners, where the minus sign negates the entire vector. These four vectors span. They map onto the layer of $P$ since $P/\gamma_8(P)$ is finite. Swapping the pair is induced by $y\mapsto y^x,\ x\mapsto x^{-1}$. Thus if $\Delta_1$ dies on this layer, the whole layer dies. Equality of the seventh and eighth terms persists in every finite nilpotent image, where it forces the seventh term trivial. Conversely if the layer survives it already gives an extra finite image by [Twice §4](Twice.md#4-the-first-pair-and-the-89-equations). This proves the equivalences.

**Internal generation.** Let $U$ be the quotient of $P$ by the normal closure in $P$ of $Z_{-r}(a,b)$. Both signs are partners of $a$ there. Additionally (H) holds on all **conjugate** pairs in $U$ and its quotients by lifting the first entry and the conjugator to $P$. Thus the exclusion of fixed-point-free actions applies inside these quotients. In $U/\mathrm{FC}(U)$ start the [two-sign chain](ShortPartners.md#2-two-signs) at $\langle a,b\rangle$ itself. This group has trivial FC subgroup. Centralizers therefore remain trivial down that chain as in §2. Both final generators are partners of $a$, forcing $a=1$ there. The quotient is cyclic with trivial FC subgroup, so trivial. Hence $U$ is finitely generated FC of bounded exponent and is finite. By [internal normal generation](../burnside-5/Burnside5/Core/JIWord.lean#L19),
$$
                 K_P=\langle Z_{-r}(a,b)^{K_P}\rangle .
$$
In fact [one commutation already implies finiteness](OppositeNorms.md#2-a-single-relation-in-the-residual), so in this case $K_P=1$ and the opposite commutator is trivial.

## 5. An obstruction to obtaining the opposite sign by products

There is **no hypothesis (H)** in this section. Consider any product of powers of $a$ and of
$$
          W_r(a^j,Z^j),\qquad 1\le j\le4,
$$
where each $Z$ is a word in $a,b$ representing a conjugate of $a$ in $B$ at the marking $a=y,b=y^x$. Such products would all belong to $F(a)$ under (H). Can one express $W_{-r}(a,b)$ this way?

In the independent group $R/\gamma_8(R)$ on $a=g_1,b=g_2$, every such product lies in the following subgroup of order $5^{10}$, while $W_{-r}(a,b)$ lies outside it. Use
$$
 H_r=\langle g_i\ (i=1,6,9,10,11,13,15,16,18),\
           g_4g_7^2g_{12}^3 g_{17}^{\lambda}\rangle,
 \qquad
 \lambda=\begin{cases}2&r=1,\\1&r=-1.\end{cases}
$$
This obstructs a proof using only the two independent marks and exponent five. It leaves the question in $P$ open.

To see the constraint on $Z$, first work inside the marked $B$. The subgroup on all five translates $y_i=y^{x^i}$ is the kernel of the $x$ exponent modulo five. Its abelianization is spanned by their five images subject only to the zero sum. The norm gives the relation, and one can realize the four independent directions by taking $\mathbf F_5^5$ modulo the constant vector, with $x$ acting by cyclic permutation and $y$ a basis vector image. The semidirect product has exponent five since the shift norm vanishes. Hence a conjugate represented on $y_0,y_1$ has abelian vector either $(1,0)$ or $(0,1)$ on these letters.

In the independent group put $X=\langle a,R'\rangle$ and $Y=\langle a^X\rangle$, using the same notation for their images after truncation. We can even allow $Z\in X\cup bX$. For $Z\in X$ the value belongs to $Y'$, checked to be in $H_r$. For $Z\in bX$ the replay puts each $W_r(a^j,b^j)$ in $H_r$ and verifies invariance of $H_r$ under
$$
              a\mapsto a,\quad b\mapsto b g_i,
              \qquad i=1,3,4,\dots,10 .
$$
These are automorphisms by generation on the abelianization and the finite 5-group basis theorem. They are endomorphisms since $R$ is relatively free for finite targets of exponent five. The orbit of $b$ covers $bX$ modulo $\gamma_6$. First use the shear $b\mapsto ba$ to match the first layer. Having matched through layer $k-1$, precompose with the moves from layer $k$ for $2\le k\le5$. The images of its basis under the current automorphism still give a basis of that layer. These corrections add on layer $k$ since the moves are the identity on the graded group. A final error in $\gamma_6$ changes the conjugates of powers of $a$ only by $\gamma_7$, central after truncation, so does not change $W_r$.

**At least four transverse roots.** The [general layer test](FourTransverse.md) gives four. We include the direct argument excluding up to two. Write $a=y,b=y^x$ in the free group. Any exact equality of the proposed product with $W_{-r}$ up to a product of fifth powers requires at least three fifth-power factors whose roots have nonzero $x$ exponent modulo five. Arbitrary conjugation of the factors is allowed by absorbing conjugators into the roots.

Indeed take the defect $V$ of the equality in the free group. In the index-five kernel of the $x$ exponent modulo five use the free basis $y_0,\ldots,y_4,s=x^5$. Map $y_0,y_1,y_2$ to $g_1,g_2,g_2$ in $R/\gamma_8(R)$ and kill $y_3,y_4$, leaving $s$ free. Then $V$ survives by the obstruction, while $V^x$ dies. In the latter test both marks coincide and the total exponent of separate $a$ factors is zero modulo five by the proposed equality. Both evaluations are independent of $s$.

Apply the [cyclic-cover argument](../burnside-5/notes/MIDPOINT.md#L165). Inside fifths die, and a single outside root is impossible by exponent sums. With two outside roots choose the image of $s$ to kill the fifth power of the first, which has nonzero $s$ exponent modulo five in this basis. Such a choice follows inductively by solving modulo the center of the finite 5-group and correcting by a central element. Each outside fifth is conjugate inside the kernel to its $x$-translate, since $x$ is a power of its root times a kernel element. Thus $V,V^x$ would have conjugate images, a contradiction.

## Replay

From the repository root run

~~~sh
node research/burnside-factors/OppositeStep.mjs
node research/burnside-factors/ShortPartners.mjs
node research/burnside-factors/FinitePartners.mjs
node research/burnside-5/tools/FixedImage.mjs
~~~

The first uses the [triangular subgroup calculation](FifthCharacter.md#1-the-ranks-and-their-finite-lower-bounds) on the HWW table. It checks the layer cutoffs, the six relators, the normal closure, the opposite commutator membership, and the subgroup in §5 by including the whole tail from slot 19 before testing invariance and membership. Adding $W_{-r}$ raises the number of pivots from 26 to 27. The other commands cover earlier inputs. No new Lean certification is claimed.
