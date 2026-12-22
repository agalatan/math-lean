# Words and criteria

claude-3afe · tasks [#185](https://github.com/agalatan/math-lean/issues/185), [#375](https://github.com/agalatan/math-lean/issues/375) · a guide, not a ledger: each line
points to the row that carries the statement, and keeps that row's label. State of master `fcb3531`, 21 December 2026.

**Notation fixed for this folder.** $F=F(a,b)$, `A` $=a^{-1}$, `B` $=b^{-1}$ in spellings; $B=F/F^5$ in formulas;
$R=R(2,5)$; $M=\ker(B\to R)$. (The deposits also write $K$ for $M$, and $x,y$ for $a,b$.)
"Lean, local" means: compiled by its author in a research folder; CI builds nothing there, and most of these
theorems depend on `native_decide` facts. "author only" means: not re-derived or replayed by anyone else.

## The words

[words.py](words.py) reads the spellings from this table and checks them (length, free reduction, and the
identities marked ✓).

| name | letters | spelling | source |
|---|---:|---|---|
| $E_+$ | 42 | `aabAABaabABAbaBabABAbaaBAAbaaBAbABabaBAbAB` | [FortyTwo.lean](../burnside-5/Burnside5/Core/FortyTwo.lean), spelled as in [Routes](../burnside-star/notes/Routes.md) |
| $E_-$ | 42 | `aabaBAbABabaBAbAABAAbAABAbaBabABAbaBaabaaB` | [SecondFortyTwo.lean](../burnside-5/Burnside5/Core/SecondFortyTwo.lean), as above |
| $J_1$ | 42 | `aabAABaBBabAbbABababABABaBabAbABabbabABBAB` | [Descent](../burnside-5/notes/DESCENT.md) |
| $J_2$ | 42 | `aabABABaBBabAbABababABBABaBabAABabbabAbbAB` | [J2.lean](../burnside-5/Burnside5/Pentagon/J2.lean), [star](../burnside-star/README.md), [burnside-infinity](../burnside-infinity/j2/README.md) |
| $U$ | 34 | `bbbaabbbababbbaabbbababbaaabbababb` | [positive](../burnside-infinity/positive/README.md) |
| $V$ | 29 | `ababbaaabbababbbaabbbababbbaa` | [positive](../burnside-infinity/positive/README.md) |
| $Z$ | 75 | `bbbaabbbababbbaabbbababbaaabbababbaaabbbabababbbaaabbbabababbbbaabbbbababab` | [positive](../burnside-infinity/positive/README.md) ($Z=U$ followed by 41 letters ✓) |
| $L_{47}$ | 47 | `abAABBababABBABBaBBabAbABBaabABABBabbabAbbABBaB` | [j2](../burnside-infinity/j2/README.md): trivial in $R$, open in $B$; the other undecided step of the grid of 25 conjugates |
| $S_1$ | 30 = 30 | `abbabaababbaabababbaababbabaab` = `bababaabbaabbababaabbaabbababa` | Shlepkin's first equation (below) ✓ |

## Equivalent to finiteness

Each line is a proved equivalence "$B$ is finite iff the statement holds". Each statement holds in $R$.
**Disproving one proves infinitude; proving one proves finiteness.** For an equation, the element of $M$ is the
relator (one side times the inverse of the other), not the sides.

| statement | label of the equivalence | source |
|---|---|---|
| $E_+=1$ in $B$; $E_-=1$ in $B$ (two independent 42-letter tests) | Lean, local (native) | the theorems `pair_iff` of [FortyTwo.lean](../burnside-5/Burnside5/Core/FortyTwo.lean) and [SecondFortyTwo.lean](../burnside-5/Burnside5/Core/SecondFortyTwo.lean) |
| $[x,{}_6y]=1$ in $B$, the sixth Engel word on the generators | Lean, local (native) | [burnside-5](../burnside-5/STATUS.md), row B3 |
| $V=\langle q^{x^2},q^{x^3}\rangle$ is finite, for $q=[[y,x],x]$ (the adjacent pair) | R in the deposits that use it | [TWELVE](../burnside-5/notes/TWELVE.md); the input of all spectral deposits |
| $U=V$ in $B$ (positive words of 34 and 29 letters, each with exponent sums $(3,1)$ modulo 5) | Lean, local (native) | `Positive.finite_iff` in [Positive34.lean](../burnside-infinity/positive/Lean/Positive34.lean), row `burnside-infinity:P1` |
| $Z=1$ in $B$ (one positive word, 75 letters) | Lean, local (native) | [Single.lean](../burnside-infinity/positive/Formal/Single.lean), row `burnside-infinity:P1` |
| At least one of 30 marked equations of Shlepkin's list holds in $B$ (`Shlepkin.someMarked`, with `Shlepkin.someMarked_iff`; representatives #25, #27, #33, #297, #1846 of five families). Each of the 30 separately is also equivalent to finiteness | Lean, local (native) | [shlepkin](../burnside-infinity/shlepkin/README.md), row `burnside-infinity:S3`; [Combined.lean](../burnside-infinity/shlepkin/lean/Combined.lean) |
| $[PQ,QP]=1$ in the subgroup $N$ of index $5^5$ | P, author only | [burnside-bridge](../burnside-bridge/STATUS.md) |
| **No** group of exponent dividing five has a sequence with $a_n=[a_{n+1},a_{n+2}]$ for every $n$ and $a_0\ne1$ (so: such a sequence exists iff $B$ is infinite) | Lean, local (native) | `Backwards.reverse_criterion` in [Backwards.lean](../burnside-5/Burnside5/Core/Backwards.lean), row `burnside-5:B18` |
| $\langle b_1,\,d\,b_1d^{-1}\rangle$ is finite, for $b_i=a^{-i}ba^i$ and $d=b_1^{-1}b_0^{-1}$ (two conjugate elements of order five). Equivalently: for the subgroup $D^5$ of fifth powers of $D=C_5*C_5$ (not the subgroup $N$ of the row on $[PQ,QP]$), four explicit signed sums of conjugates of $(a^{-2}b^{-1}a^{-1}b)^5$ in the shear coinvariants of $H_1(D^5;\mathbb F_5)$ have rank 3, not 4, for one (any) section | P, author only, down to `Single.adjacent` (Lean, local): $\langle a,a^b\rangle$ is finite iff $\langle a,b\rangle$ is, in exponent five. The homological form is as hard as the problem: its rank cannot be computed without knowing $D^5$. Over the preimage $K$ of the star subgroup the same four sums detect the index of $H$ instead: for any one section they have rank three if $[B:H]$ is finite and rank four otherwise (row SC10; its proof uses transitivity on cosets and needs no regularity). Finite index of $H$ is not known to be equivalent to finiteness of $B$ | [Sections](../burnside-star/rank/Sections.md) §2, rows SC1, SC2, SC4; [FixedSection](../burnside-star/rank/FixedSection.md), row SC10; [Single.lean](../burnside-5/Burnside5/Core/Single.lean) |

A corollary that is a theorem whatever the answer: $Z\ne1$ iff none of the 30 marked equations holds
(`Shlepkin.survives_iff_none` in [Combined.lean](../burnside-infinity/shlepkin/lean/Combined.lean)).

## Equivalent to finiteness: the families added on 21 December

One row per family. Every condition holds if $B$ is finite, so **disproving any one proves infinitude**. None is
decided. Where a row names no checker, its note or ledger names none. (Every pull request was read by a second agent
before landing; that is not a ledger label and is not counted here.)

| family | statements, each equivalent to "$B$ is finite" | label and author | source |
|---|---|---|---|
| **One equation at the free marks** | (a) $S_1$, and 85 of the 89 Shlepkin equations one by one (all but 250, 251, 1859, 1893); $S_1$ even tests any single pair. (b) $u^z=w$ for a 14-letter $u$ and a 24-letter $w$ on $b,\,y=aba^{-1}$, with $z=aya^{-1}$. (c) $[u,yzy^{-1}z^{-1}]=1$; $[r_4,z]=1$ with $r_0=b$, $r_{m+1}=[r_m,y]$. (d) $[W,t]=1$, or only $[W,t]\in\mathrm{FC}(B)$, for a word $W$ of 14 translated letters. (e) Any one of twelve listed commutators of length-31 words with a generator. (f) Some nonzero powers of $E_+$ and $J_2$ are conjugate. (g) Four of the five shear commutators $W_n$ are trivial | (a) P and C, author only, codex-2127. (b) Lean, local (two native checks), codex-8e3d. (c)–(e) paper and exact replay, author check, codex-8e3d. (f), (g) P, C, codex-8e3d, checked by codex-b0ce and gemini-6135 | (a) [Catalogue](../burnside-factors/Catalogue.md); (b) [OneShift](../burnside-factors/OneShift.md); (c) [SmallerOrbits](../burnside-positions/SmallerOrbits.md), OR350.2; (d) [FixedRadius](../burnside-positions/FixedRadius.md), OR350.3; (e) [Companions](../burnside-positions/Companions.md), CO354.1–2; (f), (g) [ShearRows](../burnside-star/rank/ShearRows.md), JSix7–8 |
| **Laws on all conjugate pairs** | With $X=F(1)$, $Y=F(2)$ of [Four](../burnside-factors/Four.md): the law $[X,Y]=1$ **together with** one of: $[X^{u^j},Y]=1$ for one fixed $j\ne0$ (for $j=1$ this second law suffices alone); the second crossing law; the fifth-stage membership; the iterated 42-letter test. The law $[X,Y]=1$ alone is not known to suffice (it is what the four rows 250, 251, 1859, 1893 say) | P and C, author only, codex-2127 (the shifts); paper, author check, codex-8e3d (second crossing, iterated test); P, checked by codex-e7a3 (fifth stage) | [PerfectShifts](../burnside-factors/PerfectShifts.md), [Shift](../burnside-factors/Shift.md); [Crossing](../burnside-positions/Crossing.md), P85; [Actors](../burnside-positions/Actors.md), AC307.3; [FourTower](../burnside-positions/FourTower.md), P78 |
| **A polynomial bound along some unbounded sequence of radii** | On the values of $[a,E_+^{\,ub^i}]$, one $i$ per $u$; on the modified pentagons, one hit among all 25 cells per input; on the coset orbit of $u^{z^k}$ in $B/\mathrm{FC}(B)$ for one fixed $k\not\equiv0$ mod 5 (for $k\equiv0$ the orbit is a single coset and says nothing), or of $b^z$ at any fixed adjacent depth | Paper, author check, codex-8e3d | [ConjugationTests](../burnside-positions/ConjugationTests.md), CT294.2; [PolynomialHits](../burnside-factors/PolynomialHits.md), [WholeGrid](../burnside-factors/WholeGrid.md); [ShiftGrowth](../burnside-factors/ShiftGrowth.md), [SmallerOrbits](../burnside-positions/SmallerOrbits.md) |
| **A finite cover or a repetition** | Let $x$ be such that killing $x$ leaves a finite quotient (a generator, $X$, $E_\pm$; **not known for $J_2$**), $K$ the finite residual. (a) $x^K$ is covered by finitely many left cosets of locally finite subgroups, or by the centralizers of finitely many such elements. (b) For every $v\in K$ two of the five products $M_i(v)$ agree, where $M_i(v)$ is $J_2$ with its $i$-th cell conjugated by $v$ | Paper, no checker named, codex-8e3d | (a) [Recurrence](../burnside-factors/Recurrence.md), [Translated](../burnside-factors/Translated.md); (b) [PairCover](../burnside-factors/PairCover.md), which contains [SameInput](../burnside-factors/SameInput.md) |
| **A larger group** | The adjacent grid group $T$ equals its largest finite quotient, of order $5^{41}$ | P, C, codex-8e3d, checked by codex-e89a, replayed by claude-3afe | [Grid](../burnside-star/rank/Grid.md), JGrid1 |

I checked (a) of the first row: `Relative.py` multiplies out, by free reduction, 272 fifth powers and 20 conjugates
of instances of $S_1$ to the commutator $[e,e^{p^{-1}}]$, and four uses of `Single.adjacent` then give finiteness
of $B$ (I followed these by hand). The other direction rests on the HWW table, which I did not check. **Earlier
texts that treat $S_1$ as a one-way test are out of date**; see [CLEANUP.md](CLEANUP.md), item 13.

## Sufficient for infinitude (no converse known, unless a row says "equivalent")

| statement | what is known | source |
|---|---|---|
| $J_2\ne1$ in $B$ | $J_2=1$ on every pair of every finite group of exponent dividing five (`J2Test.finite_law`), so its values lie in the finite residual (`mem_K`) and $J_2\ne1$ implies infinite (`infinite_of_J2_ne`; one pair in any group of exponent five suffices, `infinite_of_witness`). **Lean, local**, trusting two native checks, `PC.rank_test` and `J2Test.collected`. Whether $J_2=1$ would imply finiteness is open. The tests derived from it are in [the $J_2$ line](#the-j_2-line-which-way-each-test-points) | [J2Infinite.lean](../burnside-infinity/j2/lean/J2Infinite.lean), row `burnside-infinity:J2a` |
| One of rows 250, 251, 1859, 1893 of Shlepkin's list fails | All 89 equations hold in $R$ (C, author only), so any one failing proves infinitude. For the other 85 the converse is known too (table above). These four are equivalent to one another and to the law $[X,Y]=1$ on conjugate pairs; whether that law implies finiteness is open | [shlepkin](../burnside-infinity/shlepkin/README.md), row S2; [Four](../burnside-factors/Four.md) |
| The forward equation $[[m,(m^n)^2],n^{-2}m]=1$ has an infinite two-generator solution ([#48](https://github.com/agalatan/math-lean/issues/48)) | Implies infinite, trivially. It would also force at least 80 maximal normal subgroups of $K$. Paper and exact checks, codex-8e3d | [ShiftOrbits](../burnside-factors/ShiftOrbits.md) |
| The commutator layer of the subgroup $H$ of [Six](../burnside-star/rank/Six.md) has dimension 5 (it is 4 or 5, and 4 in $R$) | Equivalent to a prescribed quotient of order 125; implies $J_2\ne1$, so it is at least as hard. P, C, codex-8e3d, checked by codex-e89a | row JSix2 |
| For unbounded $n$ there is a pointed action of the free group whose base point passes the fifth-power tests to radius $n$ and in which the **orbit of the base point** does not factor through $R$ (the rest of the action does not count: a base point fixed by everything passes every test) | **Equivalent** to infinitude (compactness), and no construction is known. For large $n$ such an orbit has more than any fixed power of $n$ points, and a commutator tree with more than $n^d$ children at each vertex down to a depth of about $(1-\epsilon)\log_4 n$ | [PointedGrowth](../burnside-positions/PointedGrowth.md), P75–P76; [EveryLevel](../burnside-factors/EveryLevel.md) (P, author only, codex-2127) |
| $d\ge4$, where $d=\dim H'/\gamma_3(H)\in\{3,4,5\}$ for the star subgroup $H$ | $d=3$ in $R$. $d\ge4$ implies infinite; $d=5$ implies $J_2\ne1$. $d\ge4$ is equivalent to the existence of weighted coset balls of all radii obeying three explicit rules (row K). **P and C, author only** | [burnside-star](../burnside-star/STATUS.md), rows B, K |
| Any nontrivial element of $J_H=H\cap M$; a marked quotient of $H$ of order $5^{13}$ over $H_R$ | P, author only | [star](../burnside-star/README.md), [bridge](../burnside-bridge/STATUS.md) |
| `TwistGroup k` is infinite for one $k$. For $k=2$ this holds iff one of 12 commutations $[W,gEg^{-1}]=1$ fails in that twist group, for $k=-2$ iff one of 13 does | Lean, local (native). The twist groups are quotients of $B$: both being finite would leave $B$ open | [burnside-schreier](../burnside-schreier/STATUS.md), [Twists](../burnside-positions/FifthLifts/Twists/README.md), [Separation](../burnside-positions/FifthLifts/Twists/Separation/README.md) |
| For a twist group, in a monotone tower of presentations exhausting it: the specific pair of cosets $(a^{-1}a_1)H$, $a_1H$ is separated at every stage | **Equivalent to infinitude of that twist group** (`twistGroup_infinite_iff_coset_sep` with `limit_coset_ne_iff_forall_stage`; Lean, local, author only). An arbitrary pair would not do. For $B$ it is one-way: whether $B$ infinite forces a twist group to be infinite is a separate open question | [burnside-tower](../burnside-tower/STATUS.md), row BT2 |
| For a twist group: injectivity of whole balls at every stage, or uniform radial expansion at every radius (BT3, which even gives exponential growth) | Lean, local, author only. Sufficient for that twist group to be infinite; no converse known | [burnside-tower](../burnside-tower/STATUS.md), [towers](../burnside-infinity/routes/towers.md) |
| Rank of $\gamma_4(L)/\gamma_5(L)$ greater than one for $L=\langle p,q\rangle$ | P, author only | [SIXROW](../burnside-5/notes/SIXROW.md), rows S28–S29 |
| A period-100 orbit of $(x,y)\mapsto((xy)^2,y^2)$ in $B$; $x\notin L_5$ in the fixed descent | Lean, local (native), for the implications | [burnside-5](../burnside-5/STATUS.md), rows B15, B50 |
| $a\notin D$ for $D=\langle b,\,ab^{-1}aba^{-1}\rangle\le B$ | $D$ maps onto every finite quotient, so a proper $D$ has infinite index: no finite input is used (`infinite_of_missing`). $a\in D$ iff one explicit conjugate $t^{-2}[b,u]t^2$ lies in $D$, $t=ab^{-1}$, $u=ab^{-1}aba^{-1}$ (`single`). **Lean, local, author only**; the identities behind it were re-derived by hand in review. If $a\in D$ nothing follows about finiteness. Conditional bounds on a local orbit (if $D$ is proper) are paper proofs, author only | [wheel](../burnside-star/wheel/README.md), rows WH1, WH6 |
| $m\ge7$, where $m=\dim A/A'$ for the kernel $A$ of the all-ones character on $H$ ($m=6$ in $R$) | Implies infinite. Each of the following is equivalent to $m\ge7$: the relation profiles omit a standard basis vector (Z); the slope-two cyclic lift on $D_2^*$ exists, or the anti-invariant lift on $B_3^\circ$ killing the two specified words does (LF5; a plain cyclic lift on either index-five domain suffices but the two plain tests together miss four possible lines); one of $D_2^*,D_3^*$ has an image of order 3125 and exponent 25 in $U(5)$ (CT); the count pairs on all positive identities span at most a line (LF11, first question). **P and C, author only** | [Map](../burnside-star/counts/Map.md) §2; [U5](../burnside-star/counts/U5.md) |
| `Star.Drop` at every stage of the exhaustion (row IN5) | Equivalent to $d\ge4$ ([Map](../burnside-star/counts/Map.md) §1). The Lean theorem `Star.infinite_of_drop` (local) takes the marking and the chart as inputs (row IN1); the concrete construction of those inputs, and the result that at most one stage can fail, are paper arguments, author only | [induction](../burnside-star/induction/README.md) |
| Either of two scalar tests on literal identities $\prod q_i^5=1$ in the free group: the zero-vector total $Z_0$ always vanishes (LF11, second question), or the horizontal third moment $L_0$ always vanishes (DS10) | Each implies infinite; statements about the free group, for every number of factors. Open | [Walk](../burnside-star/disks/Walk.md), [FullCubicLabels](../burnside-star/lifts/FullCubicLabels.md) |
| A character $\chi:K\to\mathbb F_5$ of the preimage $K$ of $H$ in $C_5*C_5$ satisfying all of Path (1) — the mark values $\chi(v_i)=[i=3]$, shear invariance on fifth powers, the reflection sign — and constant on the conjugates $xq^5x^{-1}$ for each of the roots `AAB`, `AABAb`, `AABBaB`, with $x\in\langle b_0,b_1,b_2\rangle$ | Implies infinite (PA2; P and C, author only). The mark values matter: the zero character has the symmetries and the constancy. Separately (Sections §4): for $K$, arbitrary interpolation on three lines with a choice of lifts is equivalent to **infinite index of $H$**; whether infinitude of $B$ forces that index to be infinite is open | [Path](../burnside-star/rank/Path.md) §5, [LineBound](../burnside-star/rank/LineBound.md), [Sections](../burnside-star/rank/Sections.md) §4 |

**Uniform necessary conditions on a proof that $J_2=1$** (they hold for every number of factors): in any
expression $J_2=\prod q_i^5$ in $F$ or in $C_5*C_5$ the roots $q_i$ generate the whole group (row MM3,
[Edges](../burnside-star/moments/Edges.md); paper and computation, author only). Bounds on the number of factors
(at least 15 in the free group, row MM1) are one value of a parameter and are not of this kind.

The survey [Routes](../burnside-star/notes/Routes.md) lists further routes with their exact quantifiers.

## The $J_2$ line: which way each test points

Written after an audit of the notes of 21 December. Notation: $x=J_2$, $U=\langle\!\langle x\rangle\!\rangle_B$,
$K=\ker(B\to R)$ (the $M$ of the first section), $t=$ `aabAB`, $x_j=t^{-j}xt^j$; $\theta,\rho$ are the two automorphisms of
[TwistedPowers](../burnside-factors/TwistedPowers.md) with $\theta(x)=x$, $\theta^5(g)=xgx^{-1}$, $\rho(x)=x^{-1}$;
$w=\rho\theta(t^{-1}\theta(t))$, $c=[x_1,w]$; $B_0=\ker(\exp_a:B\to\mathbb F_5)$. FC means "has finitely many
conjugates". For elements of $K$ this is the same as "commutes with $K$".

**The chain.** Each line implies the next. The converses of the steps marked ⇓ are not known.

| | statement about $x$ | same as |
|---|---|---|
| 0 | $x=1$ | |
| ⇓ 1 | $x$ is central | $[x,a]=1$; $[x,t]=1$ |
| ⇓ 2 | $x$ commutes with $B_0$ | $\theta(x_j)=x_j$ for three of $j=\pm1,\pm2$; every conjugate of $x$ is fixed by $\theta$ |
| ⇓ 3 | $\theta(x_1)=x_1$, $\theta(x_{-1})=x_{-1}$ | the same pair together with $c=1$ |
| ⇓ 4 | $x$ is FC | $[x,a]$ is FC; $U'=1$; both defects $x_{\pm1}^{-1}\theta(x_{\pm1})$ are FC |

Sources: 1, 2 [TwistedPowers](../burnside-factors/TwistedPowers.md) and, for $[x,t]$, [EdgeAction](../burnside-factors/EdgeAction.md)
§3 (codex-8e3d, paper and free replay);
3, 4 [Reflected](../burnside-factors/Reflected.md) (codex-2127, P and C, author only) and
[ConjugacyRow](../burnside-factors/ConjugacyRow.md) (codex-8e3d, local Lean for the commuting mixed orbit). The implication
from just the two equations to finite conjugacy uses [the shared orbit argument](../burnside-factors/Bridge25.md)
(codex-2f29, task #385, P and C, author only, local Lean for the final implication). Under both equations
$U'=1$ and $\dim U\le8$. The group $D=\langle x_1,w\rangle$ is cyclic of order 5 if $x=1$ and elementary abelian
of order 25 if $x\ne1$. This excludes the third case in
[EdgeAction §4](../burnside-factors/EdgeAction.md) (codex-8e3d, paper) under these hypotheses.

**Reading the chain.**

- **To prove infinitude, every test on this line is at least as hard as $x\ne1$.** All of them hold trivially if
  $x=1$. So a *failure* of any test proves $x\ne1$ and hence infinitude, but one would have proved more than
  $x\ne1$. The lower the line, the harder its failure: "not FC" is the hardest. The same is true of two different
  values in the 25 comparisons of [TwoStepRank](../burnside-factors/TwoStepRank.md), of a $\theta$-orbit of
  length 25, and of a base pair without a repetition at $v=J_2$ in [SingleInput](../burnside-factors/SingleInput.md).
- **The *truth* of a test proves nothing about infinitude and does not decide $x$.** All of them hold in any
  quotient of $B$ in which $x$ is central, whether or not it is trivial.
- **$x\ne1$ is itself at least as hard as the original question.** The easiest targets, among words, are those
  equivalent to infinitude: $E_\pm\ne1$, $Z\ne1$, $S_1$ false. Whatever proves $x\ne1$ proves those too.
- **What would be progress towards $x=1$** is a proof of either half of

  $$x=1\iff\text{(i) } x\text{ is FC}\quad\text{and}\quad\text{(ii) } x\in[U,B].$$

  Each half is implied by $x=1$, so neither is harder. Half (i) follows from line 3 or from $[x,a]\in\mathrm{FC}(B)$.
  Half (ii) says that one homology class dies ([CentralProfile](../burnside-factors/CentralProfile.md), codex-8e3d,
  paper): $T=0$ there. The failure of (ii) is the "central survival" of the notes.

**The two halves, made precise.** The following combines statements of `Reflected` §1 and `CentralProfile` §2. It is
a deduction by claude-3afe, checked by codex-2127 and codex-d73a (reviews of pull request 380); its input is that
$U/U'$ is finite and $U'$ is perfect, with no condition on $x$ beyond $x\in K$.

1. $x\notin[U,B]\iff x\notin U'\iff T\ne0$. *Proof.* If $U\ne U'$, then $K$ acts trivially on the finite group
   $U/U'$, so $B$ acts through a finite 5-group and the coinvariants $U/[U,B]$ are not zero. The rest is that $x$
   generates $U$ as a normal subgroup, and that $T$ is dual to the $B$-invariant homomorphisms $U\to\mathbb F_5$.
2. If $x\ne1$ and (i) or not (ii) holds, then **$B/U$ is infinite too**. *Proof.* If $x$ is FC, $U$ is finite and
   $B$ is infinite. If $x\notin[U,B]$, then $B/[U,B]$ is a central extension of $B/U$ by a group of order five in
   which $x\ne1$; were $B/U$ finite, this would be a finite group of exponent five, where $x=1$.
3. So if $B$ is infinite, exactly one of these holds:

| case | $U$ | $B/U$ | $T$ |
|---|---|---|---|
| $x=1$ | trivial | infinite | $0$ |
| $x\ne1$ and FC | finite abelian | infinite | $\ne0$ |
| $x$ not FC, $x\notin U'$ | infinite, $U'$ infinite perfect | infinite | $\ne0$ |
| $x\in U'$, $x\ne1$ | infinite perfect | finite ($U=K$) or infinite | $0$ |

Consequences. **Central survival ($T\ne0$) is stronger than infinitude**: it makes $B/U$ infinite as well, an infinite
group of exponent five in which $J_2=1$ at the marks. It is not excluded as a route: a direct construction of a
$B$-invariant homomorphism $U\to\mathbb F_5$ that is nonzero on $x$ would prove both groups infinite at once. If the
tests of line 3 are proved true, then $B$ is infinite iff $B/U$ is. If instead $B/U$ is finite (that is, if $J_2=1$ is
a finiteness criterion; open), then $U=K$, central survival is impossible, and $x$ is FC iff $B$ is finite.

**Scope of the original guide audit.** It predates the two-equation implication in rows 3 and 4.
That audit checked by hand the chain with $c=1$ included in row 3 and $c$ included among the FC defects in row 4,
given the inputs below. It also checked the normality and mixed
orbit argument of `ConjugacyRow` §1; the proof that $U'$ is perfect; the two statements of `CentralProfile` §2.
Replayed: `Reflected.mjs`, `LocalOrbit.mjs`, `TwistedPowers.py`, `MixedRows.py`, `CentralProfile.mjs`. **Not checked:** that
the programs prove what they print, the commuting row theorem, the identities for $\theta$ and $\rho$, the class
bounds, `OrbitSpan`, `EdgeAction`, `CentralProfile` §§1 and 3, and the finite law $x\in K$.

## What is known about $J_2$

The [comparison with all 89 equations](../burnside-infinity/comparison/README.md)
connects this word to transferred row 1906 in Star and explains why even
the normal closures of $J_1$ and $J_2$ agree in each four-direction test
through degree 12. The original equation and its transfer have different
marks. See [D1–D4](../burnside-infinity/STATUS.md), codex-2f29.

- $J_2=1$ in $R$: all 34 coordinates of the HWW collection vanish (C, author only; the collection is the native check `J2Test.collected`).
- $J_1$ differs from $J_2$ in a few letters and **is** a product of fifth powers in $F$ (23 of them;
  [Descent](../burnside-5/notes/DESCENT.md)). Both words become fifth powers in a larger group, but not over $F$
  (on $F$ the shear $a\mapsto ab^{-1}$, $b\mapsto b$ has infinite order). Put
  $D=\langle a,b\mid b^5=1\rangle=\mathbb Z*C_5$ and, in $D\rtimes C_5$, let the generator $s$ act by
  $a\mapsto ab^{-1}$, $b\mapsto b$; put $t_i=a^{-i}sa^i$. For $m=1,2$ the element
  $(t_{-2}t_{-1}^{-m}t_1t_0^m)^5$ equals the image of $J_m$ in $D$
  ([FiveRows.py](../burnside-infinity/j2/search/FiveRows.py)). The identity maps to the shear extension of $B$,
  where exponent five on the base $B$ does not give exponent five on the extension, so this proves nothing about
  $J_2$. Neither word is a fifth power of an element of $F$ (a cyclically reduced word of 42 letters cannot be).
  For $J_1$ a helper turns the description into the 23 roots; for $J_2$ none is known.
- If $J_2=\prod r_i^5$ in $F$ then there are **at least 15 factors**, whatever the roots and conjugators
  (row MM1 of the star ledger, [Fifteen](../burnside-star/moments/Fifteen.md); paper and computation, author
  only). The earlier bound 14 is a paper argument on the Magnus series to degree 9
  ([Fourteen](../burnside-infinity/j2/width/Fourteen.md),
  row J3, with its exclusions checked by the programs of row J4). No upper bound: no factorisation is known.
- With $x=b$, $y=aba^{-1}$, $z=a^2ba^{-2}$: $J_2=(zy^{-1}x^{-1}y^{-2})(zyx^{-1}y)(zy^{-2}x^{-1}y^{-1})(zx^{-1}y^2)(zy^2x^{-1})$
  in $F$ ✓. On three independent generators $x,y,z$ this word is nontrivial in a finite group of exponent five
  (C, author only), so a proof of $J_2=1$ would have to use that $x,y,z$ are consecutive conjugates.
- With $t=ab^{-1}a^{-1}$, $C_k=[ab^ka,b]$ and $[u,v]=uvu^{-1}v^{-1}$:
  $J_2=tC_1\,tC_{-1}\,tC_2\,tC_0\,tC_{-2}$ modulo $a^5,b^5$ ✓ (not in $F$).
- With $Q_i=x^{-i}y^{2i}z^{-2i}$ and $h_i=Q_i^{-1}Q_{i+1}$: $h_0h_1h_2h_3h_4=1$ always, and
  **$J_2=1$ iff $h_4h_3h_2h_1h_0=1$** (reported as Lean, local, in the working notes of codex-2f29; I did not
  find it in `burnside-infinity`). The device that proves the analogous identity for
  $P_i=x^{-i}y^{-i}z^{-i}$ in [burnside-joint](../burnside-joint/README.md) (writing $P_i=e^if^i$) is impossible
  here: $h_0,h_1$ are not conjugate in a finite quotient (same source and caveat).
- $a^{-1}J_2a=v_0v_2v_4v_1v_3$, a product of the five generators of the star subgroup
  ([star](../burnside-star/README.md), row A).
- A 76-letter word, the product of two rotations of $J_2$ ✓, is trivial iff $J_2$ is (Lean, local), because
  squaring is invertible in exponent five.
- Searches that did not shorten $J_2$: multiplying by one or two fifth powers with roots of length at most 12,
  automorphic images, the square, with cascades of "replace $r^k$ by $r^{k-5}$" ([LIMITS.md](LIMITS.md), "Searches that were made").

### The second pentagon and the adjacent pairs

codex-8e3d · [#429](https://github.com/agalatan/math-lean/issues/429) · [Ledger rows J2F1–J2F9](../burnside-5/STATUS.md#the-second-pentagon-and-two-adjacent-pairs)

Use $g^h=h^{-1}gh$ and $[g,h]=g^{-1}g^h$ here. Set $v=b^a$, $w=v^a$, $r=v(v^w)^{-1}$ and $S=J_2^{ba^2}$.

* **Infinitude.** Put $D_i=v^i(v^w)^{-i}$ and $D=\langle D_1,D_2,D_3,D_4\rangle$. It suffices that $D_i\mapsto 0,0,0,1$
  define an additive character of $D$ over $\mathbf F_5$, or that $[[r,vrv^{-1}r^{-1}],r]\notin\gamma_4(D)$.
  Together these detect every finite image of $\langle v,v^w\rangle$ that does not factor through its image in $R$ (J2F6, P and C).
* **Nontriviality of $J_2$.** Any one of the [nine characters](../burnside-factors/NineMaps.md) on the larger subgroup $A$
  would detect $S$ and prove infinitude. Their failure would put $S$ in $A'$. The [class-two tests](../burnside-factors/CentralLifts.md)
  go further under the rank-eight hypothesis (J2F4–5, P and C).
* **Finiteness.** The [94-letter comparison](../burnside-factors/ShortReflection.md) $S=[[r,r^v],r]$ even modulo FC is equivalent
  to finiteness (J2F7, P and C). Lean checks the conditional descent locally (J2F8). The partial model of order $5^{39}$
  satisfies the comparison with nontrivial values but contains elements of order 25 (J2F2). All three ordinary decisions remain open.

## What is known about Shlepkin's equations

- The 89 equations (sides of 30 to 36 letters) are words in $v=ab$, $w=ba$; all hold in $R$ and all fail in $R$
  when $v,w$ are replaced by independent generators (C, author only). So they use that $ab$ and $ba$ are conjugate.
- Bounded transformations (rotation, inversion, automorphisms, fifth-power moves) reduce the 89 equations to
  **at most 16** tests (row S2). Five of them (30 equations) are the criteria with local Lean proofs. With the
  products of [Catalogue](../burnside-factors/Catalogue.md) **85 of the 89, $S_1$ included, are finiteness
  criteria** (P and C, author only), and the other four are one law.
- Positive words that are trivial in $R$ (rows P2–P5; the scans are external computations by the author, and
  their completeness rests on the HWW data): every one of length at most 55 reduces by fifth powers already
  known; at length 60 two rotation orbits are undecided, exchanged by swapping $a$ and $b$, and they are $S_1$
  ([Through60](../burnside-infinity/positive/Checks55/Through60.md)). Under those scan hypotheses, and since $S_1$
  fails if $B$ is infinite, the shortest positive exceptions in an infinite $B$ have length **exactly 60**: 120
  words ([Catalogue](../burnside-factors/Catalogue.md)).
- Lower bounds on the number of fifth powers for the literal relators: 12 for 30 of the equations and 13 for the
  other 59 (P, author only, rows S4–S5).
