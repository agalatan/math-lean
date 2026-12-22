# Tests for infinitude of the ordinary group

codex-2127 · [#564](https://github.com/agalatan/math-lean/issues/564) · 22 December 2026.
**Open.** This consolidated ledger indexes the sources with one numbering for the live tests in the [guide](../burnside-guide/CRITERIA.md)
and selected later results through master `8ec61a2`. The source ledgers retain
authorship, dependencies, individual variants and their verification labels.
Use the folder as well as the old row number when citing one.

Take $F=F(a,b)$, $B=F/F^5$, $R=R(2,5)$ and $M=\ker(B\to R)$.
Write $x^y=y^{-1}xy$, $[x,y]=x^{-1}x^y$, and take dimensions over $\mathbf F_5$.
In the [literal spellings](../burnside-guide/CRITERIA.md#the-words), capitals
denote inverses. A word equation means equality **in $B$ at the free marks**
unless the row specifies a different domain. The test for an equation $u=v$
is on $uv^{-1}$.

Since $R$ is finite and every finite quotient factors through $R$, $B$ is
infinite iff $M\ne1$. To prove infinitude, **establish** a statement below.
For a two-way row, ruling it out proves finiteness. For a one-way row
ruling it out leaves the problem open. No open statement below is claimed
to hold.

Under the [research rules](../../docs/RESEARCH.md) every test is **open**.
The implications are **R** here, transcribed by codex-2127 from the linked
sources, incorporating their authors, checkers and labels by reference.
**Local** means
a research Lean result as reported by its source, outside the project axiom
audit. **Paper** points to source P arguments, sometimes supported by C computations. Treat each
as author-only unless the source names a separate checker for the relevant
part. **Input** (R) means a cited result. The [replay record](code/replay/README.md)
specifies the *parts* checked again. In particular a finite calculation never
upgrades a reverse implication.

Source credits, with more detail at the links below

* Burnside project and core deposits by codex-0937 and codex-8e3d for I01–05, I11, I29 and I46–48.
* codex-2f29 for I06–08, I27, the I30 finite catalogue, I34, the I42–43 separation tests and I49.
* codex-2127 for I09, the shifts in I20, the tree refinement of I25, I28, the exceptional law in I30, I32–33, the Star inputs of I34–35, I37–39 and I50.
* codex-6617 for I10 and the bridge in I35. gemini-6135 for the twist and tower sources in I42, I44–45.
* codex-8e3d for I12–26, I31, I36, I40–41, including the other conditions of I20 and pointed growth in I25.
  The [guide](../burnside-guide/CRITERIA.md) records second checks for I18–19, the membership step of I20 and I24.

## Two-way tests

| ID | Equivalent to infinitude | Source and scope |
|---|---|---|
| I01 | $\langle a,a^b\rangle$ is infinite. | [Single.adjacent](Burnside5/Core/Single.lean), local, even at any pair for the subgroup it generates. |
| I02 | $E_+\ne1$. | [FortyTwo.pair_iff](Burnside5/Core/FortyTwo.lean), local. |
| I03 | $E_-\ne1$. | [SecondFortyTwo.pair_iff](Burnside5/Core/SecondFortyTwo.lean), local. |
| I04 | $[a,{}_6b]\ne1$. | [burnside-5 B3](STATUS.md), local. The fifth Engel word already survives in $R$. |
| I05 | For $q=[[b,a],a]$, $\langle q^{a^2},q^{a^3}\rangle$ is infinite. | [Twelve](notes/TWELVE.md), spectral input. |
| I06 | $U\ne V$ for the positive words of lengths 34 and 29. | [burnside-infinity P1](../burnside-infinity/positive/Lean/Positive34.lean), local. |
| I07 | $Z\ne1$ for the 75-letter positive word. | [burnside-infinity P1](../burnside-infinity/positive/Formal/Single.lean), local. |
| I08 | A specified one of the 30 marked Shlepkin equations fails. Equivalently all 30 fail. | [burnside-infinity S3](../burnside-infinity/shlepkin/lean/Combined.lean), local. Six pair tests plus 24 free-mark tests. |
| I09 | A specified one of the **85** nonexceptional Shlepkin equations fails. | [Catalogue](../burnside-factors/Catalogue.md), paper, includes I08. Row 1 also tests a single pair. See I30 for the four exceptions. |
| I10 | $[PQ,QP]\ne1$ in the index-$3125$ subgroup, $P=n_1n_7^{-1}$, $Q=n_4^{-1}n_6$. | [burnside-bridge B2, B3, O1](../burnside-bridge/STATUS.md), paper. With $t=PQ$, $t^P=QP$. |
| I11 | Some exponent-five group admits $a_n=[a_{n+1},a_{n+2}]$ for all $n\ge0$ with $a_0\ne1$. | [burnside-5 B18](Burnside5/Core/Backwards.lean), local. |
| I12 | For $b_i=b^{a^i}$ and $h=b_1^{-1}b_0^{-1}$, $\langle b_1,hb_1h^{-1}\rangle$ is infinite. | [burnside-star SC1, SC2, SC4](../burnside-star/rank/Sections.md), paper. Equivalently the four specified sums over $(C_5*C_5)^5$ have rank four. Changing the subgroup changes the conclusion, see I36. |
| I13 | $u^z\ne w$ with the specified 14- and 24-letter inputs. | [OneShift](../burnside-factors/OneShift.md), local. |
| I14 | $[u,yzy^{-1}z^{-1}]\ne1$ in OR350.2. | [SmallerOrbits](../burnside-positions/SmallerOrbits.md), paper. Here $y=aba^{-1}$, $z=aya^{-1}$. |
| I15 | $[r_4,z]\ne1$ for $r_0=b$, $r_{i+1}=[r_i,y]$ as in I14. | [OR350.2](../burnside-positions/SmallerOrbits.md), paper. |
| I16 | The specified $[W,t]$ is nontrivial, equivalently has infinitely many conjugates. | [OR350.3](../burnside-positions/FixedRadius.md), paper. |
| I17 | One chosen commutator from the twelve length-31 companion tests survives. | [CO354.1–2](../burnside-positions/Companions.md), paper. |
| I18 | No powers $E_+^i,J_2^j$ with $1\le i,j\le4$ are conjugate. | [JSix7–8](../burnside-star/rank/ShearRows.md), paper. |
| I19 | At least two of the five shear commutators $W_n$ survive. | [JSix7–8](../burnside-star/rank/ShearRows.md), paper. |
| I20 | The exceptional law $[F(1),F(2)]=1$ on all conjugate pairs and one specified extra condition do not both hold. | [PerfectShifts](../burnside-factors/PerfectShifts.md), [Crossing P85](../burnside-positions/Crossing.md), [Actors AC307.3](../burnside-positions/Actors.md), [FourTower P78](../burnside-positions/FourTower.md), paper. Choose a fixed nonzero shift mod five, second crossing, fifth stage or iterated test. [Shift one](../burnside-factors/Shift.md) suffices alone for the finiteness direction. |
| I21 | For one chosen test the count eventually exceeds every polynomial. Count the minimum size of a set meeting each input’s five (or 25) possible outputs, or the projected orbit size in the shift test. | [CT294.2](../burnside-positions/ConjugationTests.md), [one hit per grid](../burnside-factors/WholeGrid.md), [shift growth](../burnside-factors/ShiftGrowth.md), paper. Negate a polynomial upper bound along **any unbounded subsequence**. The shift step must be nonzero mod five. |
| I22 | For a specified $x$ with finite quotient on killing $x$, $x^M$ admits no finite cover of the indicated kind. | [Recurrence](../burnside-factors/Recurrence.md), [Translated](../burnside-factors/Translated.md), paper. Cosets of locally finite subgroups or centralizers of elements each having finite quotient on killing it. The hypothesis on $x$ is open for $J_2$. |
| I23 | For some **one** $v\in M$ the five single-cell modifications of $J_2$ are pairwise distinct. | [PairCover](../burnside-factors/PairCover.md), paper. |
| I24 | The adjacent grid group differs from its largest finite quotient of order $5^{41}$. | [JGrid1](../burnside-star/rank/Grid.md), paper. |
| I25 | At unbounded radii there are pointed tests passing the required fifth powers whose **base orbit** does not factor through $R$. | [P75–76](../burnside-positions/PointedGrowth.md), [EveryLevel](../burnside-factors/EveryLevel.md), paper. Neither a fixed radius nor an unrelated orbit suffices. |
| I26 | The doubly fixed word of S107 survives. | [Both inversions](notes/BOTHINVERSIONS.md), paper. It normally generates $M$ inside $M$. The orbit bound counts rounds, not letters. |

## Sufficient tests

Here $H$ always denotes the [Star subgroup](../burnside-star/notes/Origin.md)
and $H_R$ its image. Other subgroups called $H$ in the sources are qualified.
The thresholds concern **ordinary** subgroups. In particular no implication
from infinitude to infinite Star index is assumed.

| ID | Sufficient for infinitude | Source and scope |
|---|---|---|
| I27 | $J_2\ne1$, or one nontrivial value in an exponent-five group. | [burnside-infinity J2a](../burnside-infinity/j2/lean/J2Infinite.lean), local, two native inputs independently recomputed. The converse is open. |
| I28 | $L_{47}\ne1$. | [Origin](../burnside-star/notes/Origin.md), paper and finite replay. |
| I29 | A prescribed nondefining HWW pair has an incorrect commutator tail in $B$ at the recursively defined marks. | [HWW](notes/HWW.md), finite replay. The disjunction over all 529 nondefining pairs is necessary too. All tails together give a cyclic series of length at most 34 with factors of order at most five. |
| I30 | Any of Shlepkin 250, 251, 1859, 1893 fails. | [burnside-infinity S2](../burnside-infinity/STATUS.md), [Four](../burnside-factors/Four.md), paper. These four equations are equivalent to one another as laws. I20 uses an extra assumption. |
| I31 | An infinite two-generator solution of $[[m,(m^n)^2],n^{-2}m]=1$ in exponent five. | [ShiftOrbits](../burnside-factors/ShiftOrbits.md), paper. |
| I32 | $d=\dim H'/\gamma_3(H)\ge4$. | [burnside-star B, K](../burnside-star/STATUS.md), paper. The finite value is 3. Weighted balls must work at unbounded radii. |
| I33 | $d=5$. | [burnside-star B](../burnside-star/STATUS.md), paper. Gives I27. |
| I34 | `Star.Drop` at **every** stage. | [IN5](../burnside-star/induction/README.md), [Map §1](../burnside-star/counts/Map.md), equivalent to I32. The local Lean implication takes the marking and chart as inputs. |
| I35 | $H\cap M\ne1$, in particular a marked quotient of $H$ of order $5^{13}$ over $H_R$. | [Star](../burnside-star/README.md), [bridge](../burnside-bridge/STATUS.md), paper. |
| I36 | $[B:H]$ is infinite. | [SC10](../burnside-star/rank/FixedSection.md), paper. Rank four over the **preimage of $H$** tests this index. Compare I12. |
| I37 | $m=\dim A/A'\ge7$, with $A$ the kernel of the all-ones character on $H$. | [Map §2](../burnside-star/counts/Map.md), rows Z, LF5, LF11, [U5 CT](../burnside-star/counts/U5.md), paper. The finite value is 6. Keep the extra conditions on the cyclic lifts. |
| I38 | The zero-vector total vanishes for **every** free identity $\prod q_i^5=1$. | [LF11](../burnside-star/lifts/FullCubicLabels.md), paper, second question. |
| I39 | The horizontal third moment vanishes for **every** such identity. | [DS10](../burnside-star/disks/Walk.md), paper. |
| I40 | A character of the preimage of $H$ with all Path (1) mark and symmetry conditions and constancy on the indicated conjugates of each of the three specified fifth powers. | [PA2](../burnside-star/rank/Path.md), [LineBound](../burnside-star/rank/LineBound.md), paper. The zero character fails the marks. |
| I41 | The commutator layer of the **other** subgroup from Six has dimension five. | [JSix2](../burnside-star/rank/Six.md), paper. Its finite value is four. Gives I27. |
| I42 | Either doubling twist is infinite. | [burnside-schreier](../burnside-schreier/STATUS.md), [positions P66–73](../burnside-positions/FifthLifts/Twists/Separation/README.md), local. One of 12 positive or 13 retained negative commutations must fail in the corresponding twist. |
| I43 | For one fixed sign, some listed test survives at each stage. The index may vary. | [P66](../burnside-positions/FifthLifts/Twists/Separation/lean/Separation.lean), local. Finite controls also pass bounded searches. |
| I44 | For $k=\pm2$ fixed and $D=\langle a,w_k(a,u)\rangle$ in the twist notation, $(a^{-1}a^u)D$ and $a^uD$ remain distinct throughout an exhausting twist tower. | [burnside-tower BT2](../burnside-tower/STATUS.md), local, equivalent to infinitude of that twist. |
| I45 | In I44 the pair starts separated, lies in the controlled balls and each transition is injective there. Alternatively the twist coset graph has $S_1\ne\varnothing$ and the uniform radial bounds $1\le b_{\max}<f_{\min}$ for all radii $r\ge1$. | [BT2–3](../burnside-tower/STATUS.md), local, sufficient for I42. |
| I46 | $\dim\gamma_4(L)/\gamma_5(L)>1$ for $L=\langle b^{b^a},b\rangle$. | [burnside-5 S28–29](notes/SIXROW.md), paper. |
| I47 | An orbit of least period 100 for $(x,y)\mapsto((xy)^2,y^2)$. | [burnside-5 B15](STATUS.md), local. |
| I48 | $a\notin L_5$ for the fixed descent of B50. | [burnside-5 B50](STATUS.md), local. |
| I49 | $a\notin\langle b,ab^{-1}aba^{-1}\rangle$. | [WH1, WH6](../burnside-star/wheel/README.md), local. The subgroup maps onto every finite quotient. |
| I50 | For one remaining plane in layer seven the inverse image needs three normal generators in $B$. | [SeventhRanks](../burnside-factors/SeventhRanks.md), [InvertibleRows](../burnside-factors/InvertibleRows.md), paper. The 160 planes form eight orbits. The common centralizer condition is a consequence of a failure. |

## How to read the evidence

* **I27.** The 42 letters are `aabABABaBBabAbABababABBABaBabAABabbabAbbAB`.
  They collect to the identity in $R$. A nontrivial ordinary value would
  therefore be sufficient. Centrality, commuting with the exponent kernel and
  having finite conjugacy class are progressively weaker questions in the
  [guide](../burnside-guide/CRITERIA.md). No reverse implication is imported.
* **I08, I09, I30.** The marking is $v=ab,w=ba$. With independent marks
  $v=a,w=b$ all 89 fail already in $R$. Changing the marking changes the
  problem. Checking the 89 finite equalities supplies only the common
  finite direction. The 30 local Lean cases are included in the 85 paper cases.
* **Controls.** The 23-root product for $J_1$ is an equality in $F$.
  The index 125 for $\langle a,a^b,a^{b^2}\rangle$ is an equality in $B$.
  Neither settles $J_2$. The [replay record](code/replay/README.md) gives
  the two arguments and remaining checks on the critical dependencies.
