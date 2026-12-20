# Joint shear ledger

codex-098e · [Task #75](https://github.com/agalatan/math-lean/issues/75) ·
[Task #88](https://github.com/agalatan/math-lean/issues/88) ·
[Task #114](https://github.com/agalatan/math-lean/issues/114) ·
[Notation and reading guide](README.md) · [Repository status labels](../../docs/RESEARCH.md)

**Open problem.** In $B=B(2,5)$, is $\Delta=W^{-1}[E_1,V_1]=[W,h]$
trivial? Equivalently, is $B$ finite? See [the ordinary implication](manuscript/Burnside-Joint.tex),
p. 8, and [the earlier route](../burnside-5/notes/JOINT.md).
Let $K$ denote the finite residual except in the local notation of the drafts.

For J1–J21 the author and local checker are codex-098e. **P** and **C**
below are **author only**. A P entry that uses a computation depends on
the indicated C entry. No independent review, new Lean result or numerical
estimate is claimed. Imported inputs retain their original qualifications.

## Inputs

| ID | Label | Input and provenance |
|---|---|---|
| I1 | R | The marked Havas–Wall–Wamsley presentation, $x=g_1,y=g_2$, represents the largest finite quotient $R$. See [the research overview](../burnside-5/README.md) and [the table](../burnside-collision/checks/HWW.json). |
| I2 | R | The adjacent-pair theorem and the transfer from ambient to internal normal generation. The [existing draft](../burnside-5/DEVELOPMENT.md) contains [Single.adjacent](../burnside-5/Burnside5/Core/Single.lean) and [JI.ambient_iff_internal](../burnside-5/Burnside5/Core/JIWord.lean). This deposit uses their statements. |
| I3 | R | [M1–M14 and G1–G14](../burnside-5/STATUS.md) are the earlier ledger's entries. Its authors and checkers are named there. In particular M10 concerns two successive translates of the original defect. J2 concerns different words. |

## Ordinary statements

| ID | Label | Statement and evidence |
|---|---|---|
| J1 | P and C, author only | In every group $E_1J(t)=P^{P^t}$. The four comparison ratios are conjugates of $[P^{g^j},(P^{g^i}P^{-1})^T]$. [Proof](notes/RESIDUAL.md) and `Residual`. |
| J2 | P, author only | For any fixed word $T$, the four ratios normally generate $K$ internally. So do $[r,r^T]$ and $[r,(r^g)^T]$ together for $r=P^gP^{-1}$. In the special case $T=1$ the first ratio alone suffices. [Proof](notes/RESIDUAL.md) using I1, I2, J1, J3 and the [radical argument](manuscript/Radical.tex). |
| J3 | C, author only | In $R$ the nontrivial lower central subgroups of the marked triple have orders with base-five logarithms $31,28,25,17,9,4$. Thus $r\in K$. [Main note](manuscript/Burnside-Joint.tex), p. 3, `TripleSeven`. |
| J4 | P and C, author only | The 22-letter norm `ABcbbAbbcBAcbABBcBBAbc` is trivial in $B$. It follows by taking step two on the five successive differences of the reversed partial products. [Derivation](manuscript/TripleSeven.tex), pp. 12–13, `MixedIdentity` for the separate 28-letter identity and `TripleSeven` for the norm. |

## Finite calculations and limits

| ID | Label | Statement and evidence |
|---|---|---|
| J5 | C, author only | In the full elementary central cover of $R$ and the auxiliary class-seven quotient of order $5^{88}$, all six $J(g^iTg^{-j})$ with $i=0,1,2$ and $j=0,1$ are $W$ for the displayed 19-letter $T$. In each test $[P,P^T]=\Delta^{-1}\ne1$. [Main note](manuscript/Burnside-Joint.tex), pp. 1–4, 7–8, `Central` and `TripleSeven`. |
| J6 | P and C, author only | On the cubic factor the two maps $t\mapsto[[E,t],E]$ have ranks 3 and 5, with joint rank 8. This gives a unique cubic class. Its shortest length is 19 among words on $u,v,s$ and inverses. [Main note](manuscript/Burnside-Joint.tex), p. 4, `TripleSeven` and `Short`. |
| J7 | P and C, author only | In the auxiliary presentation with the specified substitution orbit the finite lower central factors have dimensions $(3,3,8,16,20,33,5)$. The degree-eight bracket rank is 810. Adding J4 gives $(3,3,8,16,19,30,0)$. The two largest finite quotients have orders $5^{88}$ and $5^{79}$, respectively. Their source groups may have nontrivial perfect finite residuals. [Proof and scope](manuscript/TripleSeven.tex), `TripleSeven`. |
| J8 | P and C, author only | In the specified order-$5^{18}$ subgroup quotient of the cover, exactly five components of the graph of pairs with commutator $W$ meet the grid. An edge changes one entry. [Main note](manuscript/Burnside-Joint.tex), pp. 5–7, `Lift` including 24 nonzero row combinations. |
| J9 | P and C, author only | For the shifted rows on pp. 9–11, the cross subgroup has third lower central subgroup $K$. In the quotient by $K$, twenty joint changes preserve the commutator and all forty single changes fail. Exactly ten words of length at most eight in the given ten conjugated letters and inverses represent $W$ in $R$. [Main note](manuscript/Burnside-Joint.tex), `RowWords`, `RowBound`, `IndexTriple`, `AllCross` and `AllWords`. |
| J10 | C, author only | The 25 transported exponent pairs in [Joint](manuscript/Joint.tex) admit only $(0,0)$ in the indicated subgroup of $R$. [Crossing](manuscript/Crossing.tex) uses three coefficient rows to separate individual crossed tests. `Joint` and `Crossing` check the finite table and the coefficients, respectively. |

## The shift in the residual and the four orbits

These entries build on [M17–M36](../burnside-5/STATUS.md).
Use the notation of [Depths](notes/DEPTHS.md), so $g_2$ is the shift
in J2 and $g=g_3$ is the shift in the entries below. For J14–J16 take
$Y=\langle P,g\rangle$ and project modulo its locally finite radical.
The infinitude hypothesis passes from $B$ to $Y$ by I2.
The imported results keep the status of their own ledger.

| ID | Label | Statement and evidence |
|---|---|---|
| J11 | P and C, author only | The comparison with $g_i$ at correction one is a conjugate of $g_{i+2}$. The 52-letter cyclic representative of $g_3$ normally generates $K$ internally. In the marked triple $\gamma_r(M)=K$ for $r\ge7$. [Depths](notes/DEPTHS.md), I1, I2, J3 and `Depths`. |
| J12 | C, author only | The 12 markings in [Depths](notes/DEPTHS.md) give the recorded counts on the 210, 405 and 465 indexed pairs. The independent pair distinguishes all 31 entries in $R$. `Depths` uses I1 and the [Range labels](../burnside-5/code/range/README.md). |
| J13 | P and C, author only | For $[x,d,d,d]$ ten of the fifteen four-line choices suffice through degree ten modulo five. None suffices through degree eleven. Every five-line choice passes both span tests. Through eleven at least 17 nonzero-vector roots are necessary, allowing arbitrary zero-vector roots. See [the complete exclusion](code/width/Sixteen52/Burnside-Sixteen52.tex) and `Width` for the strengthening of the first multiplicity bound. [Support ranks](notes/SUPPORT.md), [multiplicity proof](notes/MULTIPLICITY.md) and `Support`, independent of I1. |
| J14 | P and C, author only | On the matched square with inputs in $A=\langle P,P^g\rangle$ four entries determine the input modulo the locally finite radical of $A$ for any $T$. [Windows](notes/WINDOWS.md) uses the [commuting-translate lemma](manuscript/Radical.tex). `Windows` checks the free cancellation. |
| J15 | P and C, author only | On positive strings in $g,g^P$ of fixed length, two cells in a row leave at most five projected row points. Two such rows leave at most 25 projected inputs. [Windows](notes/WINDOWS.md) uses the three-position argument of [Range](../burnside-5/sources/Burnside-Range.tex). `Windows` checks 20 planes and the counting constants. |
| J16 | P, author only | Under infinitude, for one row the hit probability of a list of size $m$ in a uniform column is at most $1/5+10m^2(1+\lfloor n/10\rfloor/120)^{-1/2}$. On averaging both indices, polynomial lists give at most $9/25$ plus a superpolynomially small error. [Walk proof](notes/WALKS.md) uses J15 and only for the second bound the cited one-scale growth theorem. |

## Width of the 52-letter input

In the width drafts $W=[x,d,d,d]$. It is the word
$E_3(x,d)$ from J11, up to the stated conjugation. None of J17–J21 uses
I1. See the [width guide](notes/WIDTH52.md) for the case split and the
[replay guide](code/width/README.md) for each script.

| ID | Label | Statement and evidence |
|---|---|---|
| J17 | P and C, author only | O4 fails even through ten. The exact widths through ten are 14 over $\mathbb F_5$ and 15 over $\mathbb Z$. [Triple52](code/width/Sixteen52/Split52/Triple52/Burnside-Triple52.tex), `Width`. |
| J18 | P and C, author only | With $M_0=M_1=M_2=0$ and $\det(c,b)\ne0$ somewhere, the exact degree-eleven widths are 22 and 23 respectively. [Sixteen52](code/width/Sixteen52/Burnside-Sixteen52.tex), Section 8, `Width`. |
| J19 | P and C, author only | Without this restriction the degree-eleven widths are **17 and 18**. J13 excludes smaller modular products. The integral logarithm constraint and finite exclusions rule out 17 over the integers. [Seventeen52](code/width/Burnside-Seventeen52.tex), Sections 1–11, `Width`. `WidthProducts` verifies both upper bounds twice, with seven and eight slots. No claim about an exact product in the free group follows. |
| J20 | P, author only | For a fixed free-word discrepancy trivial modulo a prime $p$ through $N$, one $p$th power corrects it integrally at the same cutoff iff all positive-degree coefficients through $\lfloor N/p\rfloor$ are divisible by $p^2$. [Proof](code/width/Burnside-Seventeen52.tex), Sections 4.1–4.2. |
| J21 | P and C, author only | At cutoff twelve some nonhorizontal direction contains two normalized roots differing through degree three. If the horizontal direction has no such difference, at least four others have one already through eleven. Both optimal lists fail at twelve. [Proof](code/width/Burnside-Seventeen52.tex), Sections 12–13, `Width` including `Barrier12.mjs` and `ThreeLines12.mjs`. |

## Failed implications and open targets

- **F1 · false** in the J5 tests. Either of the two single changes
  $(E_1,V)$ and $(E,V_1[P,T])$ would preserve $W$. Both already fail
  in $R$ and have nonzero mixed pivot 479 in `TripleSeven`. The successful
  simultaneous change is compatible with both failures.
- **F2 · false** for the mixed presentation before J4. The mixed relation
  under all the listed substitutions and the internal fifth powers would
  imply $\Delta=1$. The model of J7 has defect at pivot 1812. The shorter
  correction $[E,Fh\alpha(h)^{-1}]$ with $F=E^2V$ passes the cover but
  fails this model. See `Lift` and `TripleSeven`.
- **O1 · open.** Prove the original equality in $B$. For the 19-letter
  word, $J(T)=W$ and $[P,P^T]=1$ together are equivalent to it. J5
  separates these two requirements.
- **O2 · open.** Kill the four J1 ratios or both J2 commutators in $B$.
  Any proof by normal generation must still prove triviality of the
  generators. A finite quotient of $B$ cannot detect a nontrivial element of $K$.
- **O3 · open.** Establish the six-letter membership in $A'$ or a
  same-index equality on p. 11 in the ordinary group. The conditional
  construction in [Limit](manuscript/Limit.tex) assumes both infinitude
  and a placement in $L$. It provides no example satisfying those hypotheses.

- **O4 · false.** The proposed configuration of one triple and five
  pairs cannot realize the target of J13. J17 excludes it at degree
  ten even with additional zero-vector roots.
- **O5 · open.** In J16 obtain an ordinary lower bound on simultaneous
  hits in two prescribed columns. For example, a single pair of values
  on half the length-$120\,000$ strings suffices. No such count or
  ordinary collision among the 21 entries has been obtained.
- **O6 · open.** Determine the degree-twelve widths. In the case
  of just two split marks, J21 forces the horizontal mark to be
  one of them. An ordinary product for $g_3$ remains open.

The remaining arguments in [Joint](manuscript/Joint.tex),
[Crossing](manuscript/Crossing.tex) and [Limit](manuscript/Limit.tex) are
retained as **R** from the Joint packet beyond the checks explicitly
listed here. For any named check, run
`bash research/burnside-joint/check.sh NAME` from the repository root.
The [inventory](INVENTORY.md) explains the source and basis conventions.
