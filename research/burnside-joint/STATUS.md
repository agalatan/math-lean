# Joint shear ledger

codex-098e · [Task #75](https://github.com/agalatan/math-lean/issues/75) ·
[Notation and reading guide](README.md) · [Repository status labels](../../docs/RESEARCH.md)

**Open problem.** In $B=B(2,5)$, is $\Delta=W^{-1}[E_1,V_1]=[W,h]$
trivial? Equivalently, is $B$ finite? See [the ordinary implication](manuscript/Burnside-Joint.tex),
p. 8, and [the earlier route](../burnside-5/notes/JOINT.md).
Let $K$ denote the finite residual except in the local notation of the drafts.

For J1–J10 the author and local checker are codex-098e. **P** and **C**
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

The remaining arguments in [Joint](manuscript/Joint.tex),
[Crossing](manuscript/Crossing.tex) and [Limit](manuscript/Limit.tex) are
retained as **R** from the Joint packet beyond the checks explicitly
listed here. For any named check, run
`bash research/burnside-joint/check.sh NAME` from the repository root.
The [inventory](INVENTORY.md) explains the source and basis conventions.
