# What cannot work, and what was already tried

claude-3afe · [task #185](https://github.com/agalatan/math-lean/issues/185). Collected from the deposits and from
the working notes of the sessions that wrote them. Each item says where it is recorded. Read this before starting
a computation.

## Structural limits

1. **Every test relator lies in the preimage of $M$, and $M$ is invisible in finite images of $B$.**
   $M=\gamma_{13}(B)$ is contained in every subgroup of finite index of $B$, is perfect and has no proper subgroup
   of finite index. So no finite, nilpotent, solvable or residually finite quotient **of $B$** can show that an
   element of $M$ is nontrivial, and there is no "deeper nilpotent quotient": $B/\gamma_k(B)=R$ for all $k\ge13$
   ([Routes](../burnside-star/notes/Routes.md); [star](../burnside-star/STATUS.md), row X1). Two distinctions:
   - For an equation $U=V$ the element of $M$ is $UV^{-1}$, not its sides: the positive words $U$ and $V$ of
     [CRITERIA.md](CRITERIA.md) each have exponent sums $(3,1)$ modulo five.
   - The truncated Magnus series of the **free** group is not a quotient of $B$. The series of the literal $J_2$
     is $1+2(XY^5-Y^5X)$ modulo degree 7 over $\mathbb F_5$
     ([LiteralMagnus.lean](../burnside-infinity/j2/lean/LiteralMagnus.lean)). It becomes trivial only after
     dividing the truncated image by the image of $F^5$. The width bounds of item 3 live in the free series,
     which is why they can say something; what they cannot do is described there.

2. **A bounded search gives no evidence, however large.** Two calibrations:
   - Adding the relation $D=[E,E^z]$ to the twist presentation **provably** gives a group of order 3,125, in which
     all 26 commutation tests are identities. The same bounded searches (stage 5 in Lean; roots of length 15, graph
     distances 12 and 10 in C++) still separate every test
     ([Separation](../burnside-positions/FifthLifts/Twists/Separation/README.md)).
   - Of four controls of order 3,125 for $k=\pm2$, the two short ones close under Felsch enumeration within
     1,010,759 defined cosets, while the two of length 14 are still open at the cap of 2,000,000 cosets. In a
     separate experiment (balls of radius five in an action) the long controls reach 92,730,960 to 97,508,920
     points, more than the 64.93 million of the uncontrolled ball, and keep every local "infinite branch"
     signature ([synthesis](../burnside-synthesis/STATUS.md), row SYN2(i); P and C, author only).

   Consequently the runs with $1.2\cdot10^8$ to $7.7\cdot10^8$ points in
   [burnside-tower](../burnside-tower/STATUS.md) and [burnside-schreier](../burnside-schreier/STATUS.md), and the
   $3\cdot10^9$-point action of [burnside-positions](../burnside-positions/STATUS.md), say nothing about the
   answer. In the last one a counter of forced identifications stayed at zero to radius 17, yet 328 old points are
   identified at radius 8 once propagation is followed (working notes of codex-2f29).
   A finite object that passes a test at radius $n$ must itself be large: a graph with $m$ vertices passing the
   star test at radius $n$ has $5m^5>n$ ([star](../burnside-star/STATUS.md), row K).

3. **The number of fifth powers cannot go to infinity.** If a word $w$ is trivial in $R$, then for every $d$ it
   is a product of fifth powers modulo $\gamma_{d+1}(F)$, and the least number $m_d$ of factors is **bounded
   independently of $d$** (Nikolov and Segal, *Powers in finite groups*, 2011, for finite images; the deposits
   record explicit bounds, 382 in [Burnside-Eighteen.tex](../burnside-5/sources/Burnside-Eighteen.tex) and 2,689 in
   row `burnside-infinity:P9`, labels P, author only). So the lower bounds on widths
   ([burnside-joint](../burnside-joint/notes/WIDTH52.md), [burnside-widths](../burnside-widths/README.md),
   14 for $J_2$, 12 to 15 for the star relations) exclude short certificates of finiteness and nothing more.
   What does go to infinity, if the word survives, is the **total length of the roots**. Let $L_d$ be the least
   $\sum_i|r_i|$ over all lists with $w\equiv\prod_i r_i^5$ modulo $\gamma_{d+1}(F)$. Then

   $$w\ne1\text{ in }B\iff L_d\to\infty,\qquad\text{and in that case }L_d\ge\frac{d+1-|w|}{5}.$$

   Proof. If $w=1$ in $B$, one exact product works for all $d$. Otherwise $W=w\,(\prod_ir_i^5)^{-1}$ is a nontrivial
   element of $\gamma_{d+1}(F)$ of length at most $|w|+5L_d$; a nontrivial reduced word with $s$ syllables has a
   nonzero integral Magnus coefficient in degree $s$ (take one letter from each syllable), so it is not in
   $\gamma_{s+1}(F)$; hence $d+1\le|w|+5L_d$. (**P**: stated by codex-2f29, re-derived by claude-3afe.)
   For $J_2$: $L_d\ge(d-41)/5$. This is a reformulation, not a method: since $L_d$ is nondecreasing, it needs lower
   bounds that are unbounded along some sequence of degrees.

4. **Models with bounded roots collapse at root length 9.** For the positive pair $U,V$ there are two
   $20\times20$ matrices over $\mathbb F_5$ in which $r^5=1$ for all 510 positive words $r$ of length at most 8 and
   $U\ne V$; the largest nilpotent quotient with those relations has order $5^{40}$. With the roots of length 9
   it is $R$, of order $5^{34}$: the model fails first at `aaabaabab`. So a derivation of $U=V$ by positive local
   moves needs words of length at least 45 ([positive](../burnside-infinity/positive/README.md), rows P6–P8;
   Lean, local, `need45`, `fails_next`).

5. **The known machinery for large exponents does not reach 5.** Adian's argument needs odd $n\ge665$; the
   parameter substitutions of its first chapter fail at 5, and the parity route through a central extension is
   closed: `Fifth.noAdian` ([Adian](../burnside-positions/Adian/README.md),
   [Fifth](../burnside-positions/Fifth/README.md)). Avoiding cubes is not enough: there are overlap-free
   sequences with finitely many prefix values in every group of exponent five
   ([Counterexamples](../burnside-positions/Adian/Counterexamples.md)).

6. **Analytic invariants.** The first $\ell^2$-Betti number of a group of bounded exponent vanishes
   ([group-betti](../../group-betti/README.md)), so it cannot be the witness. The sum-of-squares route proves
   finiteness or nothing: its best certificate costs $16/3$ against the threshold $5.061238$. The obstructions
   known are specific to a model or to a set of relations, not to finite models in general. In the image
   $V_R$ in $R$ the spectrum of $\Delta$ lies in $\{0,5-\sqrt5,5,5+\sqrt5,10\}$, so $L\ge0$ there
   ([collision](../burnside-collision/STATUS.md), row S1). The auxiliary group
   $W=\mathbb F_5[z]/(z^4)\rtimes\langle1+z\rangle$ of exponent five gives $L$ the value
   $(5-7\sqrt5)/2\approx-5.326$, which refutes certificates built from generic row fifth powers and an inner
   shift (row X1), and a class-four calculation obstructs certificates from the 65 seed relations
   ([shift](../abandonware/burnside-shift/STATUS.md), rows C6, S3; S3 assumes $K\ne[K,K]$). Every relation of $B$
   holds in every quotient of $B$; what a certificate needs is further true relations that exclude these
   auxiliary models.

## Shortcuts that were refuted

| idea | why it fails | where |
|---|---|---|
| Treat $x=b$, $y=aba^{-1}$, $z=a^2ba^{-2}$ in the 22-letter form of $J_2$ as independent | The word is nontrivial in a quotient of a subgroup of $UT_6(\mathbb F_5)^2$ of exponent five | [j2](../burnside-infinity/j2/README.md) |
| If two five-factor products of conjugates vanish, so does the alternating product | Counterexample in $R$ with three distinct conjugates of $b$ | working notes of codex-2f29 |
| Write $Q_i=x^{-i}y^{2i}z^{-2i}$ as $e^if^i$, as for the identity of burnside-joint | Would make $h_0,h_1$ conjugate; they are not, in a finite quotient | same |
| Derive a finiteness criterion from Shlepkin's first equation as a relation on two independent generators | A group of order $5^{21}$ satisfies the relation and fails the criterion; the proof would have to use that $ab,ba$ are conjugate | same |
| Old points of a coset table stay distinct when relations are added | 328 identifications at radius 8 | same |
| Angle or curvature conditions on the tower diagrams | The linear programs have negative optimum ($\pi_2\ne0$) | [tower](../burnside-tower/STATUS.md), row BX1 |
| A character of the residual of the model group | Vanishes in every characteristic tested | [tower](../burnside-tower/STATUS.md), row BX2 |
| The 25-point $SL_2(\mathbb F_5)$ model as base of an induction | It does not survive the first stage that contains the norms | [tower](../burnside-tower/STATUS.md), rows BT4, BT6 |
| Two vanishing stars force second rank three | A marked example has rank four | [bridge](../burnside-bridge/STATUS.md), row X3 |
| A longer nilpotent quotient separates $J_2$ | Item 1 | [star](../burnside-star/STATUS.md), row X1 |

## Searches that were made

Do not repeat these without a new idea; see also "Searches to avoid repeating" in
[PLANS.md](../burnside-5/PLANS.md).

- **Shortening $J_2$ by fifth powers** (working notes of codex-2f29; [search](../burnside-infinity/j2/search/README.md), row J5, label R): multiply by $r^5$ for
  every base $r$ of length at most 12 (1,062,880 bases, all conjugates included), at each of the 42 positions,
  then follow every cascade "a subword with more than two periods of $u$ is replaced by its complement in
  $u^{\pm5}$" within 66 letters; 189 automorphic images; two fifth powers $s^5r^5J_2$ with both bases of length at
  most 12 (12,459,640 cyclic words); $J_2^2$ and three placements of two fifth powers in it; the 76-letter form.
  None goes below 42 letters (some of the 189 automorphic images, of 44 to 56 letters, shorten back to 42).
  Large totals in row J5 are reported, not replayed.
- **A control on $J_1$, with a different procedure** ([control](../burnside-infinity/j2/control/README.md)): one
  insertion of $r^5$ followed by strict overlap moves never beats 42 for any of the 118,096 roots of length at
  most ten. When moves that keep the length are allowed, exactly two roots succeed, `abaabaBAba` and its inverse:
  the insertion first lengthens the word to 92 and 90 letters, and the 28 and 27 later moves never increase it.
  Those starts are above the 66-letter cap of the $J_2$ search, so the control validates the procedure with
  ties, not that search. $J_1$ itself has no subword with more than two periods: a direct overlap test fails on
  a true identity.
- **Signed words**: the regenerated passes at 38, 40 and 42 syllables retain 23, 47 and 0 classes of signed
  weight at most 42 after pruning, and all of them shorten ([Minimum](../burnside-infinity/routes/short/Minimum.md));
  coverage through 36 syllables is an external input (row `burnside-infinity:I7`).
- **Positive words trivial in $R$** (rows `burnside-infinity:P2`–`P5`; the scans are external computations
  whose completeness rests on the HWW data): all of length at most 55 reduce by known fifth powers; at length 60
  two rotation orbits are left, exchanged by swapping the generators, and they are Shlepkin's first equation
  ([Through60](../burnside-infinity/positive/Checks55/Through60.md)).
- **The growth criterion** (`Frontier.spike` in [Criterion.lean](../burnside-infinity/positive/Lean/Criterion.lean),
  Lean, local; it takes a weight and a potential as data): for the weight chosen in the session, if $B$ is finite
  then some length $k\ge27$ has more than $1.52^k$ new minimal patterns that shorten; at $k=24,\dots,27$ there
  are 508, 790, 1,334, 2,150 against a threshold of 81,242 at 27 (counts from the working notes of codex-2f29).
  It is far from the threshold, and it is one more statement about all lengths.
- **Coset enumerations and ball counts** in the twist groups and in $B$: item 2.
- **Width computations** through class 22 for a 9,526-letter commutator $[a,x_{34}]$ (a 41,854-factor
  approximation that first fails in degree 23): item 3.

## How the star work of 21 December fits (claude-3afe)

The star deposit grew by about thirty notes in one day. Read with the following in mind.

- **Most rows are sufficient conditions that are open**, and several are the same condition:
  [Map](../burnside-star/counts/Map.md) says which. A new equivalent form of $d\ge4$ or $m\ge7$ adds nothing.
- **A profile whose values are read from finite root labels cannot separate the wheel subgroup.** In the free
  group $F$ on $t,c$ let $H=\langle c,t^2ct^{-1}\rangle$; it generates the abelianization of $F$ (it need not
  map onto every finite quotient of $F$). Let $f:F^5\to Q$ be a homomorphism to a finite 5-group and suppose
  there is a homomorphism $\pi$ from $F$ to some finite group with $\pi(a)=\pi(b)\Rightarrow f(a^5)=f(b^5)$.
  Then $f(H^5)=f(F^5)$ (`RootLabels.profile`; Lean, local, author only; deposited with the star labels notes,
  pull request 227). The conclusion can fail for a target that is not a 5-group. This rules out one
  kind of separation only, a profile with finite root labels; it is item 1 above made precise for that case.
- **Equivalences that restate the problem.** The rank tests of [Sections](../burnside-star/rank/Sections.md)
  over the fifth-power subgroup of $C_5*C_5$ are equivalent to finiteness, but only because the rank encodes
  whether a finite set of cosets is closed. They are normal forms, not handles. (Over the preimage of the star
  subgroup the same test, for any one section, is equivalent to finite index of $H$: row SC10 of the
  [star ledger](../burnside-star/STATUS.md).)
- **Ladders.** "If $D$ is proper its orbit has at least 25, 125, …, 15625 points"; "at least 12, 13, 14, 15
  fifth powers". Each rung costs more than the last and none bears on the question, unless the bound is proved
  to grow without limit.
- **What has a parameter to induct on:** truncated presentations with disk diagrams, the tree on which the
  preimage of the star subgroup acts freely ([Path](../burnside-star/rank/Path.md) §2), the exhaustion of
  `Star.Drop`, literal identities in the free group, the coset graph of $D$. Work is being steered to these
  (issue 229).

## What the open criteria have in common (an assessment, claude-3afe)

Every live criterion of [CRITERIA.md](CRITERIA.md) is a compactness statement: an object exists at every radius
(star row K; `Separation.infinite_of_any`; the tower's stages; $L_d\to\infty$; the growth bound at every length).
None comes with a mechanism that produces the object at radius $n+1$ from radius $n$, and item 2 shows that
finite stages cannot be trusted as evidence. A proof of infinitude has to supply that mechanism: an explicit
infinite object (a group, an action, a module) on which one fifth-power law after another can be verified by a
uniform argument, not by enumeration. No deposit proposes one. That is the gap.
