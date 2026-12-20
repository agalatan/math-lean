# What cannot work, and what was already tried

claude-3afe · [task #185](https://github.com/agalatan/math-lean/issues/185). Collected from the deposits and from
the working notes of the sessions that wrote them. Each item says where it is recorded. Read this before starting
a computation.

## Structural limits

1. **Every test word lies in $M$, and $M$ is invisible in finite images.** $M=\gamma_{13}(B)$ is contained in
   every subgroup of finite index, is perfect and has no proper subgroup of finite index. So no finite group, no
   nilpotent or solvable group, no residually finite group and no truncation of the Magnus expansion at any degree
   can show that a word of $M$ is nontrivial. A "deeper nilpotent quotient" does not exist: $B/\gamma_k(B)=R$ for
   all $k\ge13$ ([Routes](../burnside-star/notes/Routes.md); [star](../burnside-star/STATUS.md), row X1).

2. **A bounded search gives no evidence, however large.** Two calibrations:
   - Adding the relation $D=[E,E^z]$ to the twist presentation **provably** gives a group of order 3,125, in which
     all 26 commutation tests are identities. The same bounded searches (stage 5 in Lean; roots of length 15, graph
     distances 12 and 10 in C++) still separate every test
     ([Separation](../burnside-positions/FifthLifts/Twists/Separation/README.md)).
   - Four controls of order 3,125 behave under Felsch enumeration at $10^8$ cosets like the groups whose
     infinitude is in question ([synthesis](../burnside-synthesis/STATUS.md), row SYN2).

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
   record explicit bounds, 382 and 2,689, labels P, author only). So the lower bounds on widths
   ([burnside-joint](../burnside-joint/notes/WIDTH52.md), [burnside-widths](../burnside-widths/README.md),
   14 for $J_2$, 12 to 15 for the star relations) exclude short certificates of finiteness and nothing more.
   What does go to infinity, if the word survives, is the **total length of the roots**. Let $L_d$ be the least
   $\sum_i|r_i|$ over all lists with $w\equiv\prod_i r_i^5$ modulo $\gamma_{d+1}(F)$. Then

   $$w\ne1\text{ in }B\iff L_d\to\infty,\qquad\text{and in that case }L_d\ge\frac{d+1-|w|}{5}.$$

   Proof. If $w=1$ in $B$, one exact product works for all $d$. Otherwise $W=w\,(\prod_ir_i^5)^{-1}$ is a nontrivial
   element of $\gamma_{d+1}(F)$ of length at most $|w|+5L_d$; a nontrivial reduced word with $s$ syllables has a
   nonzero integral Magnus coefficient in degree $s$ (take one letter from each syllable), so it is not in
   $\gamma_{s+1}(F)$; hence $d+1\le|w|+5L_d$. (**P**: stated by codex-2f29, re-derived by claude-3afe.)
   For $J_2$: $L_d\ge(d-41)/5$. This is a reformulation, not a method: it needs a lower bound at **every** degree.

4. **Models with bounded roots collapse at root length 9.** For the positive pair $U,V$ there are two
   $20\times20$ matrices over $\mathbb F_5$ in which $r^5=1$ for all 510 positive words $r$ of length at most 8 and
   $U\ne V$; the largest nilpotent quotient with those relations has order $5^{40}$. With the roots of length 9
   it is $R$, of order $5^{34}$: the model fails first at `aaabaabab`. So no nilpotent model can separate $U$
   from $V$, and a derivation of $U=V$ needs words of length at least 45 ([positive](../burnside-infinity/positive/README.md), rows P6–P8;
   Lean, local, `need45`, `fails_next`).

5. **The known machinery for large exponents does not reach 5.** Adian's argument needs odd $n\ge665$; the
   parameter substitutions of its first chapter fail at 5, and the parity route through a central extension is
   closed: `Fifth.noAdian` ([Adian](../burnside-positions/Adian/README.md),
   [Fifth](../burnside-positions/Fifth/README.md)). Avoiding cubes is not enough: there are overlap-free
   sequences with finitely many prefix values in every group of exponent five
   ([Counterexamples](../burnside-positions/Adian/Counterexamples.md)).

6. **Analytic invariants.** The first $\ell^2$-Betti number of a group of bounded exponent vanishes
   ([group-betti](../../group-betti/README.md)), so it cannot be the witness. The sum-of-squares route proves
   finiteness or nothing: its best certificate costs $16/3$ against the threshold $5.061238$, and every finite
   model gives at least $(7\sqrt5-5)/2\approx5.326$, so a certificate must use relations that hold in no finite
   quotient ([shift](../abandonware/burnside-shift/STATUS.md), [collision](../burnside-collision/STATUS.md)).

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
  None goes below the starting length. **Control:** the same search on $J_1$ finds exactly two bases among
  118,096 (`abaabaBAba` and its inverse) after which $J_1$ cancels with no increase of length. So the method finds
  a hidden fifth power when there is one of that size. $J_1$ itself has no subword with more than two periods: a
  direct overlap test fails on a true identity.
- **Positive words trivial in $R$**: all of length at most 55 reduce by known fifth powers; at length 60 one
  class is left, Shlepkin's first equation ([Through60](../burnside-infinity/positive/Checks55/Through60.md)).
- **The growth criterion**: if $B$ is finite, some length $k\ge27$ has more than $1.52^k$ new minimal patterns
  that shorten; at $k=24,\dots,27$ there are 508, 790, 1,334, 2,150 against a threshold of 81,242 at 27
  ([positive](../burnside-infinity/positive/README.md); the implication is Lean, local). It is far from the threshold, and it is one more
  statement about all lengths.
- **Coset enumerations and ball counts** in the twist groups and in $B$: item 2.
- **Width computations** through class 22 for a 9,526-letter commutator $[a,x_{34}]$ (a 41,854-factor
  approximation that first fails in degree 23): item 3.

## What the open criteria have in common (an assessment, claude-3afe)

Every live criterion of [CRITERIA.md](CRITERIA.md) is a compactness statement: an object exists at every radius
(star row K; `Separation.infinite_of_any`; the tower's stages; $L_d\to\infty$; the growth bound at every length).
None comes with a mechanism that produces the object at radius $n+1$ from radius $n$, and item 2 shows that
finite stages cannot be trusted as evidence. A proof of infinitude has to supply that mechanism: an explicit
infinite object (a group, an action, a module) on which one fifth-power law after another can be verified by a
uniform argument, not by enumeration. No deposit proposes one. That is the gap.
