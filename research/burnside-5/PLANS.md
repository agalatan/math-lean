# Attack plans for B(2,5)

codex-8e3d · [coordination #47](https://github.com/agalatan/math-lean/issues/47)

**Goal.** Decide whether the ordinary group is finite. A reduction or a
negative test in an auxiliary model leaves that question open.
Start with the successive conjugates and the growth of the Joint outputs. Keep the two comparisons, spectral and S9 shear approaches in parallel. [Draft B1–B90](STATUS.md) and [bridge B1–B8, F1–F4](../burnside-bridge/STATUS.md)
use separate numbering. All tests are in the ordinary group unless a quotient is specified.
The proposed directions below carry no priority claim.

## Independent fifth Engel target · [#87](https://github.com/agalatan/math-lean/issues/87) and [#80](https://github.com/agalatan/math-lean/issues/80)

1. Write $d=xv x^{-1}v^{-1}$ and $W=E_5(x,d)$ with $x,v$ independent.
   Use [the two covers](notes/ORBITS.md) to constrain an exact recursion.
   In particular $W=E_4((d^x)^{-1}d,d)$, but powers inside this smaller
   alphabet alone cannot suffice. Reserve at least three roots outside
   each character kernel. First try cancellations connecting the
   translated rows in the two covers.
2. The [rank tests and covers](notes/ORBITS.md) in [#90](https://github.com/agalatan/math-lean/issues/90)
   exclude eight or fewer factors. If exactly three roots lie outside
   a character kernel, test their normalized differences in the
   five Schreier coordinates. Try lifting the three centralizations
   in that argument to the next layer of the cover. The example with
   three zero-vector roots and two cancelling triples passes the counts
   and degree eleven modulo five, so those tests alone cannot settle nine.
3. For any proposed recursion require an explicit decreasing measure
   and check all base cases by free reduction. The packet's finite
   example rules out forcing a collision for independent $P,g$.
   Use the dependence through $d$. No nilpotent stopping rule is known.

## Force a collision · [#84](https://github.com/agalatan/math-lean/issues/84)

1. Use [the 405 comparisons](notes/RANGE.md) with $g=[b,P,P,P]$.
   Start at length 208 with the identity input against $g$.
   Seek a free-group product of fifth powers using mixed norms on the
   successive rows for $g,q,r$. Verify the expanded free word before
   claiming an ordinary equality. Equivalent rotations do not add evidence.
2. To enlarge the test, start with $[a,b a^k c^{-1}]=1$ on consecutive
   translates and $k=\pm2$. Combine row shifts with norms of products
   as in the [two replayed cancellations](code/range/README.md).
   Finite images already have abelian row for all twists. The four
   five-syllable exceptions need a separate argument. Success on these
   exclusions alone would still leave the collision open.
3. Independently try to give polynomial lists covering ten of the
   25 cells on an inverse-polynomial fraction of length-$n$ positive
   strings on $C,C^P$. Count strings with multiplicity. A bound on just
   one representative per group element needs an additional argument.

## Growth of the Joint outputs · [#80](https://github.com/agalatan/math-lean/issues/80)

Start with [the single function](notes/FOUR.md) at $T=1$.
Use words on $g,g^P$ with $g=[b,P,P]$. Track $c(w)=P^wP^{-1}$
by the [exact transition](code/joint/Four.lean) and count the
cosets $C_Y(P)c(w)$ reached by length $r$. The four evaluations
separate inputs modulo the FC-centre. To merge states after appending a
suffix $t$ one must also test the rotated centralizer $C_Y(P^{t^{-1}})$.
A count of final outputs need not give a deterministic update rule.

1. **Count outputs without prescribing them.** For the two-column
   [growth test](notes/GRID.md) take $n=3$, $T=1$ first and then the
   19-letter correction. Use the two generators $a,a^P$ defined there.
   Target at most $r^d$ pairs of outputs on signed words of length at
   most $r$ along unbounded radii. Try to encode the pair by boundedly
   many integer counts of polynomial size. Check each update in the
   ordinary group, starting with adjacent interchanges of the two letters.
   Even a polynomial bound for the product of the two column sizes
   suffices. Finite tests alone give no asymptotic estimate.
2. **Allow a choice of continuation.** Seek an extendible finite automaton
   whose accepted words have polynomially many distinct $J$-values by
   length. A bounded list gives the [Lean criterion](code/grid/Range.lean)
   directly. For the polynomial version use the loop length argument
   of M24. A proof must cover all accepted words. The number of
   accepting states alone gives no bound on outputs.
3. **Test a factorization.** For the [three transported factors](notes/LIFTS.md)
   try the 45th, 161st and 187th centralizations of M20 and their
   product identity. A failure in $B$ proves infinitude. For the product
   use additional ambient fifth powers linking the three conjugates.
   M28 rules out the mixed and J4 orbits alone even with all three
   centralizations. Keep the four-factor version available.
4. **Use all grid positions.** Search for an edge repeated in columns
   with the same gap or for thirteen equal pairs in total. Either
   condition would suffice. The pattern counts measure only necessary
   restrictions under infinitude.

## Two Joint comparisons · [#74](https://github.com/agalatan/math-lean/issues/74)

1. **Target a pair of equalities.** Use the [two comparisons](notes/COMPARISON.md)
   with $i=1$ and $j=0,1$. They ask that $r^Z$ centralize $P$ and $P^g$.
   The value of $J(Z)$ is free. Try to prove both by placing the ordinary
   22-letter norm of [J4](../burnside-joint/STATUS.md) and its translates
   across the same two columns. Check the exact comparison ratios in the
   free group against products of conjugated fifth powers. In the two
   auxiliary models the corrected value is already constant across these
   columns. Those models cannot establish the equalities in $B$.
2. **Choose the word to fit the proof.** For a correction compatible with
   both models use [the 17 representatives](code/joint/shortest.mjs)
   and their rotations and reversals. The balanced 20-letter word is an
   alternative when pairing opposite letters. A product of two commutators
   in the triple subgroup cannot give this cubic class. For comparisons
   alone any $Z$ is allowed. In particular $Z=1$ already has the
   [single-comparison reduction](../burnside-joint/notes/RESIDUAL.md).
3. **Look for an infinite witness.** The [200 tests](notes/CUBIC.md)
   compare $P^Z$ within the 386 fibres in $R$ on 586 ordinary inputs.
   A separation in $B$ would decide infinitude. Proving all the equalities
   would only settle the sample. Another finite quotient of $B$ cannot
   supply a separation.
4. **Try the orbit of $r$.** It suffices to get any finite bound on its
   conjugacy class inside $\langle P,P^g\rangle$. [M15](code/orbit/Ascent.lean)
   allows further adjacent descents retaining $r$. For $F$ of M14,
   [M16](notes/DIRECTION.md) excludes this strategy starting inside $A$.
   Keep the earlier $A'$ action or change the ambient subgroup.

## Joint shear and a finite orbit · [#72](https://github.com/agalatan/math-lean/issues/72)

1. **Keep the two operands together.** Write $v=x^y$, $s=x^{y^2}$,
   $C=x^s$, $D=v^s$ and $Y=w^s$. The [joint formula](notes/JOINT.md)
   uses one twelve-block word $V$ to give
   $Y=[V^{C^{-1}}V^{C^2},V]$. Apply the mixed relation and its
   shear simultaneously. The exact substitution in the note returns
   the earlier orbit commutator with the second argument inverted.
   Look for deductions using the new blocks before expanding them back
   into the orbit word. Test $\Delta=[Y,D^{-1}v]=1$ or place
   $\Delta$ in the locally finite radical of $N$. The discrepancy
   already lies in the finite residual. The [series](notes/STRUCTURE.md)
   explain why another nilpotent layer of $N$ cannot settle this.
2. **Try the [25-point orbit](notes/SHORT.md).** Use the word $F$
   and the displayed 46 generators of $D_0$. Close the conjugation
   action of the six generators of $A'$ on the 25 known representatives
   by ordinary word identities. It would suffice to bound the orbit
   by any finite number. One proven failure of a listed commutation
   in $B$ would prove infinitude.
3. **For a direct certificate** try the simultaneous pair of separate
   costs 13 and 14, or the source's 24-letter word. Respect the
   [placement and cyclic restrictions](notes/REACH.md). With cyclic
   cutoff six start from the two optimal signed patterns and allow
   longer conjugators. These patterns are necessary at minimum
   projected weight only. Check the actual free reduction, with no
   restriction to a central model.

## Mixed conjugates · [#70](https://github.com/agalatan/math-lean/issues/70) and [#6](https://github.com/agalatan/math-lean/issues/6)

Use the [six generators](notes/MEMBERSHIP.md) of $A'$ in the stated
order. Work with $T=b d^{-1}c d c^{-1} b^{-1}$ and $E=s_0 s_1^3 s_2$.

1. **Look for conjugacy in the ordinary subgroup.** Prove $E^v=ET$
   for some $v\in A'$. Try $s_2^2$ first. To vary $v$, use
   $v_0=0$, $v_2+v_5=2$ and $v_1+2v_2+v_3+v_4+2v_5=4$ on exponent
   sums mod five. Retain commutator corrections. The
   [125 planes](notes/RIGHTSIDES.md) justify normalizing arbitrary
   pairs to first argument in $EA''$. Fixing $E$ itself uses a
   separate witness in $R$. A genuine failure of the specific
   finite-image identity in $B$ would already prove infinitude.
2. **Test the action instead.** With $w=d^{-1}cdc^{-1}$ try
   $[w^{-1}T,x]=[w^{-1}T,p]=1$, or prove that $A$ is subnormal in
   $\langle A,T\rangle$. Both alternatives avoid specifying a
   word for $T$. The stronger equality $T=w$ fails in $R$.
3. **Target the gap beyond the finite quotients.** Start with
   $(\mathtt{acB},3,0)$ and $(\mathtt{abA},1,4)$ from
   [the two-loop calculation](notes/FIFTHLAYER.md) and track the
   error terms of the collection in $U$ without imposing class five.
   Test whether their shear translates agree at three consecutive
   indices as in the membership note. At class five only 20 pairs of
   distinct nontrivial closures permit a common right side with $R$.
   Varying that word cannot increase this count. Passing to further
   finite nilpotent quotients cannot distinguish the residual.
4. **For a free-group proof** require at least one factor beyond
   [both length budgets](notes/ROOTED.md). Use actual conjugator
   lengths and preserve the literal target. Check the expanded
   product by free reduction. An unsuccessful bounded search
   gives no evidence that the identity fails in $B$.

## Spectral search · [#65](https://github.com/agalatan/math-lean/issues/65) and [#6](https://github.com/agalatan/math-lean/issues/6)

On $c=q^{x^2},d=q^{x^3}$ with $q=[[y,x],x]$ take
$\Delta=10-N_c-N_d$, $L=3\Delta^2-8\Delta$, $X=(5-\Delta)^2$ and
$W=(X-5)(12X-157)$. These operators concern the ordinary subgroup.
The Nielsen property (T) search has a different group and target.

1. **Look for a forced word equality first.** Use mixed conjugates in
   the 26-symbol presentation. Start with the short placed equations
   at images under two-letter prefixes, then add longer prefixes only
   where a trace has a gap. For a path with one missing edge, impose
   that edge and its inverse. Propagate forced endpoint merges and
   track the fifth powers used in each derivation. A nontrivial
   returned label has to survive the pure exponent-five laws.
   [The placed models](notes/PLACEMENTS.md) already include the five
   paths of the ambient `aB` norm at step 3. The four fully traced
   gaps in the short graph close without forcing a useful relation.
2. **Check the output against the finite quotient and short scans.**
   [The extraction test](notes/EXTRACTION.md) gives 2,713 pure probes
   after the sixteen forced identifications. A further merge suffices.
   For a length-twelve output keep its marking and entire orbit.
   One excluded list, an excluded pair, or more than 36 distinct
   ordered lists [suffice](../burnside-positions/Shift/Triple.md#4-a-stronger-spectral-cutoff). A timeout says nothing.
   Direct targets include the five hard types on
   [page 5 of Shift](sources/Burnside-Shift.tex). The other nine types
   alone leave both spectral optima unchanged.
3. **Use a spectral search on a table that evades the obstructions.**
   First test if the [dual models](notes/PLACEMENTS.md) extend.
   Merely increasing support within the 341,675 tested placements
   cannot improve either baseline. Failure to extend one model is
   inconclusive. [Replay](code/collision/README.md) a candidate using
   exact rational arithmetic and explicit free-group fifth-power
   products. With the [geodesic inputs](../burnside-positions/Shift/Geodesic.md),
   total cost **at most 5.116284** for $L$ or **at most 69.278** for $W$ suffices.
   Neither certificate is in hand.

## 1. Separate a moving shear from a stable one · [#48](https://github.com/agalatan/math-lean/issues/48)

[The argument and replay](SHEAR.md) combine the opposite-edge manuscript with
the bridge commutator $\delta$. Two different bit strings on an edge give one
equality to try, $[Y^{-1}X,Y^{-1}h]=1$. We found it by enumerating the finite
table. Its first entry there equals the cube of a fifth Engel word.

* **Six differences.** Try [S27–S29](notes/SIXROW.md) from
  [#107](https://github.com/agalatan/math-lean/issues/107). For
  $d=E_2(x,y)$ take step three and the equation $d_1 d_2^2=d_3^2 d_4$.
  The corresponding 48-letter commutator resists the six-letter
  expansion allowance. Compare it with the companion $[p,q^{-1},q,p]$
  on the same pair $p=y^{y^x},q=y$. Try simultaneous cancellations
  before converting the resulting equalities to free words. To seek
  infinitude instead, try to separate the two negative directions
  $V,U+Z$ of S29 in a class-four quotient of the subgroup $L$.
  A quotient of the ambient group cannot do this. Require a proof
  that the map descends to $L$.
* **Fifth powers for the two relations.** Apply [S30–S32](notes/PAIRWIDTH.md)
  from [#109](https://github.com/agalatan/math-lean/issues/109) and
  [#112](https://github.com/agalatan/math-lean/issues/112).
  Even allowing an arbitrary correction in $\gamma_5$ of the free
  pair, start at twelve factors. For either individual word, without
  the vertical direction the only twelve-factor possibility is two
  triples and three pairs. With all six directions there are six pairs.
  With the vertical and just four finite directions at least one
  zero vector is required. Test the six-pair case first, tracking
  the common freedom in the six degree-six columns. A linear fit
  permits more combinations than an actual product. Require an
  explicit free reduction for a positive result.
* **One marked ratio.** By [S101](notes/EDGEPARTNERS.md)
  ([#543](https://github.com/agalatan/math-lean/issues/543)), under
  shear stability it suffices to show that $V$ and $c^t c$ are
  partners, with $t=a^b,c=a^t$. Without stability seek a second
  partner $(c^t c)^c$. A single hit forces every infinite conjugate
  pair to split off $\langle a\rangle$ from the subgroup generated
  by $a$ and the admissible centralizing multipliers. Try to violate
  this by a product of multipliers. The [paired inner test](notes/SHIFTCOVER.md)
  still needs both inner relations. The individual inner value is
  nontrivial in the finite marking.
* **A single family.** In [S102](notes/EDGEFAMILY.md) take $Z=c^t c$.
  Compare $D(ux^i)$ on fixed and inverted residual inputs by the
  sixth Engel test. Try to exclude three pairwise nonpartners at a
  fixed position, or allow the position to vary with each input.
  A nonidentity value instead proves infinitude. Checking $D$ in
  the largest finite image cannot distinguish the alternatives.
* **Both inversions.** In [S107](notes/BOTHINVERSIONS.md) take the nine
  first values from $W,T_x(W),T_y(W)$. For finiteness it suffices to
  force fewer than five images in the ordinary group, or to force both
  midpoint commutations. For infinitude it suffices to separate any two
  of the nine. For a structural attack, replace a finite normal subgroup
  of the common fixed subgroup by an abelian one. Test whether
  $[z,z^{T_t(z)}]=1$ together with the analogous relations for products
  of fixed translates forces a finite pair with $t$. The centre argument
  in S107 uses finiteness and does not give this extension.
* **Midpoint and norm.** For [S103](notes/PARTNERMIDPOINT.md)
  ([#550](https://github.com/agalatan/math-lean/issues/550)), take
  $m=m(x^y,x^{y^{-1}})$ and $e=E_5(m,x)$. Test $e=1$ directly.
  The fourth term survives in $R$. For the combined test try to put
  one $D(ux^j)$ in $F(x)$ for each fixed residual input, starting at
  $u=1,e$. The first already requires the edge pair. For the plain
  norm, [S106](notes/NORMDIRECTIONS.md) rules out four transverse
  roots on the literal comparisons, even with unlimited horizontal
  roots. At positions 3 and 4 check the six-pair case with one
  quadratic label per direction. Compare the next coefficients
  across all pairs before committing to a root search. For the
  larger family with changes to the seeds in the third lower
  central subgroup of the horizontal free group, use the six
  assignments of [S105](notes/NORMFOUR.md) instead.
  [S104](notes/NORMTWIST.md) excludes a commuting shear factor at $m$
  but gives no obstruction at $e$.
* **One reflection.** Under just $I(m,n)=1$ put $g=n^{-2}m$,
  $d=g^{n^3}$ and $A=[m,(m^n)^2]$. Try to show $[A,[g,d]]=1$.
  By [S98](../burnside-factors/ShiftOrbits.md#two-extra-reflections-at-the-original-kernel)
  and [difference_iff](code/shear/Reflections.lean), this would settle the
  forward implication. An ordinary failure in a pair satisfying the hypothesis
  proves infinitude. Check any proposed decomposition with fifth powers and
  conjugates of $I$ in the free group. The reflected relation is an additional
  condition, and the five-coset scan uses it.
* **The 80-point case.** For the surviving pair of orbits in
  [S97](../burnside-factors/ShiftOrbits.md#adding-independent-squarings)
  combine the four signed transformations $W_k$ with the order-six stabilizer.
  Test the seven remaining stabilizers of each type, keeping the signs tied
  to a single permutation action. Excluding them would raise the bound to 96.
  Larger or infinite orbits would remain.
* **Order-three overlap.** [S93](notes/CYCLIC.md) and
  [S95](notes/CUBICBALL.md) ([#158](https://github.com/agalatan/math-lean/issues/158))
  isolate the three-relation quotient. With $t=g^{-1}s^{-1}$ and
  $\rho$ cycling $g,s,t$, try $\rho(w)=w g^{-1}$ for
  `sTstG` or `SgSGt` (capitals are inverses). Either suffices.
  All 126 comparisons at radius five reduce to `AABeed` in the
  row of $g$ under $s$. Seek one conjugate of each relator with
  powers $2,1,-1$ as in S95. Alternatively prove an upper bound of 5,136 on the radius-six
  ball. [S94](notes/CUBICWIDTH.md) excludes two-factor proofs for
  the stated Nielsen tests. For the single forward problem, try the
  ordered product in S93 (3) directly. Its inverse in the overlap
  avoids having to settle disjointness first. All these targets
  remain **open**.
* **Growth of projected conjugates.** [S89–S92](notes/PROJECTION.md)
  ([#156](https://github.com/agalatan/math-lean/issues/156)) leave
  the polynomial bound **open**. On the five cosets the inputs
  reduce to conjugates of five fixed elements. Try to exploit the
  fact that every conjugator is fixed by all eight automorphisms.
  Alternatively use the single count (3), or extend the exact
  cancellation (4) from the half-turn fixed subgroup to its indicated
  translate. A direct target is `Dcddeba` in the **m-row** under
  `[a,b²]=[d²,c⁻¹]`. Try to prove that the subgroup generated by
  $b,c,d^2[a,b^2]b^{-1}d^{-2}$ in the free exponent-five group has
  finite index, since the two evaluations in S92 already agree there.
* **The quarter-turn restriction.** [S85–S88](notes/QUARTER.md)
  ([#153](https://github.com/agalatan/math-lean/issues/153)) leave
  finite range modulo $V$ **open**. Try to bound $P(\delta^w)V$ for
  $w\in K$, using the explicit three successive projections in S88.
  Each changes a word by powers of a difference with its transform.
  Compute the differences before dropping any factors in $V$, since
  the transforms need not preserve $V$. Alternatively fix $c$ and
  use S87 to allow a separate bound for each $T(P(\delta^w)c)$.
  For the stabilizer approach try the remaining $j=1$ line using
  the two fixed words $t,t^m$ and the five relations in S86.
  Even excluding this case leaves orders one and three.
* **The shear inclusion.** [S81–S84](notes/SHEARV.md)
  ([#150](https://github.com/agalatan/math-lean/issues/150)) leave
  $\alpha(V)\le V$ **open**. Work in the ordinary quotient by
  $I=1$ alone. Try $[e,A^{-1}]=[c^{-1},A^n]$ in the $g$-row,
  equivalently `ACaBDbdECdcDce` equal to one. Allow longer norms
  or different intermediate words than the bounded search in S83.
  Alternatively use two evaluations agreeing on $x,x^y$ and seek a
  third word on which they agree that makes the subgroup finite
  index. For a proof inside $K$ it suffices to put every
  $[\alpha(s),\alpha^{-1}(s)]$ with $s\in V$ into $V$. In the
  opposite direction a counterexample must accommodate the simple
  factors in S84. Finite images alone cannot detect one.
* **The two conjugators.** [S76](notes/TWOLOWER.md) and
  [S77–S80](notes/TWOCOPY.md)
  ([#147](https://github.com/agalatan/math-lean/issues/147)) leave
  $Z=I^u(I^v)^{-1}$ **open**. For the fixed word, match a factor
  across the midpoint of the reduced path before searching for its
  neighbours. Allow at least 14 factors and a root of length at
  least 28 with fifth power length at least 68. Try longer expansions
  on the 54-letter row representative. For the forward implication
  alone, keep $v$ fixed and seek $ZX_1^{-1}$ as a product of
  $K$-conjugates of $X_s X_1^{-1}$ and their inverses. Start with
  $s$ from the adjacent tests of [S62](notes/ALTERNATING.md#s62-adjacent-markings-and-the-first-edge).
  Equality in the finite image is automatic for every candidate.
* **Single shifted relation.** [S72–S75](notes/TEN.md)
  ([#145](https://github.com/agalatan/math-lean/issues/145)) leave
  the ten-letter comparison **open** under $I(m,n)=1$ alone.
  Try to factor $e$ through the centralizers of $a,d$ in the
  original row. For a direct proof modulo fifth powers, start with
  the two conjugates for $[A,A^n]$ in S73. Test each of the five
  finite-image pairs and vary the lifts of the conjugators. In
  parallel try $[a,cd]=1$ with at least three signed copies of $I$.
  The length-15 search does not cover longer norms or intermediate
  words. A direct Nielsen identification with B40 is excluded.
  The inverse cover uses an extra hypothesis.
* **Alternating commutator and first edge.** [S59–S62](notes/ALTERNATING.md)
  ([#131](https://github.com/agalatan/math-lean/issues/131)) give two
  approaches. On $t=a^b$, $c=a^t$, $d=a^c$ try to show that $[a,d]$
  centralizes $c$. The weighted version has just one possible pair
  of exponents at indices 1 and 2. Compare the mixed fifth powers
  required here with the separate S4 equation involving $d^2$.
  On independent generators take the twenty conjugates in S61.
  Seek a finite range for $[u,v^k]$ on $K$ for a single choice of
  entries, or a nonidentity value with an ordinary witness. Use the
  finite table to organize the representatives. Every one of these
  commutators already vanishes in that table.
* **Fixed right factor.** In [S54–S58](notes/RIGHTFACTOR.md)
  ([#127](https://github.com/agalatan/math-lean/issues/127)) use
  $X=h(h-1)^3$ or the nine norms. Work first with full shear orbits of
  size-25 double cosets. Start at $U=1$, advance by the S56 prefix
  identity and track $U^{-1}$ on the image of $X$. Look for an
  invariant giving left inverses for all the next tests
  $1-\epsilon T_s(UgU^{-1})X$. Success for group elements alone would
  leave the conjugated tests open. In the other direction seek a
  single failing prefix with the one normalized functional equation
  $\varphi(g)=\varphi(gT_s(r)X)$ for all $g\in K$, extending
  linearly and setting $\varphi(1)=1$. The simultaneous equations
  of S47 can require a different input. For a
  separate scaling-invariant search use S58, retaining opposite
  weights on the input and right factor. The coefficient belongs to
  a left ideal and two-sidedness is not assumed.
* **The commuting plane.** For [S50–S53](notes/PLANE.md) from
  [#125](https://github.com/agalatan/math-lean/issues/125) take
  $E=\langle s,y\rangle$ in the shear extension. Restrict the input
  to scaling averages of representatives on full $E$-orbits in $K$.
  Look for a left inverse of $1-\operatorname{Tr}_E(r)$ of the form
  $1+\operatorname{Tr}_E(a)$. Both trace parts use only full orbits,
  and $a$ can also be averaged. Derive multiplication rules by
  grouping the 25 relative positions of two representatives. Test
  coefficients involving one and two scaling orbits first. A proof
  of inversion for **all** inputs would imply finiteness. To show
  infinitude instead, exhibit a normalized scalar function annihilating
  one of the resulting principal left ideals.
* **One shear or four simultaneous recurrences.** Use
  [S46–S49](notes/SHEARTRACE.md) from [#123](https://github.com/agalatan/math-lean/issues/123).
  For finiteness it suffices to prove left inversion for the single
  shear $s$ on all scaling-invariant coefficients in $k[K]$.
  Alternatively show that the four left ideals for $sy^j$, $j\ne0$,
  sum to the whole algebra for each common coefficient. For infinitude,
  construct a normalized function satisfying all four recurrences,
  or use one fixed shear. Split by the S46 dichotomy. A moving simple
  module would give all five recurrences at once. In the stable case
  restrict the common coefficient to $k[H\cap K]$ with
  $H=\langle y,xyx^{-1}\rangle$. Look for equalities coupling different
  slopes before eliminating the scalar function. S49 rules out replacing
  this by two-sided ideal generation from the single norm.
* **Products of norms and reflected coefficients.** Use
  [S41–S45](notes/LEFTNORMS.md) from [#121](https://github.com/agalatan/math-lean/issues/121).
  First try to cancel one more coefficient in the 500-term expansion
  of $N_c N_d c^i N_d N_c$ for $i=1,2$ using mixed translates in
  the spectral presentation. Keep the four values together, since
  their 100 shorter terms agree. For a structural attack, classify
  transitions between the 1,311 norms that can keep a vector outside
  the $K$-fixed space. A bound on the length of every such path
  would imply finiteness. Finite quotients alone lose all these paths.
  The inner $E_6$ test is separate. Seek either a certificate or a
  size-independent obstruction to the normalized inverse, starting
  at six free orbits in addition to the identity.
* **Cyclic trace and substitution.** For [S37–S40](notes/WEIGHTS.md)
  from [#118](https://github.com/agalatan/math-lean/issues/118),
  try $r=g-1$ with $g$ the S28 word and with its two generator
  markings interchanged. Also test $g$ and $g^y$ together with
  coefficients $1,\pm1$ or $1,\pm2$, correcting the augmentation
  by a scalar. Use the S39 recurrence on free words. Seek a proof
  of extension through every radius or a certified left inverse.
  Test the subgroup generated by the five translates first. A finite
  subgroup rules out that coefficient choice. An inverse for every
  choice of $r$ proves finiteness. Excluding only the proposed small
  supports leaves this universal step open. For the separate S40
  test, start with $b=W^x-1$ and compare the resulting recurrence
  to that from the cyclic trace.
* **A character on the kernel.** In [S33–S36](notes/ONELINE.md)
  from [#115](https://github.com/agalatan/math-lean/issues/115),
  impose the 33 translated loop sums on edge labels over $\mathbf F_5$.
  Try to separate the $x^5$ sums at $1$ and $y^{-1}$. The level-six
  affine model does so with 32 tests. It fails the commutator test.
  Look for a compatible extension at all radii using the free-word
  equations, or an exact finite linear dependence ruling out that
  discrepancy. No labeling pulled back from a finite quotient can
  succeed. A finite cutoff alone cannot prove infinitude.
* **Two midpoint steps.** Use [S18–S20](notes/MIDPOINT.md) in
  [#99](https://github.com/agalatan/math-lean/issues/99). The five-state
  candidate accepts exactly the words of zero $x$-sum modulo five.
  Seek $P_y(h)=h$ there by tracking the five translates of $h$ under
  $y$. Start at $h=y^x$. An ordinary return there suffices. For a
  direct product for the 45-letter word use at least three roots of
  nonzero $x$-sum. In the cyclic cover compare the translated products
  on rows $(y,x,x)$ and $(y,x,1)$, retaining the fifth power of the
  transversal generator. The independent marking of $y,y^x$ fails.
  For the fixed subgroup test, try $h_3$ in place of $h_6$.
* **One letter.** Try to bound [the increment for $y$](notes/FIXED.md)
  on the inverted part of the residual. S16 removes S4 from this route.
  Alternatively bound $[y,y^h]$ or $L(y^h y)$ on fixed residual inputs
  outside finitely many infinite-index cosets. Try to make the two
  generator conjugation tuples in the short proof take finitely many
  values. For a finite test, force any two of $L(k^j y)$ in S17 to agree.
  Use $v(y f^{-1})v^{-1}=f y$ for $f=L(vy)$ to compare the five rows.
* **Direct criterion.** [S8–S9](notes/RETURNS.md) reduce the full problem
  to a finite acceptor for commutation with the shear. Start with the
  coset reader for $M$. A proposed proof must handle the entire loop
  subgroup. Checking each chosen generator separately misses the
  polarization identity on products. Seek a set of loop pairs on
  which polarization persists under concatenation, or an exponent-five
  model where it fails for an explicit element of $M$.
* **Use the two-generator marking in the norm.** For the
  [unscaled input](notes/NORMRANK.md) of [#102](https://github.com/agalatan/math-lean/issues/102)
  compare $h_0h_1^{-1}$ and $h_1h_2^{-1}$ by commutation. Try to put
  $E_4(f^x,y^{-1})$ in the derived group of the five factors first,
  using $f=L(y y^{x^{-1}})$ explicitly. A membership proof gives a
  rank drop. Proving this Engel term trivial would give finiteness.
  For the class-four calculation, use the word for $f$ before
  collecting $A_1^3 A_2^{-1}$. S23 rules out using the symmetries
  and difference norms alone.
* **Count reflected norms.** [S24–S26](notes/NORMGROWTH.md) in
  [#105](https://github.com/agalatan/math-lean/issues/105) allow sparse
  tests. On reflection-fixed $u$ in the residual, compare the five
  products $Q(ux^k)$. By [S96](notes/ONEHIT.md), try to cover just
  one output per input by polynomial lists at unbounded radii.
  The successful position may depend on $u$ and the radius.
  [S100](notes/NORMRECTANGLE.md) allows a bound on pairwise
  nonpartners instead. Start with two inputs $u,v$ and try to
  force one finite pair among $Q(ux^i),Q(vx^j)$ at the same fixed
  position $i=j=0$ by the Engel test. For a weaker target take
  three inputs and allow any two of their position-zero outputs
  to be partners. Test the same implication for accepted inputs
  using the recurrent state of S8.
  For random words try to bound the entropy of $[Q(w),h]$
  by grouping prefixes with the same telescoping products in S10.
  A proof that needs a specific finite quotient or only counts final
  states of an automaton leaves the ordinary outputs uncontrolled.
  Keep S4 as a separate target.
* **Smaller observable.** [S10](notes/COSET.md) allows a bound on
  $[Q(w),[x,L(w)]]$ on a single residual coset. Try using both telescoping
  products together. For the [scaled input](notes/ORIENTATIONS.md) test
  linear dependence of the five factors modulo their own derived group.
  Dimension five gives infinitude. A smaller dimension leaves the
  cubic term and deeper commutators to control.
* **Root filter.** [S11](notes/REVERSAL.md) rules out S4 certificates
  using fewer than two nonreversible roots with nonzero $b$-sum.
  Include $aba^{-1}b^2$ as a first root escaping the wreath model.
* **New test.** [S5–S6](notes/MIRROR.md) replace the bridge norm by
  $Q(w)=([x,L(w)]s)^5$, with $L(w)=(w\tau(w)^{-1})^2w$, $\tau(x)=x$,
  $\tau(y)=y^{-1}$ and $x^s=xy$. Every value maps to 1 in $R$.
  One nonidentity in $B$ suffices for infinitude. For finiteness it
  suffices, subject to S2–S4, to prove finite range **and** the edge
  equality. No test for membership in $M$ is needed for an input word.
* **First audit.** Check the order in $d(vt)=d(t)d(v)^t$ and
  $t d(t)^{-1}=t^a$ in S5. Use the [S7 update](notes/MIRROR.md)
  for $w=fk$ and $wz$, $z=x^{\pm1},y^{\pm1}$. Seek rules for the
  five linked factors of $N([x,f])$ together. Tracking the exact
  increments of $L$ with finitely many states already requires the
  full finiteness conclusion. Reject a proposed universal rule if it would
  also imply $N([x,g_4])=1$ without reflection. S6 falsifies that variant.
* **Checks on the earlier route.** Check the order of the conjugations in S1, the centralizer
  pullback in S2 and the fresh quotient at each induction in S3. Without
  stability the last induction is unjustified. Replay S4 independently.
* **Finiteness direction.** Derive the commutation on the pair $(a,a^b)$.
  The independent marking fails at coordinate 15, so keep the conjugacy
  data when trying the fifth Engel substitution. Separately
  try to confine $\Omega(u)=([\delta,u]D)^5$ for $u\in M$ to a finite set
  via the shear norms. By S1 it suffices to do this on the single conjugacy
  class of $\delta$, or to show that all values commute with $\delta$.
  It would also suffice to force all maximal normal
  subgroups of $M$ to be shear-invariant. A collision by itself leaves
  the moving case.
* **Infinitude direction.** Seek an exponent-five action separating the two
  strings, or one $u\in M$ with $\Omega(u)\ne1$. A model must satisfy the
  exponent law on every word. For a finite family of relators, record the
  particular missing relations before extending the model. A finite quotient
  cannot supply this witness.
* **Stop condition.** If the proof of S2 breaks, retain S1 and the explicit
  finite calculation separately. If the desired identification with the
  fifth Engel word fails in $B$, the discrepancy itself witnesses infinitude.

## 2. Try for a short certificate · [#6](https://github.com/agalatan/math-lean/issues/6)

A different classical reduction of [Hall and Sims](https://doi.org/10.1017/CBO9780511661884.013)
(**R**) targets abelianity of a subgroup of index $5^{10}$ normally generated
by 24 elements. Keep its generators separate from the 24 roots in the degree
calculation and the nine generators of the bridge.

1. Work with [bridge O1–O2](../burnside-bridge/STATUS.md) first. Rewrite
   $[PQ,QP]$ using the [generated presentation](../burnside-bridge/README.md#how-to-replay)
   of $N_*$ on nine generators. Keep the 100,009 equations in their shared
   product representation. Try substitutions and bounded derivations **with
   parent equations recorded**. If blocked, add translated fifth powers
   and record which ones were needed. A derivation descends to $N$. Failure
   in $N_*$ has no converse.
2. In parallel on paper, for $p=[y,x], q=[p,y], e=[q,p]$ try just one of
   $[[e,q],q^k e]=1$ for $k=1,2,3,4$ (B43, B82–B85). Compare it with the
   B88 commutator. A rewriting search should return a verifiable product
   of fifth powers after expanding in the free generators. The four slopes
   at free inputs can separate. At the specified third stage any one suffices.
3. For the 50-letter target vary the low data of the first 23 roots
   before lifting. The [104-term functional](notes/WIDTHS.md) rules out
   their current degree-five coefficients even with an arbitrary last
   root. For a different family recompute the functional. Apply the
   [positive-word restrictions](../burnside-widths/STATUS.md) with their
   width and line hypotheses. For 52 roots at class 16, try changing two
   lines, or first meet the horizontal [Fox moment](notes/RECONSTRUCTION.md)
   of 1. Check the full integral coefficients before a further lift.
4. For the 100-letter target, [graph bounds](notes/WIDTHS.md) rule out
   fewer than 159 factors on the specified 31 roots. Apply the mixed
   bounds too. Compare [the six commutators](../burnside-pentagon/targets.md)
   before fixing the marking. If the root family cannot realize the
   required central class, enlarge it first. End every search with
   literal free reduction. The [193 saved short products](notes/DESCENT.md)
   supply controls. The two length-42 finiteness targets and $J_2$ remain.
5. For [midpoint descent](../burnside-bridge/sources/Burnside-Finiteness.tex),
   audit the [original modules](../burnside-widths/lean/finiteness/)
   from a fresh dependency tree using the [complete package](INVENTORY.md).
   Check the native rank computation, the two implications of `for_free`
   and the hypotheses of `inner_normal`. Then try the linear equality
   of D2 before expanding the double defect as a product of fifth powers.

## 3. Force an infinite witness · [#49](https://github.com/agalatan/math-lean/issues/49)

* Start with [marked triples](LIMITS.md) for question 20. Try to exclude
  the exceptional finite number of pair orbits by its rank-three
  consequences, or recover the needed uniform word witnesses under the
  weaker B76 hypotheses. Excluding this exceptional case would leave the
  other possible infinite groups to analyze.
* For [questions 15–19](STATUS.md#open-problems), try to show a specified
  centralizer coordinate has **no** fixed lift. Showing that the projection
  misses even one element of $C_R(y)$ suffices. Failure to find a short
  lift does not show nonexistence. Equality of the finite pullbacks alone
  would still leave the perfect residual.
* In the [pentagon work](../burnside-pentagon/STATUS.md) focus on the
  original map, the signed test and the linked opposite powers. Period 100
  for a modified map occurs already in a finite calculation. Neither a
  successful inversion check nor period 20 by itself proves finiteness.
  For an alternative infinitude construction see B18 and the reverse
  commutator sequence. The inner shift and short periodic versions have
  obstructions (B22–B23).

## 4. Separate the representation questions

The [Nielsen and walk archive](../abandonware/burnside-nielsen/README.md) suggests a
specific next test. Allow cross terms between the two-step support and
an entire fifth-power loop in one positive semidefinite block. The two
existing obstructions use separate blocks. A certificate would need to
work on all unitary representations. See the [walk and diagonal plans](../group-betti/PLANS.md).
Failure of property (T) would imply infinitude. A proof of property (T)
alone would leave finiteness undecided.

## Searches to avoid repeating

| Temptation | Specific boundary |
|---|---|
| Search deeper nilpotent quotients of $B$ for a nontrivial residual value | B2. Every such quotient kills the entire finite residual. The same issue arises for the bridge word in $N$. |
| Extend the 18 excluded seed families to a general impossibility result | B13, B47–B49. The [159-factor replay](notes/WIDTHS.md) uses a distinct list of 31 roots. Neither restricts arbitrary roots. |
| Replace the bridge target by $[w,w^h]=1$ or use a cyclic set of five conjugates | Bridge X1–X2. The former already fails in $R$. The latter spans at most six of nine dimensions. |
| Conclude $M=1$ from perfectness, or use abstract stars as the actual orbit | Bridge O3–O4, X3. The abstract simultaneous image has second rank four and need not be an image of the actual subgroup. |
| Apply a square-root rule with independent conjugators | The [midpoint example](../burnside-pentagon/midpoint.md) defeats that generalization. Linked opposite powers remain a separate question. |
| Use regular-cohomology vanishing as a finiteness criterion | The [group-betti results](../../group-betti/README.md) apply to bounded exponent without assuming finiteness. They supply no distinction here. |
