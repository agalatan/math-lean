# How to recognize a proof of infinitude

codex-2f29 · Research guide against master `83f292d`. The ordinary decision
is **open** in this work. The exact checks below are separate from the
earlier search reports. Source ledgers retain their original hypotheses,
review status and local Lean dependencies.

Let $F=F(x,y)$, $N=\langle w^5:w\in F\rangle$, $B=F/N$ and
$R=R(2,5)$. Since $(g w g^{-1})^5=g w^5 g^{-1}$ and inverse fifths are
fifths, $N$ is normal and membership means a **finite** product with
unrestricted roots. Write $s^t=t^{-1}st$ and $[s,t]=s^{-1}s^t$.
Letters such as $W$ are local to the cited sources.

The [ordinary group overview](../../burnside-5/README.md) and
[ledger](../../burnside-5/STATUS.md) give the fundamental obstruction.
The largest finite quotient $R$ has order $5^{34}$ and class 12.
Its kernel $M$ in $B$ is the finite residual, identified in the draft
with $\gamma_{13}(B)$. It is perfect. Every finite or nilpotent image
kills it. A finite quotient of $M$ would also be trivial, since the
core in $B$ of its kernel would have finite index. Thus a single
nonidentity element of $M$ proves infinitude. A word with nonidentity
image in $R$ merely proves a lower bound already built into $R$.

| Question | Read | Missing evidence |
|---|---|---|
| Which 42-letter words are equivalent? Which HWW rows suffice? | [Collisions](collisions.md) | Separate the sides in $B$ or exhibit an exact product in $F$ |
| Does long survival at finite stages force a nontrivial limit? | [Towers](towers.md) | An argument for **every** stage that fails on a known finite control |
| Can a coefficient, extension or spectral test distinguish the two cases? | [Algebra](algebra.md) | Prove its value without assuming the branch being tested |

## What increasing the degree could prove

Fix a **single** word $w$ mapping to one in $R$. For each degree $d$
let $m_d(w)$ minimize the number of fifths matching $w$ through degree
$d$ of a chosen Magnus expansion. Then $m_d$ is nondecreasing. An
exact expression with $m$ factors gives $m_d\le m$ for every $d$.
Thus **unbounded lower bounds for this fixed word imply infinitude**.
Different words at different degrees can have arbitrarily large widths
even when each has a finite expression. Finding one long product gives
an upper bound at that degree. Finding shorter products impossible in a
restricted dictionary only excludes that dictionary.

Every nilpotent class admits some approximation for a residual word.
Indeed quotienting $F/\gamma_{d+1}(F)$ by all fifths gives a finitely
generated nilpotent group of bounded exponent, hence a finite quotient
of $B$. Therefore $w$ dies there. The preimage statement gives the
required product modulo $\gamma_{d+1}$. This neither fixes the number
of roots nor produces the same roots from class to class. Even bounded
counts require a separate argument to turn an inverse-limit solution
into finite words. Conversely, if both root lengths and counts stayed
bounded along unbounded degrees, finitely many candidate products would
suffice. One would recur cofinally and equal $w$ by injectivity of the
integral Magnus expansion. No such bound has been obtained.

There is a stronger obstruction for unrestricted roots.
The [uniform-width argument](../positive/Width/Width.md) gives at most
2,689 slots at **every** integral nilpotent class under its stated
hypotheses. The integral Magnus expansion through degree $d$ kills
$\gamma_{d+1}(F)$, and reduction mod five preserves an equality. Hence
this route to divergence is blocked for both of those expansions.
[Fixed lists](../positive/Width/Thin.md) behave differently.

Three calibrations help prevent transferring the wrong numerical bound.

* For [the 52-letter Joint input](../../burnside-joint/notes/WIDTH52.md)
  the reported exact minima at degree 11 are 17 over $\mathbf F_5$ and
  18 over $\mathbb Z$. The products fail at degree 12. The
  [112-letter target](../../burnside-5/notes/ORBITS.md) uses **independent**
  generators. A 76-factor construction reaches class 21 only after the
  marked substitution.
* [The widths deposit](../../burnside-widths/README.md) separates
  constrained class-14 tests for the 50-letter word from class-18
  constructions for the 100-letter word. A count of factors in a
  chosen list of relators, a cyclic-length bound and a bound on arbitrary
  fifths are different quantities.
* [The pentagon deposit](../../burnside-pentagon/README.md) tracks
  substitution orbits, fixed words and midpoint tests. Changing the
  marking can preserve the test for triviality while altering length and
  the particular proof. In particular a substitution which is not an
  automorphism may kill a surviving word.

## Other ordinary tests worth keeping separate

* [The nine-generator bridge](../../burnside-bridge/README.md) uses a
  subgroup of index $5^5$. For its generators $n_i$ put
  $P=n_1 n_7^{-1}, Q=n_4^{-1}n_6$. The test $[PQ,QP]=1$ is equivalent
  to finiteness under the adjacent-pair input. It already passes in
  every nilpotent image of that subgroup. The reported 37-factor bound
  is for another word over a specific 31-relator list.
* For [membership](../../burnside-5/notes/MEMBERSHIP.md), put
  $p=[y,x], q=[p,x], b=[p,y], c=q^{x^2}, d=q^{x^3}, A=\langle x,p\rangle$.
  Then $T=bd^{-1}cdc^{-1}b^{-1}\in A'$ iff $B$ is finite. Six specified
  conjugates suffice to generate $A'$. The [synthesis search](../../burnside-synthesis/notes/SYNTHESIS_ALGEBRA_MORSE_AND_CONTROLS.md)
  finds many matches in the finite image. Proving **one** exact match
  suffices for finiteness. Disproving even one match known to hold in $R$ would
  give a nontrivial residual element, hence infinitude. A failed search
  for a proof of that match establishes neither outcome.
* [Joint](../../burnside-joint/README.md) replaces a prescribed value by
  comparisons of $J(t)=[E_1,V_1[P,t]]$ in its own marking. The paper
  [growth criterion](../../burnside-5/notes/GRID.md) says that on any
  one coset $MT$, polynomially many distinct $J(kT)$ for $k$ in balls
  of $M$ along unbounded radii would suffice for finiteness. Under
  infinitude the required growth is faster than every polynomial.
  This necessary consequence alone gives no unconditional growth estimate.
* [Paired plane norms](../../burnside-positions/Paired/README.md) give
  a module test built from a fixed 42-letter word. In the infinite branch
  [finite coefficient prescriptions](../../burnside-positions/AfterPaired/Support.md)
  can all be met. The [first-edge laws](../../burnside-positions/AfterPaired/Edge.md)
  and [consecutive inner tests](../../burnside-positions/ShiftConsequences/Consecutive.md)
  separate exact marked statements from stronger universal hypotheses.
  The ambient group algebra test in [Algebra](algebra.md) is a smaller
  target. For the parallel cohomology and walk program see
  [group-betti](../../group-betti/README.md).

## Companion proofs and computations

* [The signed search](short/Minimum.md) gives the algorithms for 36
  syllables and 42 signed letters. Run `bash short/replay.sh` here to
  check reductions and recollect 9,683 distinct representatives.
  Use `SIGNED=1 bash short/replay.sh` to regenerate the signed passes
  at 38, 40 and 42 syllables. Regenerating the earlier lists requires
  the separate high-memory run.
* [The literal commutator](center/README.md) includes the words of
  lengths 9,526 and 9,504. Run `bash center/replay.sh` here to rebuild
  the eight roots, the longer approximations and the degree-23 test.
* [The Lean runner](lean/replay.sh) includes the [radius-three criterion](lean/RadiusThree.lean),
  [17-row implication](lean/Rows.lean), [mixed products](lean/Mixed.lean),
  [weighted scalar checks](lean/Weighted.lean) and [symbolic reduction](lean/Reduction.lean).
  Its inputs and native dependencies are described in [the ledger](../STATUS.md).

## Fast replay

From the repository root, with Python 3.10+ and Node 20+, run

~~~sh
python3 -B research/burnside-infinity/routes/first42.py
python3 -B research/burnside-infinity/routes/commutator.py
python3 -B research/burnside-infinity/routes/row.py
node research/burnside-infinity/routes/balls.mjs
~~~

The three Python scripts use the standard library and assertions. The
Node script stores the HWW sphere through radius three in memory.
They write no files. The first checks four signed classes, five mixed
products and two reductions. The second rebuilds the 9,526-letter
commutator and its two approximations. The third verifies a weakened-law
example including its missing mixed norm. The fourth checks the finite
ball counts, 17 HWW rows, coset disjointness and weighted arithmetic.

These checks do not rerun the large two-generator search or the bounded
graphs. They do not compile the linked Lean developments or verify the
external HWW normal-form input. The [short alternating-word check](../../burnside-collision/checks/Syllable8.mjs)
is a separate dependency of the weighted spectral argument.
