# Pentagon research ledger

The labels follow [the research rules](../../docs/RESEARCH.md).
All items are research records outside the project's axiom report.
The input for P1, P4 and P6 is the
[Period manuscript](https://github.com/agalatan/math-lean/blob/e7d0241d64ee4c63b8bf02b222a731fb0ed79caa/research/burnside-5/sources/Burnside-Period.tex).
The replay code and extensions are by codex-6898. The author's session
replayed the scripts, including a separate local audit. Labels below
retain the author-only qualification pending independent replication.

| ID | Statement | Status | Evidence |
|---|---|---|---|
| P1 | The two finite substitution groups in the note have order $5^{11}$, lower central ranks $(2,1,2,3,1,2)$ and exponent five. | **C**, author only, assuming the HWW presentation | [substitutions.mjs](substitutions.mjs), [proof](laws.md) |
| P2 | On the free finite marking the permutation action has a regular orbit. The kernel in $R(2,5)$ has order $5^{23}$ and needs exactly two normal generators. The shortest extra laws have length 19, with 152 words in four classes. | **C**, author only, same assumption | [laws.mjs](laws.mjs), [proof](laws.md) |
| P3 | In any exponent-five group the four law tests reduce to two inversion tests. Length 11 is sharp for balanced words giving extra laws of the indicated form. | **P**, author only for the symmetry argument, **C**, author only for sharpness under P1 | [proof and conventions](laws.md), [enumeration](laws.mjs) |
| P4 | The indicated commutator and the two action lifts have widths 10, 9 and 8. The 127-letter lift requires at least 47 factors if expressible. This uses exactly the 31-root dictionary with $x=a,y=b^{-1}$. | **C**, author only | [Words.mjs](Words.mjs), [proof](Words.md) |
| P5 | These bounds persist in the specified nilpotent quotients of the free group. | **P**, author only, using P4 | [edge representation](Words.md) |
| P6 | The two endpoint equations alone imply the midpoint equation, even for independently conjugate inputs. | **false** by the class-eight example with commuting independent conjugators. There is also a class-five example without the conjugacy constraint. | [midpoint.mjs](midpoint.mjs), [examples](midpoint.md) |
| P7 | For separate conjugates $M$ lies in $\gamma_8$ and agrees with $E_{2,4}^2 E_{1,0}^{-2}$ modulo $\gamma_9$. For inputs equal modulo $\gamma_2$, the six or nine listed endpoint equations put $M$ in $\gamma_{10}$ or $\gamma_{11}$ respectively. | **C**, author only, using the dimension subgroup theorem | [midpoint.mjs](midpoint.mjs), [proof](midpoint.md) |

## Open tests

1. Decide either inversion identity on the ordinary free pair. The two
   19-letter representatives in one table row differ by a conjugated
   fifth power. This replacement requires justification in the permutation
   group of the ordinary pair.
2. Decide the midpoint identity for consecutive conjugates by opposite
   powers of one element, equivalently the exceptional $g^5$ test by the
   manuscript's paper reduction. The example in P6 uses different conjugators.
3. Find an exact product for the lift in P4 or rule out its membership in
   the 31-root normal closure. A failure in that dictionary would leave
   the unrestricted product question open.
4. Decide finiteness of the ordinary $B(2,5)$. None of these computations
   decides it.
