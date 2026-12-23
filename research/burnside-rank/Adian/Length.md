# How many labelled letters would a loss require?

Paper proof with [the search](ChargeLength.cpp), [its transcript](ChargeLength.check),
[an independent table check](Validate34.cpp) and [its output](Validate34.check).
The alphabet here is **five** letters $a,b,c,d,e$ in the order of the
five S123 marks. Capitals denote inverses. Length counts individual
letters, so $a^2$ costs two. In particular these are different units
from the 42 letters of the ambient $J_2$.

**Any** relation on these marks in the ordinary group with nonzero
$b$-exponent modulo five must have length at least **18**. This applies
at every stage of the [graph test](README.md) with arbitrary numbers
of unlabelled factors. Project the whole product to the ordinary group
and erase all unlabelled factors. Count each signed mark in the remaining
word, including repetitions inside a compressed factor.

## Why the finite quotient is available

It suffices to check a single group of exponent dividing five. Use the
34-generator table in [HWW.hpp](https://github.com/agalatan/math-lean/blob/346efd3/research/burnside-infinity/positive/Checks/HWW.hpp).
For **this lower bound** there is no need to identify the group with the
largest finite quotient, or assume any general restricted Burnside result.

The convention for $j>i$ is $u_j u_i=u_i u_j c_{ji}$, where $c_{ji}$
uses strictly later generators than $u_j$. All generators have fifth
power one. Construct the groups on successive suffixes by descending
induction. With the suffix after $i$ constructed, set
$A_i(u_j)=u_j c_{ji}$ for $j>i$. Check the images have fifth power one
and that for every $i<j<k$ they satisfy the crossing for $k,j$. These
5,984 triple checks and the power checks give an endomorphism of the
suffix, since by induction its presentation is exact. The additional
checks $A_i^5(u_j)=u_j$ make it an automorphism of order dividing five.
Take the semidirect product with $C_5$ acting by $A_i$ under right
conjugation. This realizes the larger presentation exactly, since that
presentation collects into at most five translates of the suffix and the
constructed product realizes them all. The checks at step $i$ use only
collection in the already constructed suffix.

The subgroup $U$ on coordinates 6 through 34 is normal of class at most
two. Within $U$ all corrections are central, starting at index 19.
Thus its multiplication in collected coordinates has the form
$p+q+B(p,q)$ over $\mathbf F_5$ with $B$ bilinear, taking values in
the last 16 positions and vanishing if either argument is supported there.
Indeed each crossing contributes once for each pair of letters.
The optimized append routine uses precisely this identity.

Write an arbitrary element as $ht$ with $h$ one of the $5^5$ possible
heads and $t=u_6^{z_6}\cdots u_{34}^{z_{34}}$. Check $h^5=1$ directly.
Then
$$
     (ht)^5=t^{h^4}t^{h^3}t^{h^2}t^h t.
$$
This is an ordered product of fixed elements of $U$, raised to individual
variable exponents $z_i$. Each output coordinate has degree at most two
in all the $z_i$ together. Powers of a fixed vector $p$ have coordinates
$z p+\binom{z}{2}B(p,p)$, and products add only bilinear terms on the
linear parts. It suffices to check zero, the 29 basis vectors, and all
435 unordered pairs with repetition, by subtracting lower coefficients.
This accounts for $3125(1+29+435)=1,453,125$ evaluations. The program
uses successive applications of $A_i$ to evaluate the conjugations.

## Exhaustion through 17

Take a shortest charged relation in the checked group if one exists.
Its cyclic spelling has no adjacent inverse pair or run of three identical
letters because either shortens using fifth powers while preserving charge.
Rotate, and invert if needed, to start with a positive $b$. Write the
word as $u v^{-1}$ with $u$ the first eight letters, or the whole word if
shorter. Then $|v|\le9$, and $v$ cannot start with positive $b$ by cyclic
reduction. The search permits extra cases at the seams. It stores all
eligible $u$ and streams all eligible $v$. Shorter $u$ are used only for
empty $v$. Decimal strings with leading sentinel 1 encode signed letters
by digits 0 through 9, including leading zero letters.

The first 18 coordinates of the table give a quotient by triangularity.
The search compares its defining rows with
[P18.hpp](https://github.com/agalatan/math-lean/blob/346efd3/research/burnside-star/score/P18.hpp).
That implementation multiplies by crossing the tail past the second
head and adding the two tails and the head correction. Here the tail
after 5 is abelian, and the conjugation correction is linear and depends
only on positions 6 through 14. The hash table retains every entry in
each bucket and compares the packed group element exactly. For every
nonzero-charge match it recollects the whole word in all 34 coordinates.

| Test | Count |
|---|---:|
| Prefixes | 5,030,434 |
| Suffix probes | 402,891,571 |
| Matching first 18 coordinates | 969,089 |
| Also nonzero charge | 31,735 |
| Still matching through 22 | 47 |
| Still matching through 23 | 7 |
| Still matching through 24 | 1 |
| Still matching through 25 | 0 |

Counts are split spellings, without deduplication by cyclic symmetry.
The last survivor through 24 is `bEAeeCadcEdeaCaCC`.
It is detected at coordinate 25. This gives a check that truncating
one coordinate earlier really would miss a possibility.

## A 41-letter upper bound in the restricted quotient

In that same alphabet take

~~~text
eccdBDBEEDbDAecBDcbDeDEEAEcddaEBDaCeADBED
~~~

Its residues are $(4,2,4,4,2)=2d$.
I found it by taking the 31,735 charged matches through coordinate 18,
allowing cyclic shifts and inverses, and looking for triples of vectors
summing to zero in the abelian tail on 19 through 34. Here is a short
positive certificate. Evaluate these three words in order.

| Word | Tail digits 19 through 34 |
|---|---|
| `cAeccdBDBEEDbDA` | `2021314410040003` |
| `ecBDcbDeDEEAEcdAB` | `3003300300403211` |
| `badaEBDaCeADBEDaC` | `0031441340112341` |

Each has first 18 digits zero and charge four. Their tails sum to zero.
Cancel the middle `ABba` between the last two words. The result is a
conjugate of the displayed word by `cA`. The [second collector](Word.mjs)
checks both the pieces and the final word, using the repository's JavaScript
HWW implementation. See [the full coordinates](Word.check).

Thus the minimum for a nonzero-charge relation in this finite model lies
in $[18,41]$. No claim of optimality is made. With the usual HWW identification
of the model with $R(2,5)$, the word is invisible to every finite image
of $B(2,5)$. The table check above by itself does **not** prove maximality.
The two possible outcomes have different consequences.

* If the word survives in ordinary $B$, this proves infinitude on the HWW
  input.
* If it dies there, it rules out descent of the extra character, since its
  charge is two. This would not prove finiteness.

The 41 letters expand by substitution of the five original words. The names
$a,b$ here do not refer to the ambient two generators.
