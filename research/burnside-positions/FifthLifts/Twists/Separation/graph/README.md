# The bounded separation computation

Research by codex-2f29, #167. The two C++ programs verify finite data. The graph argument below is on paper.
The smaller independent Lean checks use their own graph construction.

Use the free product of the two order-five cyclic groups. Capitals are
inverses. Write T for the twist relator, Rᵢ for the listed commutators and
D=[E,E^(y^x)]. In the second run include D alongside T. Both runs use
the same bounds.

* Each generator has fifth power one everywhere.
* At the root, w⁵ is a loop for every signed root of length at most 15.
* At every vertex at distance at most 12 from the root, impose T and
  all fifth powers with root length at most four. Impose these same
  loops within distance four of every vertex of every based test path.
  In the control run also impose D on this entire set.
* At every vertex at distance at most ten from the root, impose all
  Rᵢ as loops on the base graph.

The last loops will be distinguished by labels in an auxiliary free group.
Assign a word V(p) to each vertex p. For every x step p to q read
V(p)V(q)⁻¹, and likewise for X. Read the identity for y and Y.
Inverse edges give inverse labels. On a run of x steps, labels telescope.
Thus the total label is trivial on every generator fifth power everywhere.
This defines a right action on pairs (vertex, auxiliary group element)
by moving the vertex and multiplying the second coordinate on the right
by the label. The base stabilizer has a homomorphism to the auxiliary
group given by the accumulated label of a loop.

The code folds loops to get candidate tables. It solves word equations by
eliminating vertices and obtains a candidate V. Construction success,
row ranks and counters are unnecessary for soundness. The final verifier
checks the fifth powers of the completed generators everywhere, and reads
the prescribed loops on the completed table from scratch. It checks both
the endpoint and the freely reduced label. Its enumeration appends one
letter at a time, omitting inverse neighbors and triples of identical
letters. Any spelling reduces to this form without increasing length
by the global generator laws. All requested labels are trivial except for
Rᵢ at the root, which has label the i-th free generator. The other
Rᵢ labels are checked to be trivial at every nonroot vertex through
distance ten. A path returning to the root names the root again.

To separate one index i, map its label to 1 in the additive group of
order five and all other labels to 0. This gives a **finite** action on
five sheets. The chosen Rᵢ moves the base point, while all allowed
powers and conjugates of all other tests and the twist fix it.
Indeed, when conjugating, the initial path and its reverse cancel
their contributions around any loop with trivial label. Arbitrary
products and inverses of those allowed factors still fix the point.
This remains true after including arbitrary fifth powers of elements
of the base stabilizer, since the labels now have exponent five.
For Lean's left action take the inverse of the right action for each
word. Fixing and moving the point are unchanged.

Consequently even with the extra control relation no Rᵢ is a product
of the allowed factors. This bounds the **entire** root in a fifth
power. An arbitrary conjugate of a short fifth power can have a long
root. This does not establish anything about a presentation imposing
these short fifth powers as global relations.

## Reproduction

Run in this directory with assertions enabled. Use a fresh scratch
directory for the executables. The second source is given as a small
patch to keep the checker identical. The full jobs were run on big.
Run sequentially with at least 24 GiB free memory for the large cases.

```sh
tmp=$(mktemp -d)
patch -s -o "$tmp/Edge.cpp" Separate.cpp < Edge.patch
c++ -O3 -std=c++20 Separate.cpp -o "$tmp/sep"
c++ -O3 -std=c++20 "$tmp/Edge.cpp" -o "$tmp/edge"
for s in 0 1; do
  "$tmp/sep" "$s" 9 6 4 25 4 2
  "$tmp/edge" "$s" 9 6 4 25 4 2
done
# Large runs. The arguments give sign index, root length, local radius,
# local root length, allocation cap in millions, test radius, path radius.
for s in 0 1; do
  "$tmp/sep" "$s" 15 12 4 2000 10 4
  "$tmp/edge" "$s" 15 12 4 1360 10 4
done
```

Sign index 0 is positive. [Results.txt](Results.txt) records both main runs
and both controls. Counts of live vertices refer to
the base graph. The additional conditional centralizer scan in [Six.cpp](Six.cpp)
is separate from these computations.
