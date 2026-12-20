# J₂ with basis changes at every step

Take the literal input `aabABABaBBabAbABababABBABaBabAABabbabAbbAB`. Work in alternating syllables of the free product of two cyclic groups of order five. Every exponent is reduced to 1, 2, 3 or 4 after merging adjacent syllables from the same factor. Reduce the cyclic seam as well. A syllable of exponent 1 or 4 has signed length one, and one of exponent 2 or 3 has signed length two.

The checker enumerates all 1,062,880 nonempty freely reduced roots of length at most twelve. Prepend the fifth power of the root to the given input before doing any rotation or substitution. Of these inputs 52,478 have at most 50 syllables after reduction, giving 2,539 initial classes. The search imposes the same 50-syllable cap at every subsequent step.

Each class identifies cyclic rotations, inversion, interchange of the two generators and arbitrary nonzero powers of either generator. In a cyclic string of exponents with the first generator unnamed, these operations amount to cyclic rotations, reversal and independent nonzero scaling on even and odd positions. For each orientation the least representative has its first two exponents equal to 1, fixing both scalings. This is how `canon` compares exact strings. The function `weight` minimizes signed length independently on the two parities. Multiplication by 2 interchanges short and long exponents.

From each canonical representative try both choices of an ordered pair of generators x,y and all sixteen pairs of nonzero residues p,q. Replace x by (xy^q)^p while keeping y fixed. This is invertible in the exponent-five variety, by powering with the inverse of p modulo five and then multiplying on the right by y^(-q). In the search, normalized syllable length and signed length may both increase.

Also use cyclic intervals with even period m beginning at any syllable. Take the longest matched length k up to five periods and at most one lap of the current word. Whenever k ≥ 2m, replace the match by the inverse of the unused suffix of the fifth power and normalize. Before trying a move at length n the checker also requires n + 5m − 2k − 2 ≤ 50. This allows for the two possible merges at the ends. This search uses a syllable test. In particular it admits matches of exactly two complete periods.

Compile and run from this directory.

```sh
c++ -O3 -std=c++20 full.cc -o full
./full
```

The full run exhausts **437,258 classes**. The minimum syllable length is 36, attained by 13 classes. Only the original class attains the minimum signed length of 42.

The final `end` line gives processed, discovered and pending class counts. A zero pending count means exhaustion under these rules. In the numerical table the columns give a length, the number of classes at that minimum signed length, and the number at that syllable length.

This finite search tests a particular set of transformations on normalized words. It gives no unrestricted lower bound on vanishing in the free Burnside group.
