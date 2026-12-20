# The square of J₂ and products of rotations

The input J₂ is `aabABABaBBabAbABababABBABaBabAABabbabAbbAB`. Its alternating exponents modulo five are `214444131141441111434414113412114244`. The unmodified square has 72 syllables and 84 signed letters.

## Two fifth powers

For each pair r,s of freely reduced nonempty words up to the stated root bound, start with r⁵s⁵J₂². This covers s⁵J₂²r⁵ by cyclic rotation. No length test is made until after the second insertion. The exact prefix and suffix index described in [TwoFifths.md](../TwoFifths.md) covers 172,134,400 ordered pairs for bound 8 or 1,129,713,894,400 for bound 12, counting roots with equal fifths separately.

| Log | Root bound | Syllable cap | Admitted pairs | Seed classes | Exhausted classes |
|---|---:|---:|---:|---:|---:|
| a80.log | 8 | 80 | 1,048,407 | 160 | 109,477 |
| a82.log | 8 | 82 | 2,105,315 | 619 | 597,468 |
| b78.log | 12 | 78 | 271,181,067 | 65 | 24,061 |
| b80.log | 12 | 80 | 382,039,214 | 256 | 129,853 |
| b82.log | 12 | 82 | 737,264,162 | 1,039 | 707,616 |

All five runs attained minimum syllable length 72 in 83 classes and minimum signed weight 84 in a single class.

## Products of rotations

If g is the value of J₂, then any two rotations have values conjugate to g. If their product is the identity, g is conjugate to its inverse. Conjugation by an element of an exponent-five group has fifth power the identity, so iterating the conjugation five times gives g = g⁻¹. This forces g = 1. The converse follows immediately. Thus each product is an equivalent test for triviality.

The generated file seeds.tsv contains 903 unordered pairs with repetition, one for each pair of the 42 rotations. The entries are zero-based offsets and their reduced product. The search uses the third column as its input.

| Log | Seed cap | Subsequent cap | Minimum copies | Seed classes | Discovered | Pending |
|---|---:|---:|---:|---:|---:|---:|
| all70.log | 74 | 70 | 2 | 232 | 188,440 | 0 |
| w70.log | 70 | 70 | 1.5 | 108 | 637,073 | 0 |
| p72.log | 72 | 72 | 2 | 228 | 650,000 | 187,794 |
| p74.log | 74 | 74 | 2 | 232 | 700,000 | 309,610 |

Each run reached 96 classes of minimum observed syllable length 62 and five classes of minimum observed signed weight 76. The last two runs stopped at their class guards. These results concern only the stated transformations and search limits.

The pair (0,17) reaches 62 syllables and 76 signed letters simultaneously. After normalization and canonicalization its first five letters are ababa. Replace them by BABAB, the inverse of the unused suffix of (ab)⁵. Normalize and canonicalize, then send b to ba while fixing a and canonicalize again. The script [witness.py](witness.py) verifies this independently and records every orientation and scaling on standard output. The resulting spelling is

```
ababAbbAAbAbbAABababAbbABaBabABABabbabAbABaaBBabbababbabAbABaabABBABaBBabAAB
```

## Closure and reproduction

Normalize each state cyclically in the free product of two cyclic groups of order five, modulo independent unit scaling of each factor, rotation and reversal. The weight is the least number of signed letters after these scalings. Each expansion tries x ↦ (xyᵏ)ʳ for all nonzero k,r modulo five, with the other generator fixed, in both generator orders. At every cyclic starting point and even period m, take the longest match t up to the smaller of one lap and five periods. If t ≥ 2m (1.5m for wide.cc) and n + 5m − 2t − 2 ≤ cap at current length n, substitute the inverse of the unused suffix of the fifth power. Every resulting normalized state must fit the subsequent cap.

The final line in each search log lists processed, discovered and pending totals. The histogram columns give length, count at minimum signed weight and count at syllable length. The second program argument guards the total number of classes.

```sh
(cd ../.. && python3 -B Rotations.py) > seeds.tsv
c++ -O3 -std=c++20 sq.cc -o sq
c++ -O3 -std=c++20 rotpairs.cc -o rotpairs
c++ -O3 -std=c++20 allpairs.cc -o allpairs
c++ -O3 -std=c++20 wide.cc -o wide
./sq 80 500000 8 > a80.log
./sq 82 1100000 8 > a82.log
./sq 78 500000 12 > b78.log
./sq 80 500000 12 > b80.log
./sq 82 900000 12 > b82.log
./allpairs 70 550000 < seeds.tsv > all70.log
./wide 70 650000 < seeds.tsv > w70.log
./rotpairs 72 650000 < seeds.tsv > p72.log
./rotpairs 74 700000 < seeds.tsv > p74.log
python3 witness.py > witness.log
```
