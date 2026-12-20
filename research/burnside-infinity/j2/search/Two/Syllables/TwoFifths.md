# Two fifth powers on J₂

The input is `aabABABaBBabAbABababABBABaBabAABabbabAbbAB`. Its alternating exponents modulo five are `214444131141441111434414113412114244`. Each root ranges independently over nonempty freely reduced words in a, b and their inverses through the length indicated. The runs with maximum length 8 preceded the corresponding runs with maximum length 12.

The **same seam** runs use r⁵s⁵J₂, cyclically equivalent to s⁵J₂r⁵. There is no cap on the intermediate word. The **rotated** runs cyclically normalize s⁵J₂ in the free product of two cyclic groups of order five, then prepend r⁵ at every rotation of its minimum signed spelling. The latter is formed by spelling exponents 1, 2, 3, 4 as 1, 2, −2, −1 respectively. Here all caps count syllables. The second cap applies after both insertions and at every subsequent step.

| Log | Mode | Root bound | First cap | Second cap | Admitted pairs with rotations counted | Seed classes | Exhausted classes |
|---|---|---:|---:|---:|---:|---:|---:|
| b48.log | Same seam | 8 | none | 48 | 2,920,910 | 1,658 | 95,020 |
| b50.log | Same seam | 8 | none | 50 | 3,402,716 | 4,032 | 377,324 |
| d48.log | Rotated | 8 | none | 48 | 141,250,923 | 16,962 | 214,239 |
| c50.log | Same seam | 12 | none | 50 | 1,319,364,706 | 11,973 | 569,985 |
| e48.log | Rotated | 12 | 50 | 48 | 49,539,595,887 | 20,259 | 225,134 |

All five runs attained minimum signed length 42 in the original class only and minimum syllable length 36 in 13 classes. This gives no conclusion about unbounded reductions.

## Index

Equal linear normal forms of fifth powers have identical effects, so the program tracks multiplicities. At maximum length 8 the 13,120 roots give 7,521 different powers. At maximum length 12 the 1,062,880 roots give 428,737 powers.

Write X for the normalized r⁵ and Y for the inverse of the right-hand word, including its rotation when applicable. Call the syllable lengths n and m. In XY⁻¹, equal suffixes cancel at the internal join, and equal prefixes cancel at the cyclic join. Remove a maximal common prefix and then a maximal common suffix of what remains. If both words still have a syllable, the seams can only merge two syllables on each side, reducing the combined length by at most two further syllables. Otherwise we have already removed min(n,m) syllables from each side. Thus the sum of the two match lengths is at least

    k = min(n,m,max(0,ceil((n+m−cap−2)/2)))

for any admitted pair. Sorting by length then by prefixes and separately by suffixes, the program joins on either a prefix of at least ceil(k/2) or a suffix of at least floor(k/2)+1 with shorter prefix. A final exact cyclic normalization checks the cap. A direct scan in brute.cc of all 56,565,441 compressed pairs at maximum length 8 and cap 48 agreed with the index on 10,033 passing compressed pairs, the raw count and the seed class count.

## Closure

Canonicalization identifies rotations, reversal and independent nonzero scaling modulo five on the two syllable parities. The signed weight is minimized over those scalings. From each canonical state try either orientation of the generator pair x,y and all 16 substitutions x ↦ (xyᵏ)ʳ, y ↦ y for k,r between 1 and 4.

For every even period m and every starting point on the cyclic word of length n, take the longest periodic match t up to the smaller of n and 5m. When t ≥ 2m and n + 5m − 2t − 2 ≤ cap, replace the match with the inverse of the unused suffix of that fifth power. Normalize and test the cap after each move, including substitutions. Exhaustion refers to exactly these rules and caps.

## Reproduction

The extra argument 85 exceeds the maximum possible first-stage length of 76 in the length-8 rotated run. The second argument is a guard on the number of discovered classes. None of the five closure searches reached the guard. The last line lists the processed, discovered and pending totals. The separate brute-force seed check uses a zero guard to skip full closure.

```sh
c++ -O3 -std=c++20 pair.cc -o pair
c++ -O3 -std=c++20 rot.cc -o rot
c++ -O3 -std=c++20 brute.cc -o brute
./pair 48 520000 8 > b48.log
./pair 50 850000 8 > b50.log
./rot 48 650000 8 85 > d48.log
./pair 50 850000 12 > c50.log
./rot 48 750000 12 50 > e48.log
./brute 48 0 8
```
