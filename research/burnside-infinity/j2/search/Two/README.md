# Search after two fifth powers

J is the word in ../J2.txt. Uppercase denotes inverse. Each of r and s varies over every nonempty freely reduced word on a,b,A,B up to the stated bound. This includes conjugated bases such as a b A. A freely unreduced base has the same fifth power as its shorter freely reduced spelling. Rotating s⁵r⁵J also covers r⁵Js⁵ and Js⁵r⁵. Both orders of the bases are included.

## Results in signed letters

| Input | Bound per base | Cap | Pairs meeting cap | Cyclic starting words | Cyclic words visited | Minimum |
|---|---:|---:|---:|---:|---:|---:|
| s⁵r⁵J | 8 | 66 | 123,863 | 109,126 | 7,651,817 | 42 |
| s⁵r⁵J² | 8 | 108 | 123,863 | 109,126 | 8,232,043 | 84 |
| s⁵r⁵J | 12 | 66 | 1,951,881 | 872,241 | 12,459,640 | 42 |
| s⁵r⁵J² | 12 | 108 | 1,951,881 | 872,241 | 13,040,411 | 84 |
| s⁵Jr⁵J | 12 | 108 | 1,132,980 | 566,756 | 15,735,296 | 84 |
| (s⁵r⁵J)² | 12 | 108 | 1,070,801 | 4,673 | 6,351,102 | 84 |

In each row exactly one cyclic word attained the minimum, the original J or J². In particular s⁵Jr⁵J starts at a minimum of 86 before the subsequent moves. The final row first reduces s⁵r⁵J cyclically and then doubles it. Counts in different rows overlap.

The cap applies to freely and cyclically reduced products after both insertions and at every subsequent step. No intermediate bound is imposed between the two insertions. Longer reduced products are excluded. Pairs.md gives an additional check of the unsquared case through one follow-up move with bases and periods up to eight with no length bound. Syllables/TwoFifths.md and Syllables/squared/Square.md use different caps and admit basis changes.

## How to cover the ordered pairs

The number of bases is 2(3ᴸ − 1). The direct loop Pairs.cpp tests all 172,134,400 ordered pairs for L = 8. At L = 12 there are 1,129,713,894,400. The index rejects pairs for which it can prove that the reduced length exceeds the cap. For s⁵r⁵J and s⁵r⁵J² it had to reduce 4,919,541 candidate pairs each. In both tests exactly the 1,062,880 pairs s = r⁻¹ attained the original length immediately.

Write the circular product as PT where P and T are freely reduced. For adjacent insertions take P = red(s⁵) and T = red(r⁵J) or red(r⁵J²). For separated insertions take P = red(s⁵J) and T = red(r⁵J). Let n and m be their lengths and H the cap. For an eligible product at least

    K = min(n,m,max(0,ceil((n+m−H)/2)))

pairs of letters must cancel at the two joins combined. Either an entire side disappears, giving min(n,m) cancellations there, or all cancellations occur at the two joins. At least one join therefore contributes d = ceil(K/2) matches. Index P and P⁻¹ by length and prefix, compare with the prefixes of T⁻¹ and T, and process only one copy of pairs matching both joins. Finally freely and cyclically reduce these candidates and test the actual length. The two-bit prefixes store up to 60 letters, enough for all these queries. For L = 8 the eligible rows from the index agreed with direct enumeration for both J and J².

## Moves and checks

In a cyclic word of length n, take a contiguous interval of k letters matching the beginning of v⁵ with p = length(v) and 2p < k ≤ min(5p,n). If v⁵ = XY and X is the interval, replace X with Y⁻¹. Freely and cyclically cancel, then test the cap. This includes ties and growth. A bare substitution of exactly two periods with no additional cancellation is excluded in this signed-letter search. All periods fitting the word are tried, even above 12.

Extending a match by one letter amounts to a free cancellation in the result. Sliding the deletion of five copies within a longer periodic run gives the same word. When the entire circle matches, shifting within the run rotates the complementary interval. Thus it suffices to use maximal runs and explicitly trim ends when one of the two arcs vanishes. The queue stores the exact letter and sign masks and length after cyclic canonicalization. Hashes only choose a bucket. No depth bound was used. DONE means the queue was exhausted.

CheckMoves.cpp compares full child sets with literal string substitution at every position and every matching length on every 503rd row from the three length-12 input files. This is a sample of 10,015 rows in all. See auditSq.log. The independent smaller run in ../Full.cc checked every state of the length-10 single-insertion search with cap 65.

## Reproduction

Use a C++17 compiler supporting unsigned 128-bit integers. Run from this directory. The regenerated TSV files can occupy several hundred megabytes. The final integer on each queue command is a guard on discovered states. The runs listed here all ended below the guard.

~~~sh
for tool in Pairs Index Explore Square Separate CheckMoves
do
  c++ -std=c++17 -O3 "$tool.cpp" -o "$tool"
done
export LC_ALL=C
./Pairs 66 > pairs.log
./Index 8 66 audit.tsv > auditIndex.log
sort small.tsv > direct.sorted
sort audit.tsv > index.sorted
cmp direct.sorted index.sorted
./Explore 66 18000000 < small.tsv > small66.log
./Pairs 108 square > square8.log
./Index 8 108 sqcheck.tsv square > sqindex8.log
sort small.tsv > direct.sorted
sort sqcheck.tsv > index.sorted
cmp direct.sorted index.sorted
./Square 108 11600000 < small.tsv > sq8search.log
./Index 12 66 big.tsv > index12.log
./Explore 66 19200000 < big.tsv > big66.log
./Index 12 108 sqbig.tsv square > square12.log
./Square 108 16600000 < sqbig.tsv > sq12max.log
./Separate 12 108 sep12.tsv > sep12.log
./Square 108 23500000 < sep12.tsv > separateComplete.log
awk 'length($3)<=54 { print $1,$2,$3$3 }' big.tsv | ./Square 108 9000000 > doubled.log
./CheckMoves 108 < sqbig.tsv > auditSq.log
./CheckMoves 108 < sep12.tsv >> auditSq.log
./CheckMoves 66 < big.tsv >> auditSq.log
~~~

## Products of different rotations

Take any two cuts of J and call the two arcs U,V. The product of rotations is (UV)(VU), a cyclic rotation of U²V². Since the cube is inverse to squaring in exponent five, U²V² = 1 iff U = V⁻¹. This preserves the identity test. It need not preserve the group element. The two cuts at offsets 7 and 41 give the 76-letter test verified in ../J2Square.lean.

There are 903 unordered pairs of cuts allowing repetition, since reversing the order gives a rotation. They yield 441 starting cyclic words. The cap-108 search visited 4,219 words with minimum 76. Variants.py generates the three variant programs from the main sources, including the follow-up experiment on the specific 76-letter test with two fifth powers.

~~~sh
python3 Rotations.py > rot.tsv
python3 Variants.py
for tool in Rot Short ShortIndex
do
  c++ -std=c++17 -O3 "$tool.cpp" -o "$tool"
done
./Rot 108 4500000 < rot.tsv > rot108.log
for n in 8 12
do
  ./ShortIndex "$n" 100 "short$n.tsv" > "shortindex$n.log"
  ./Short 100 27000000 < "short$n.tsv" > "short$n.log"
done
~~~

For the 76-letter test the cap of 100 allowed 24 extra letters. With bases through 8 there were 123,458 eligible pairs, 108,729 starting classes and 13,540,700 visited classes. Through 12 there were 1,953,767 eligible pairs, 874,184 starting classes and 18,551,273 visited classes. Both searches reached a minimum of 76 in just one class. The length-12 log is short12.log.
