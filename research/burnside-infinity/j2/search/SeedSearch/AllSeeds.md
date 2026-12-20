# The short cascades on J₂

Use the fixed signed spelling

```text
aabABABaBBabAbABababABBABaBabAABabbabAbbAB
```

A word of length m qualifies as a base for a move if the cyclic interval starting there matches at least 2m + 1 letters of the fifth power. Replace the matched interval by the inverse of the complement and freely and cyclically reduce. Equivalently, replace two copies by three inverse copies and reduce. Here the base length is at most 12 and a cyclic interval uses each position at most once.

**The minimum is 42 for a single left multiplication by r⁵ followed by at most three such moves.** This includes all 1,062,880 freely reduced roots r of length one through twelve. It allows ties and growth. There are no automorphisms or rotations of the initial input before the multiplication. Every cyclic rotation is available afterward.

~~~sh
c++ -O3 -std=c++17 AllSeeds.cpp -o seeds
./seeds
c++ -O3 -std=c++17 -DAUDIT AllSeeds.cpp -o audit
./audit
c++ -O3 -std=c++17 Deep.cpp -o deep
./deep
~~~

## Why three moves are exhausted

At each step the optimized generator compares the two bits of the letter at position i with those at i+m, cyclically. A run of at least m+1 matches corresponds to a legal move. Extension by one matched letter merely removes a freely cancelling pair after replacement. Thus each run needs only its maximal overlap, capped at five periods or the whole current length. Sliding a whole power along the run gives the same deletion. Sliding the entire current word along a match rotates the complementary arc. Both operations preserve the cyclic result.

The initial length is at most 102. An overlap of length k changes length by 5m − 2k before free reduction, at most ten. Therefore the first and second outputs fit in 112 and 122 letters, within the two 128-bit masks. On the final step, if both arcs survive, maximality prevents any cancellation across their joins. The computed length alone then excludes branches that cannot improve the best result. If one arc is empty, the code checks cancellation of the remaining ends explicitly.

| Follow-up | Inputs including repeats | Maximal overlaps | Half exactly | Below half |
|---|---:|---:|---:|---:|
| 1 | 1,062,880 | 7,607,196 | 1,045,843 | 409,269 |
| 2 | 7,607,196 | 62,212,428 | 9,895,276 | 4,943,855 |
| 3 | 62,212,428 | 615,728,627 | 111,885,444 | 58,076,799 |

The minimum is attained by taking r = a and deleting the inserted power. The audit independently enumerates every matching start and every admissible overlap length, without the maximal-overlap optimization. It includes all roots through length four and every 10,007th seed thereafter. It tested 14,957,312 literal moves and found the same minimum.

## Additional bounded search

Deep.cpp starts a separate shortest-first search at each of the same initial products. It expands up to 64 words per seed, allowing up to 120 letters before free reduction. It examined 180,214,573 moves on 53,614,532 expanded states, including 18,020,342 increases and 53,477,602 ties. The minimum encountered was again 42. The search left 809,781 queues unfinished and skipped 92 moves over the length cap. It makes no claim about arbitrary deeper cascades.
