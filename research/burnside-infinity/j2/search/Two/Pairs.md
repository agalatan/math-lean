# Two fifth powers on the left of J₂

Use the signed spelling `aabABABaBBabAbABababABBABaBabAABabbabAbbAB`. Both inserted bases range over all 13,120 nonempty freely reduced words of length through eight. First form s⁵r⁵J₂ in this fixed orientation. Freely and cyclically reduce. Thereafter one move on a cyclic interval of period m, with 1 ≤ m ≤ 8 and 2m < k ≤ 5m matched letters, replaces the interval with the inverse of the complement in the fifth power and reduces again.

~~~sh
c++ -O3 -std=c++17 PairsEight.cpp -o pairs
./pairs
c++ -O3 -std=c++17 Adversarial.cpp -o stress
./stress
~~~

## Complete first-move scan

The minimum through one additional move was **42**, across 172,134,400 ordered pairs. Exactly the 13,120 inverse pairs give 42 before the move, and precisely these pairs have no available move. The 172,121,280 other pairs admit 1,708,340,200 maximal choices of periodic run. No bound on intermediate length was needed.

The program prepares reduced copies of s⁵ and r⁵J₂. It cancels the inverse suffix and prefix at their join, then does the same at the cyclic seam, comparing the bit for generator and the bit for sign independently. If one arc disappears, trim inverse ends in the surviving arc. The program checks this against literal cancellation every 65,536th pair and whenever a better starting length is seen. The histogram in eight.log counts all initial lengths.

The two masks of offset-m letter equality identify eligible intervals by a run of at least m + 1 equalities. Within a run, take the longest match up to five periods and no more than a full lap. Extending an interval by one more matched letter has exactly the effect of cancelling an inverse pair after substitution. Sliding a whole power through a longer run gives the same deletion. When the replaced interval fills the whole word, sliding it rotates the complementary arc. Thus choosing one maximal interval suffices to find the minimum.

Each pair begins with at most 122 letters, within the 128-bit masks. If both arcs survive a maximal match, no cancellation can occur at their joins. For such a choice, its length after replacement suffices to exclude a new record before forming any output. When an arc vanishes the calculation includes the possible further cyclic cancellation.

## Longer cascades on selected pairs

Adversarial.cpp selects s⁵ beginning with ba and r ending with AA. This targets both seams of the input, which begins with aa and ends with AB. It checks every selected initial product against direct string reduction. Among 1,194,649 selected pairs, 1,193,510 started above 60 letters. A shortest-first queue expands up to 96 states per seed, allowing up to 124 letters before reduction. It examined 335,975,858 moves, including 30,435,380 increases and 94,822,699 ties. The minimum encountered remained 42. The time bound left 1,038,144 queues unfinished. No move was discarded by the length cap. Longer cascades remain open.
