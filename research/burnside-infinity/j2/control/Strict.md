# A single left fifth power followed by strict cyclic reductions

Use the fixed orientation

```text
aabAABaBBabAbbABababABABaBabAbABabbabABBAB
```

in the signed alphabet, with uppercase for inverse letters. For every nonempty freely reduced root `r` of signed length at most ten, form `r^5 J₁` and freely and cyclically reduce. There are 118,096 choices, including conjugated roots and both signs. The starting word has at most 92 letters. A strict move replaces a cyclic interval matching **more than half** of a fifth power with the inverse of its complement, then freely and cyclically reduces. This test permits every rotation after the initial product. It excludes neutral moves and further expansions.

Run the standalone C++17 program with assertions enabled. It uses a 96 MiB table.

```sh
c++ -O3 -std=c++17 Strict.cpp -o strict
./strict
c++ -O3 -std=c++17 -DAUDIT Strict.cpp -o audit
./audit 5
c++ -O3 -std=c++17 -DAUDIT -DSTARTS_ONLY Strict.cpp -o startCheck
./startCheck
```

## Exhaustion

The code visits four first letters and three choices at each later position. At every search node of length n it tries all positive periods m with 5m < 2n. It represents the two bits of each letter in separate 128-bit masks, one for the generator and one for the sign. Bit i of `eq` tests equality of positions i and i + m modulo n. An interval qualifies exactly when these comparisons hold for at least floor(5m/2) + 1 − m consecutive positions. Repeated intersections with translated copies test runs of the required length, doubling the tested length until the last intersection.

For one contiguous run of comparisons only the maximal overlap is required, capped at the shorter of n and 5m. Extending an overlap by one matched letter changes the complementary replacement by a free cancellation, so it leaves its cyclically reduced result unchanged. If the run contains several capped intervals, sliding a full fifth power one step along it deletes the same letters up to rotation. Sliding an interval containing the entire word rotates its complement as well. If all comparisons hold, the same sliding argument covers the circle.

For overlap k, the inverse complement is the length 5m − k prefix of the repeated inverse root. The implementation uses three repetitions since the complement is shorter than 5m/2. When neither arc is empty, the maximality of the match prevents cancellation at either join. Otherwise the remaining arc is already freely reduced, and the code removes the common inverse ends.

Every recursive call strictly decreases length. To reuse a previously exhausted subtree the program stores all 2n letter bits and the length. The hash selects a slot and all three stored integers must agree. Hash collisions may evict a cached answer and cause repeated work. They cannot prune an unvisited word. Normalizing by rotation sometimes improves cache reuse.

## Cross-check

The `AUDIT` build recomputes all children at each expanded node using literal strings, every cyclic starting position, every period, and every eligible overlap length. It compares the sets after taking the least rotation. Through length five, the two calculations agreed on all 9,310 expanded nodes for 484 roots.

The separate `STARTS_ONLY` check compares the children at every one of the 118,096 initial products. The comparison passed for all of them. The optimized traversal reported 629,240 outgoing edges before collapsing equivalent rotations. The minimum length immediately after multiplying and cyclically reducing is 43, attained by the root A.

## Result

The full strict search over the 118,096 inputs expanded 217,201,042 nodes and traversed 1,121,535,577 edges, with repeated expansions possible after cache eviction. **The minimum reachable length is 42.** Deleting the newly introduced five copies of the root a attains this bound. This calculation rules out a single left multiplication of the specified size followed entirely by strict overlap reductions as a way to shorten this particular spelling of J₁.
