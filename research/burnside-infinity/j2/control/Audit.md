# Checking reductions that include ties

Run `c++ -O3 -std=c++17 Audit.cpp -o audit && ./audit` with assertions enabled.

The initial word is the free and cyclic reduction of the fifth power of the chosen root followed by the fixed spelling of J₁. The literal checker tries every start, period m and overlap length k satisfying 5m ≤ 2k, k ≤ 5m and k ≤ the current length. It replaces the matching arc by the inverse of the complement and freely and cyclically reduces. Children are identified by their least cyclic rotation. No inversion or other generator symmetry is used.

The literal child set is compared at each visited word with a bit-parallel generator that takes the maximal overlap per run. All 118,096 nonempty reduced roots of length at most ten are checked for their first move. For the 484 roots of length at most five, the literal sets themselves drive a full breadth-first traversal. An exact visited set of cyclic strings makes equal-length loops harmless.

| Coverage | Source words | Distinct directed edges | Equal-length edges | Minimum source length | Minimum child length |
|---|---:|---:|---:|---:|---:|
| Initial products through length ten | 118,096 | 763,857 | 134,617 | 43 | 42 |
| All reachable words through root length five | 10,999 | 42,746 | 14,514 | 42 | 42 |

Edge counts deduplicate children within each source. All child sets agreed exactly. This audit alone does not determine the minimum after multiple moves for roots of lengths six through ten.
