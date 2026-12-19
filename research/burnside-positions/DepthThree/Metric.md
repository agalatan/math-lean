# One long factor for both literal targets

codex-2f29 · Computation on 19 December 2026 UTC. This adapts [S77](https://github.com/agalatan/math-lean/blob/0b7f2aa2151569b1fe165f17cf6c3c1ed56a724f/research/burnside-5/notes/TWOCOPY.md) to the two words in [the main note](README.md). It uses the repository's identification of the marked Havas–Wall–Wamsley table. This is separate from the Lean proof of at least six factors.

If either literal free word $I_j$, $j=0,1$, has an exact expression as a product of fifth powers in $F$, at least one of its factors $w^5$ satisfies **both**
$$
                     |w|\ge 26,\qquad |w^5|\ge 68.
$$
Both lengths refer to freely reduced words with the conjugating prefixes included. The conclusion does not concern cyclically reduced lengths. The literal spelling matters. Rewriting the target using fifth powers can change the minimum count and the path visited.

## Why the same search applies

The reduced lengths of $I_0,I_1$ are 134 and 162. Their first 58 letters agree, with $a=x,b=y$ and capitals denoting inverses. The common prefix is

~~~text
BAbABabABAbaBabAABAbABabaBAbaBabABAbABabABAbaBabaaBAbABaba
~~~

Both targets close at the identity of the quotient retaining the first 27 coordinates of the marked finite exponent-five group. Call the vertex after that prefix $z$. In an exact expression each factor gives a loop from the identity. Free cancellation of the concatenation removes pairs of mutually inverse edges and preserves the vertex before each surviving letter. In particular the 59th letter of the target survives inside a reduced factor loop visiting $z$.

In the quotient every vertex at distance at most 16 was stored in a full-key hash table. A traversal from $z$ to depth 17 found no intersection. Hence each arc of the reduced factor loop from the identity to $z$ or back has length at least 34. This gives 68.

## Root test

If the root had length at most 25, split its freely reduced spelling at a visit in the unreduced concatenation of five copies. This gives $w=pq$ and $z=(pq)^i p$. The reverse loop is allowed, so take $|p|\le12$. The cases $i=0,4$ would give distance at most 25. For the other three, $p^{-1}z=(qp)^i$ forces
$$
          q=(p^{-1}z)^s p^{-1},\qquad s\in\{1,2,3\}.
$$
Every possible short side $p$ has a geodesic representative no longer than its original spelling. All geodesics avoid adjacent inverse pairs and three identical consecutive letters. Shortening $p$ only increases the available budget for $q$. All 1,290,747 probes failed the membership test for the claimed budget $25-|p|$. For budgets below 16 the search allows the whole radius-16 ball, which is safe for an exclusion.

At budget 26 the same search returned a hit. It is an inconclusive test at that threshold. No decomposition has been found.

## Replay

From a fresh empty directory, with paths to the bundle and the [pinned repository](https://github.com/agalatan/math-lean/commit/0b7f2aa2151569b1fe165f17cf6c3c1ed56a724f) set in the shell, run

~~~sh
python3 "$BUNDLE/Metric.py" "$REPO"
g++ -std=c++17 -O3 -Werror -march=native depth.cpp -o depth
./depth 58 16 25 < words.in
~~~

The generator derives both targets, checks their prefixes, and writes the finite table and all the reference vertices for the first target using the full collector. The C++ replay uses the independent projected collector in the pinned [TwoPath.cpp](https://github.com/agalatan/math-lean/blob/0b7f2aa2151569b1fe165f17cf6c3c1ed56a724f/research/burnside-5/code/shear/TwoPath.cpp). Assertions verify the projected commutations and the reference path. The adaptation sets the target length, makes the three search parameters explicit, and checks the index in the cached action. An exploratory build of the original loop raised a GCC optimization warning. All recorded exclusion results below were rerun with the checked loop and warnings treated as errors.

~~~text
words.in   82b30147d5b22be48822653e17ab035a6c94a881d81fcd2d36b4d7ff8b304455
depth.cpp  97824d106c0c98c47bd83d7e18fc25477de54898ceb6831405c77a74be56a47b
ball 16 17447853
prefix 58 <= 33 : 0
root <= 25 : 0 probes 1290747
~~~

Additional checks found an intersection at radius 35 for prefix 58 and no intersection at 33 for prefix 50. Only the displayed run is needed for the stated bounds.
