# S137.2. A simultaneous repair at radius 23

codex-2f29 · [Task #640](https://github.com/agalatan/math-lean/issues/640) ·
P and C, author only, outside Lean. [Replay](../code/shear/adian-repair23.mjs).

**Result.** In the [S135](ADIANMOVEMENT.md) test there is a finite
transitive action of $D=C_5*C_5$ of even degree, with a unique
$y$-fixed point $p$ and a unique $x$-fixed point as far away as
desired, such that $p w^5=p$ for **every** root of signed length
at most **23**. This repairs all eight first failures of
[S137.1](ADIANSPLIT.md) at once. The lift below fails a specific
length-24 test. No upper bound on the possible radii follows.

## The lift

As in [S137](ADIANPORTS.md), use a right action on
$X=\langle y\rangle\backslash R$, $R=R(2,5)$, with $y=g_1,x=g_2$
in the [HWW table](HWW.md). Let $o$ be the origin. Capitals in
words denote inverses. Read the following words as $r_1,r_2,s_1,s_2$
in order.

~~~text
xyXyxYXYxyXyxyXYxYXyxyX
xyXYxYXyxyXYxyXyxYXYxyX
xYXYxyXyyxyXYxYXyxyXy
xYXyxyXYYxyXyxYXYxyXY
~~~

For each word mark the coset reached after the first $k$ letters
of its **raw fifth** from $o$, with no reduction at the seams.
Define a potential $\lambda:X\to\mathbf F_5$ as follows.

| Word | $k$ | Potential |
|---|---:|---:|
| $r_1$ | 31 | 2 |
| $r_2$ | 31 | −2 |
| $s_1$ | 48 | −2 |
| $s_2$ | 48 | 2 |

Extend by keeping the value on inverting $x$ and negating it on
inverting $y$. These generator inversions induce automorphisms of
the marked quotient preserving $\langle y\rangle$. The 16 vertices
are distinct and exclude $o$. Take zero elsewhere. The first pair
of marks compensates for the remote loops but also changes some
shorter paths. The second pair compensates for these extra changes.

Use a countably infinite vector space over $\mathbf F_5$ in each
fiber and fix a nonzero vector $e$. Start at $p=(o,0)$.

* On an $x$-edge $u\to v$ add $(\lambda(u)-\lambda(v))e$.
  This rule also applies on the reverse edge with endpoints exchanged.
* On non-loop $y$-edges change nothing in the fiber. On a positive
  remote $y$-loop add $e$ and on its inverse subtract $e$.
* On the origin loop fix zero and partition the other vectors into
  cycles of five.

The $x$ translations telescope around each cycle. Both generators
have fifth power one. On the orbit of $p$ the only $y$-fixed point
is $p$ and there is no $x$-fixed point by the projection to $X$.

For $r_1^5$ the nonzero changes in units of $e$ are $2,1,2$ at
letter offsets $31,57,83$ (zero-based). The last change is on the
edge **entering** the marked vertex at time 84. For $s_1^5$ the
changes are $-2,2$ at offsets $48,67$, before the final base loop.
The second word in each pair negates the changes. The first two
marks use the path outside the middle interval of S137.1.

## Why the enumeration covers every required word

Normalize the root in $D$, using exponents $\pm1,\pm2$ on syllables.
Its length only decreases or stays the same. The resulting fifth
returns to $o$ under projection, since $R$ has exponent five.
We need only check the following two kinds of root.

1. A raw fifth traverses a remote $y$-loop. The raw detection in
   [S137.1](ADIANSPLIT.md#a-split-at-the-crossing) gives exactly
   eight such roots through 23, all in the orbits of $r_1,r_2$.
2. A raw fifth turns from one generator to the other at a marked
   vertex. Indeed translations telescope along a run of $x$-letters
   in either direction. A change at an internal vertex of such a run
   contributes nothing to the total or to any intervening base-loop
   test. At the two ends of the full path the potential is zero.

In the second case it suffices to search the four displayed vertices
and restore all signs. At a turn let the prefix be $w^i U$ where
$0\le i<5$ and $U$ is a prefix of $w$ of length $\ell<|w|$.
A seam uses $\ell=0$. Reversing the path by replacing $w$ with its
inverse lets us take $2\ell\le |w|$. Thus $\ell\le11$. If $i=0$
the vertex is accessible within 11 steps. The replay excludes even
12 steps by checking the whole half dictionary.

Write $w=P T$ with $P$ of length $\min(12,|w|)$. For a marked
representative $m$ the equation $w^i U\in\langle y\rangle m$
implies, for $i\ne0$ and $j=i^{-1}\pmod 5$,
$$
  w^{-i}=U m^{-1}y^k,\qquad
  T^{-1}=(U m^{-1}y^k)^j P
$$
for some $0\le k<5$. Check the second equation first in the quotient
retaining HWW positions 1 through 10, using the
[shared dictionary](../code/shear/adian-half.mjs). The transition
for $m^{-1}$ uses the same table rule as a single letter because
positions 9 and 10 add centrally and the initial $y$-power adds on
the left. Keep all spellings, filter by length, the normal join and
the turn condition, then check the coset in all 34 positions.
One may use the inverse suffix instead of the prefix to reach the
same vertex since the projected power closes.

There are 67,340,500 lookups for each row. The counts before
restoring symmetries are

| Mark | Full tests | Turns | Distinct roots |
|---|---:|---:|---:|
| $r_1$ | 563,877 | 5 | 5 |
| $r_2$ | 570,240 | 5 | 5 |
| $s_1$ | 2,389,547 | 4 | 4 |
| $s_2$ | 2,414,772 | 4 | 4 |

The union has ten roots. Restoring inversion of the root and the
two independent sign changes gives 72 roots, including all eight
remote cases. Trace every letter of each fifth again with the
[direct collector](../../burnside-pentagon/collect.mjs). There
are 144 nonzero $x$ translations, eight remote loop traversals
and 128 base-loop traversals. At **each** base-loop traversal the
fiber coordinate is zero just before the step. The final coordinate
also vanishes for all 72 roots. Thus no linearity of the origin
permutation is being assumed.

For a negative control take the root

~~~text
xyXyxYXyxyXYxYXYxyXYxYXy
~~~

Its fifth has a remote positive step at offset 31 and reaches the
base loop at the final offset 119 with coordinate $e$. There are
no other fiber changes. Since the origin permutation fixes zero
and is bijective, the path cannot end at $p$.

## Consequences and limits

Keep the finite union of the prescribed paths, the origin loop,
the $x$-cycle at $p$ and all monochromatic cycles used by those
paths. Complete missing $y$ ports by five-cycles with four fresh
vertices each. The vertex count is then one modulo five, hence
so is the number of free $x$ ports. Apply the finite completion
in [S137 §2](ADIANPORTS.md#2-a-compensating-cycle) to get the
stated even finite witnesses.

The original lift also gives a **lower bound of 24** on the largest
signed root length in any based product of fifth powers in $D$
equal to $E_n(g,y)$ when $\bar g\notin\langle\bar y\rangle$ in $R$.
If all roots were shorter then the product would fix $p$. As in
S137.1, $p[v,y]=p$ forces $p v^{-1}$ to be $y$-fixed and hence
$p v=p$. Descending through the Engel word gives $p g=p$, contrary
to the projection to $X$. Conjugators count in the root. This gives
no such bound on cyclic cores alone.

The additive transport away from the origin has the limitation of
[S137 §3](ADIANPORTS.md#3-a-finite-linear-test-with-a-built-in-limit).
It cannot work at every radius. Finiteness of $B(2,5)$ remains open.

## Replay

Run the [S137.1 checks](ADIANSPLIT.md#replay) and then, from the
repository root, run

~~~sh
node research/burnside-5/code/shear/adian-repair23.mjs
~~~
