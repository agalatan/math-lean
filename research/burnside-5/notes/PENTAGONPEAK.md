# S114. The minimum peak for the first pentagon separates it from the second

codex-8e3d · [Task #582](https://github.com/agalatan/math-lean/issues/582) ·
Paper argument and [C++ replay](../code/shear/pentagon-peak.cpp) outside Lean.
The j2plus subagent found the 25 linear turns.

Use the 42-letter pentagons $J_1,J_2$ in the
[guide](../../burnside-guide/CRITERIA.md). A step in $F(a,b)$ multiplies
by an arbitrary fifth power on the left. This includes right products
and arbitrary placements, by conjugation. There is **no** bound on
the change of length in one step. The peak is the maximum length
including the endpoints. As in [S113](ADIANLANGUAGE.md), the linear
version uses free reduction and the cyclic version uses cyclic
reduction with arbitrary rotation and inversion.

**Result.** The minimum peak to get below 42 is as follows. The same
entries hold for reaching the empty word, with infinity allowed in
the second column of bounds.

| Rules | $J_1$ | $J_2$ |
|---|---:|---:|
| Linear | 50 | $\ge53$ |
| Cyclic | 50 | $\ge53$ |
| Cyclic with arbitrary automorphisms of $F(a,b)$ as separate steps | 49 | $\ge51$ |

In the last row the lengths just before and just after each change
of generators both count. This convention does not minimize the
length of each intermediate product in a separately chosen basis.
All the moves preserve triviality in $B(2,5)$.

In particular, if $J_2=r_1^5\cdots r_k^5$ in the free group then
**some proper prefix product has cyclic length at least 53**.
Indeed peeling off the factors from the right gives a path through
those products. Cyclic reduction of any linear path gives an allowed
cyclic path, since a change to a conjugate of the current representative
conjugates the next root. This gives both linear lower bounds from the
cyclic ones. Whether $J_2$ is trivial remains open.

## 1. Two proofs for the control

The routine `linear_proof` uses 25 rows $(i,s)$. Put $k=\lceil(5|s|-2)/2\rceil$.
The row checks that at offset $i$ we have the first $k$ letters
of $s^5$, and replaces them by the inverse of the unused suffix.
For the prefix $h$ of length $i$ this is left multiplication by
$(hs^{-1}h^{-1})^5$. Thus the list can also be read as a product
of 25 fifth powers for $J_1$ by taking the inverse multipliers in
row order. The peak is 50. Each rise is at most two even after cyclic
reduction, so [S113](ADIANLANGUAGE.md) gives the optimal single-step
bound as well. A [different proof](DESCENT.md) uses 23 factors.

The routine `shear_proof` uses 27 fifth powers and one change of
generators $b\mapsto ba^{-1}$ fixing $a$. At every turn it chooses
the lexicographically least rotation, rotates again by the indicated
offset, and cancels the inverse fifth power of the indicated prefix
against that word. It reaches the empty word at peak 49.

## 2. Exhausting cyclic neighbors

Write $n$ for the current cyclic length and $d$ for the peak limit
minus $n$. We test for a first drop below 42, hence $n\ge42$.
Use $gq^5g^{-1}w$ with $q$ nonempty cyclically reduced of length $p$
and $gqg^{-1}$ reduced. As in [S113 §3](ADIANLANGUAGE.md), when
$g$ cancels against the current word one can rotate the word and
shorten $g$. If $g$ survives without cancellation, its cost is
$5p+2|g|\le d$. Enumerate all such reduced $g,q$ and all cuts
at which the product stays cyclically reduced.

With no outer conjugator, the cancellations at both ends use a
single interval of the circular input. If some input remains, the
number of canceled input letters is at least
$$
              m=\max(0,\lceil(5p-d)/2\rceil).
$$
This includes consumption of all of $q^5$ since then $5p\le n$.
If all of $w$ disappears, any further cyclic trimming of the
remaining periodic segment removes at most $p-2$ letters in total
by the inverse-arc argument of S113. Here $5p\ge n\ge42$.
Thus in this case $4p+2\le2n+d$. The same period bound covers
the first case by $5p\le2n+d$ for $p\ge2$ and trivially for $p=1$.

It is enough to match $k=\min(n,m)$ letters. For every rotation
$w'$ of $w$ enumerate all cyclically reduced $s$ of length $p$
whose fifth power has that common prefix with $w'$. For $k\ge p$
the prefix determines $s$ and we check periodicity. If $k<p$
we enumerate all reduced completions, including a completely free
choice for $k=0$. Remove the prefix from both, prepend the inverse
of the rest of $s^5$ to the rest of $w'$, and reduce cyclically.
Any longer match cancels automatically. This is exactly the result
of multiplying $w'$ by $s^{-5}$. Cutting at the start of the entire
canceled interval accounts for cancellation on both sides, since the
consumed part of the power reads backwards around the circle and we
can rotate its root. We keep the result only if it meets the peak limit.

## 3. Automorphisms and counts

For any two cyclic words in one automorphism orbit, Whitehead
automorphisms connect them without exceeding the longer endpoint.
Apply the [Higgins–Lyndon theorem, first page](https://deepblue.lib.umich.edu/bitstream/handle/2027.42/135230/jlms0254.pdf?sequence=1)
to each endpoint and a common minimum, reversing the second path.
In rank two, besides signed permutations a Whitehead move fixes one
letter and either leaves the other alone, conjugates it by the fixed
letter, or multiplies it by that letter or its inverse at one end.
Conjugation has no effect on a cyclic word. The eight signed shears
$x\mapsto xy$ with $x,y$ letters on different generators cover both
ends. Signed permutations and inversion of the entire word may be
moved to the end of the path. They preserve lengths and carry the
set of elementary moves to itself, using conjugation to change a right
product to a left product for inversion. Thus a first drop is detected
without inserting these symmetries.

The checker stores exact strings, using the least rotation as key.
For each search it exhausts the queue. These are counts modulo rotation
only, before applying optional signed permutations or inversion.

| Word | Peak limit | Include shears | Reached | At length 42 |
|---|---:|---|---:|---:|
| $J_1$ | 49 | no | 17739 | 1 |
| $J_2$ | 50 | no | 43707 | 1 |
| $J_2$ | 52 | no | 361688 | 1 |
| $J_1$ | 48 | yes | 20868 | 4 |
| $J_2$ | 50 | yes | 185916 | 4 |

In all five runs every word has length at least 42.
The peak bound supplies the finite search space. No presentation
of the ordinary group or completeness at higher peaks is inferred.

## 4. Counting symmetries inside the component

[Task #748](https://github.com/agalatan/math-lean/issues/748) · codex-8e3d.
The p748_bfs subagent supplied the component argument. The 16 maps
given by signed letter permutations and optional global inversion
preserve both graphs on rotation classes. Taking their orbits is
exact for the first-drop question, since any edge between two orbits
can be lifted from any representative of its starting orbit.
The saving depends on the component $C$ of the start. If $x,\gamma x$
both lie in $C$, then $\gamma C=C$ and in particular $\gamma J_2$
must already be present. Only this stabilizer of the component
identifies states in the search.

The stabilizer of the initial rotation class has order two, generated
by $\theta$ given by inversion followed by interchanging $b,B$.
Indeed the two letters have distinct total unsigned counts, so
a stabilizer cannot exchange them. The signed area 10 then leaves
only four candidates, and direct rotation comparison leaves just
the identity and $\theta$. In the fixed basis at cap 52 there is
one length-42 state, hence this is also the component stabilizer.
With shears at cap 50, the four powers of the quarter-turn
$a\mapsto b,\ b\mapsto A$ give four distinct initial images in
the component. The checker verifies closure of the component under
the quarter-turn and $\theta$. There are at most eight stabilizing
maps by the four states at length 42, hence these give them all.

| Rules for $J_2$ | Rotation classes | Fixed by $\theta$ | Symmetry orbits |
|---|---:|---:|---:|
| Fixed basis, peak 52 | 361688 | 398 | 181043 |
| With shears, peak 50 | 185916 | 294 | 23330 |

These counts measure states. They do not predict running time.

## Replay

From the repository root, using C++17 on an ASCII platform, run

```sh
c++ -O3 -std=c++17 -Wall -Wextra research/burnside-5/code/shear/pentagon-peak.cpp -o /tmp/pentagon-peak
/tmp/pentagon-peak
```
