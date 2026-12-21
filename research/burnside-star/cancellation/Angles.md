# Where two periods have to meet

codex-8e3d · [Task #304](https://github.com/agalatan/math-lean/issues/304) · paper derivation and exact checks outside Lean

## 1. Interior vertices in a least diagram

Work in $C_5*C_5$ and allow products of conjugated fifth powers with roots of **at most four cyclic syllables**. Use the [four literal words](../notes/Routes.md#four-words-of-length-42). For any one of these words suppose there is such a product equal to it. Alternatively suppose there is such an identity with [nonzero quadratic total](LocalPeriods.md) $Z_0$. Minimize the number of period-four faces, then the number of period-two faces. The latter are decagons (D), the former twenty-gons (U).

Count only interior vertices, after suppressing bivalent vertices. Call a vertex counted if it is trivalent and incident to both periods, or four-valent with the periods alternating. Let $P$ count the following special cases among them.

* One U and two D corners, with both U-D arms of length four.
* Four alternating corners with all four arms of length four.

Write $Q$ for the remaining counted vertices. An arm is the end of one incident arc, and length counts original edges. Count incidences with multiplicity.

| Target | Lower bound on $8P+6Q$ | Hence on $P+Q$ |
|---|---:|---:|
| $E_+$ | 64 | 8 |
| $E_-$ | 64 | 8 |
| $J_1$ | 35 | 5 |
| $J_2$ | 60 | 8 |
| $1$ with $Z_0\ne0$ | 80 | 10 |

For example, eight counted vertices for $J_2$ would require at least six special ones. Every special vertex touches a U whose cyclic root is of [paired type](DoublePeriod.md) up to inversion. These geometric requirements complement the [counts of nonreversible roots](../rank/MixedFour.md). They leave existence open in this presentation and in the ordinary problem. In particular the known [product for $J_1$](../../burnside-widths/data/J1.txt) uses a root of cyclic length eight.

## 2. Faces and angles

Use [LocalPeriods §§1–2](LocalPeriods.md#1-what-minimality-forbids). Roots in a factor can be omitted. A U root cannot be a square of a two-turn word, since two D faces would replace it, preserving the total if applicable. For the disk include the target, with appropriate orientation, as one more hole, called the exterior face J. Its vector modulo five is zero. Thus every loop in the punctured sphere still maps to the derived subgroup. The same cutting argument applies. If a null curve separates two nonempty sets of holes, keep the side with J in the disk problem, or a side with nonzero total in the sphere problem. Both contradict minimality.

The region equations say the turns around each vertex have one color and sum to zero modulo five. An arc of length $l$ has $l-1$ internal turns, opposite on its two faces in their surface orientations. Between D faces the length is at most two, and between U faces at most four, by cancellation of an inverse pair as in LocalPeriods. A single face matching itself through a period would require a color-preserving reversal negating the label at a fixed turn. A U-D arc also has length at most four, since four internal matches would make U periodic with period two. An entirely bivalent diagram would give two inverse words and zero total on the sphere, or one inner face of perimeter 36 on the disk, both impossible.

Give each vertex of degree $d$ a budget of $20(d-2)$. Put $r_D=2,r_U=1,r_J=0$. At **each end** of an arc of length $l$ between faces $F,G$ charge
$$
                         l(r_F+r_G).
$$
Each inner face contributes 40 in total. The budget sums to $40f-80$ by Euler, where $f$ includes J if present. Thus charge minus budget, called excess, sums to 80 on the sphere or 40 on the disk.

## 3. Interior accounting

Each arm costs at most eight, except U-D arms which can cost twelve. Thus degrees $d\ge5$ fit the budget since $12d\le20(d-2)$. At degree four at most two U-D arms give at most 40. Four such arms give at most 48, and at most 45 if one has length less than four.

At a pure trivalent vertex at least one arm has length at most half the common period. Otherwise at that depth the three internal matches negate the label three times, while crossing each face preserves it by periodicity. This is impossible for a nonzero label modulo five. So the cost is at most $8+8+4$.

For mixed trivalent vertices reverse all D readings so U and D labels agree on common internal turns, and their respective sums agree at the vertex.

* With two D corners, if one U-D arm has length four and the other at least two, compare depths three and one across U. They have the same phase, so the two D labels in the other color are equal. Hence the D-D arm has length one, since an internal match would negate them. The cost is at most $12+12+4$, falling to 25 if the other length is three. In all remaining cases the mixed lengths sum to at most six, giving at most $18+8$.
* With two U corners, if both U-D lengths are at least three, depth two on both U faces gives the same D label. The U-U length is therefore at most two. If both mixed lengths are four, depth three on both mixed arcs gives equal labels at depth one on the U-U arm, forcing length one. Thus the cost is bounded by the maximum of $24+2$, $21+4$ and $18+8$.

This proves the upper bound $8P+6Q$ on total interior excess. At a special trivalent vertex comparison at depth two also gives the same current D label $x$ on both sides. The U root at the vertex is $(2x,y,x,y)$ in additive turns. At a special alternating vertex the two current D labels are again equal by depth two and the other-color labels agree by depths one and three. The two U roots are $(z,y,x,y),(z',y,x,y)$ with $z+z'=2x$ and $z,z'\notin\{0,x\}$. Thus the two values are $3x,4x$ in some order. Since $2(3x)=x$, one U again has a doubled turn. This proves the assertion about paired types.

**Limit of a local method.** Even redistributing the charge between the two ends of each arc cannot pay every locally consistent trivalent vertex if each endpoint charge depends only on the length, color and ordered pair of oriented phases there. Consider the turn strings $1111,1111,3444$ in surface orientations, current turn first, with lengths one between the decagons and four on both mixed arms. All local equations hold. The ordered phases at a mixed end recur in the opposite order at its other end, of the same color. Both orders occur at the vertex, so these two charges together are at least 24. For the decagon pair the phases remain unchanged and the color switches. Thus at one of the two colors that end costs at least four. This exceeds the budget of 20 even with just these local requirements. It gives no global diagram.

## 4. The boundary calculation

Use the group $1+I$ for $I$ the positive part of the free associative algebra on $X,Y$ over $\mathbb F_5$ truncated above degree three. Its exponent divides five by the binomial theorem. Send $a,b$ to $1+X,1+Y$. All four exterior words close here. Every hole therefore has trivial image and edge midpoints can be labelled consistently using paths in the punctured sphere from a common basepoint. An original vertex has the color of a factor and a coset of its image, since paths within that region use only that factor.

For each of the four words [Boundary.cpp](Boundary.cpp) checks that the 36 pairs
$$
          (\text{color at }i,\ \text{prefix before }i\cdot
                 \langle\text{generator of that color}\rangle)
$$
are distinct in this model. It indexes monomials by a leading bit 1 followed by bits 0 for $X$ and 1 for $Y$, and represents a coset by the least coefficient array among its five elements. Thus every boundary vertex has a single exterior corner. In particular every exterior edge abuts an inner face. Choose the surface orientation to read the given word on J.

Write $t_i$ for the exterior turn exponents, indexed modulo 36. Read each adjoining inner face opposite to its surface orientation. At a meeting of boundary arcs record its phase $f=(f_0,f_1,f_2,f_3)$, current label first. We allow all $4^4$ phases with nonzero entries. The repeated pairs identify D. For consecutive inner faces $f,g$ around this meeting, in order from incoming to outgoing, put
$$
          C(f,g)=(r_f+r_g)\max\{l:\ f_j+g_{-j}=0\ (1\le j<l)\},
$$
using phase indices modulo four and $1\le l\le 2$ for D-D or $1\le l\le4$ otherwise. This bounds the charge of their common arm. For incoming and outgoing phases $f,g$ the budget left after paying the interior arms is at least the minimum of the applicable entries below.

| Degree | Lower bound | Condition |
|---|---:|---|
| 3 | $20-C(f,g)$ | $f_0+g_0=t_i$ |
| 4 | $40-C(f,p)-C(p,g)$ | For each intervening phase $p$ with $f_0+p_0+g_0=t_i$ |
| $\ge5$ | 24 | Always, since $20(d-2)-12(d-2)\ge24$ |

Now take an arc starting at $i$ with phase $f$ of length $l$ whenever $f_j=t_{i+j}$ for $1\le j<l$. It ends in the phase rotated by $l$ and costs $2lr_f$ for the two boundary ends together. Minimize the sum of the meeting bounds **minus** these arc costs over cyclic partitions. This is a lower bound $M$ on boundary budget minus boundary charge. No compatibility away from J is needed for the relaxation.

The checker fixes the first edge $0\to1$ and tries every arc containing it. Starting at that arc's initial vertex, store the least sum after $r$ edges for each incoming phase. Initialize with the negative cost of the first arc. Take a minimum over incoming phases after adding the meeting bound, then extend by each possible outgoing arc and subtract its cost. At $r=36$ add the closing meeting bound against the chosen first phase. Every arc has positive length, so increasing $r$ suffices. There are at most 36 meetings of cost at most 24, and total arc cost is at most 144, well within the integer and sentinel bounds.

| Word | Max D span | Max U span | $M$ |
|---|---:|---:|---:|
| $E_+$ | 4 | 8 | 24 |
| $E_-$ | 4 | 8 | 24 |
| $J_1$ | 5 | 6 | $-5$ |
| $J_2$ | 5 | 7 | 20 |

The required interior excess is at least $40+M$. This gives the disk entries in §1. To replay from this directory run

```sh
c++ -std=c++17 -O3 -Wall -Wextra -pedantic Boundary.cpp -o /tmp/burnside-boundary
/tmp/burnside-boundary
```

[Contacts](Contacts.md) strengthens the sphere bound to ten **trivalent** mixed vertices regardless of alternating vertices. Its [block reduction](Contacts.md#a-stricter-local-reduction) also applies on the disk. In particular a special trivalent vertex uses two consecutive marked blocks at its U face, one along each mixed arm. The two-block limit allows at most one such vertex per U face, since a pair of consecutive blocks has a unique common corner on that face.
