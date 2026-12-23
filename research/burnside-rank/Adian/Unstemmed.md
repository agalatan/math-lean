# A threshold between 258 free generators and torsion inside the ordinary kernel

Use the group Q of Tagged, its 68 padding families exactly as specified
there, and K=ker(Q→B). This paper result uses the geometric estimates
of Tagged; the additional arithmetic uses Unstemmed.py.

**Theorem.** In Q, all 256 elements

    (x^a y^b)⁵,     (x^a y^b x^c y^d)⁵
    with nonzero residues, and (a,b)≠(c,d) in the second list,

freely generate a subgroup P of K. These are all cyclically reduced
fifth powers through four syllables up to taking inverses and powers.
For instance the words starting on y invert to ones starting on x.
No change of cyclic starting position is factored out in this count
of generators.

Write h_j = x^j (xy)⁵ x^(−j), with j modulo 5. Both h₀ and h₄
already lie in P, since h₄ = (yx)⁵ = ((x⁻¹y⁻¹)⁵)⁻¹. Adjoin to
the displayed 256 words **any two** of h₁,h₂,h₃. All 258 freely
generate a subgroup P_S. Adjoining all three gives infinitely many
conjugacy classes of order-five elements, even in ⟨h₀,…,h₄⟩.
Every proper subset of these five generates freely, by shifting
indices by conjugation with x to send a missing index to 1.

It follows that the restrictions of all 787 classes of JointRank to every P_S
are zero, even in degree two. In the central lift, the canonical lifts
of the 258 words freely generate and meet the central kernel trivially.
In particular no product of these powers, with arbitrary multiplicities
and order, can be a root of the J₂ tag. In contrast each of these
elements normally generates K in Q, and likewise in the lifted groups,
by the padding theorem. This calculation concerns actual subgroups,
not images in finite quotients.

## Graph

Use edges of the C₅*C₅ tree as states and turns at x,y vertices as
in Tagged. Starting from a common edge 0, attach the 258 turn strings
as based loops. The code creates full five-position orbits to fill a
new turn, then identifies the end state with the initial state,
propagating agreement in each incident orbit. Retain states incident
with both colors. Checking the resulting transition table suffices:
the five positions at each color are distinct, and changing the
initial position rotates the same ordered orbit. Each retained state
is consequently an edge between two vertices (its orbits), with
well-defined nonzero alternating turns on a reduced path. The
universal tree therefore embeds in the free-product tree by normal
form. The checker verifies 3341 edges and 3084 vertices in each case.

Every defining loop closes from edge 0. Each passes through at least
two private edges, each occurring exactly once among all 258 based
paths together; edge 0 is not private. Collapse the complement of
one such edge per loop to a point. The resulting map sends the loops
to separate generators of a rose, proving independence already in
this graph. It remains to exclude killed paths in its universal tree.

## Exterior charges

Use that tree only as a test exterior E in the labelled diagram
proof of Tagged, with edge weight zero. In a minimal counterexample the
outer path can be taken simple apart from its ends by cutting off a
smaller nonempty reduced subpath at a repeated vertex. The interior
unalignment and bridge reductions use the already proved path theorem
for C, T and P in Tagged (hereafter write L for a padding face).
All ordinary-ordinary arc costs remain at most 20. We check the costs
of the arcs on the distinguished open path.

* Against C the maximum matching prefix, allowing every stopping
  time, costs 1111408/64000. The recursion follows all simultaneous
  nonzero turns between the two graphs, adding the weight of the
  current core edge and allowing an immediate stop.
* Against a non-J₁ torsion cycle the maximum length is 20 edges.
  The code matches the graph against a trie of all directed
  28-turn prefixes in both colors. No match reaches the truncation.
  The shortest period is 36, so the cost is at most 20/3.
* Against J₁ the maximum is 13 edges, costing 65/3. Call an arc
  *heavy* if it meets J₁ along at least ten edges. For each triple
  (directed starting edge, length, next directed edge) of heavy
  matches, including an arbitrary legal turn at the end, test all
  heavy matches starting from the final directed edge. Consecutive
  heavy lengths sum to at most 21, or the pair costs at most 35.
  There are 308, 324 and 314 triples for S = 12,13,23 respectively.
  The middle case has no consecutive heavy matches. This test
  makes no assumption on the unseen turn of the J₁ polygon at either end.
* Against L the cost is at most (56M+1)/(20M) by the next paragraph.

For a padding period p of length d=2 or 4 take a cut immediately
after the first turn of each copy of p^n between inserted letters.
Equivalently take one cut per exponent n, just after its first turn.
From one cut to the next the first d n−2 turns are (p^n)[1:-1]
in zero-based slice notation. The last two are the last entry of p
and the first entry of p with the specified insertion modifying
exactly one of them. At the cut the next type is y. From any graph
edge, following five repeats of p shifted by one either fails or
returns to that edge, checked directly. Since n is a large multiple
of five, skip the first n−5 repeats of the shifted period and use
(p⁵)[1:-1] for the remainder. Thus every full interval between cuts
must be one of the transitions checked by depth(p). This is only
a necessary condition. It allows arbitrary choices of the inserted
letter at each step. The longest possible chain has length one for
15 periods, two for 42, three for 10, and five for one. Reversing the common path
if necessary permits reading the padding in its positive direction.
Including the two partial intervals, at most seven intervals of at
most 8M turns each can occur, as claimed.

All nonheavy exterior arcs cost at most 55/3, and a heavy one at most
65/3. Hence their total costs at most 20 per arc plus 5/3 once,
by pairing the first and second arcs on the open path, then the
third and fourth and so on. Every pair costs at most 40. With F faces including the exterior
and A arcs, the marked-cut bound of Tagged gives A≤3F−4. We obtain

    60(F−1) ≤ total cost ≤ 20A + 5/3 ≤ 60F−80+5/3,

a contradiction. This proves the theorem, with no bound on product
lengths. A free group has no cohomology in degrees at least two by
its tree resolution, giving the restriction claim.

## Why the cyclic reduction restriction matters

Allowing roots with conjugating tails through even **three** syllables
already introduces infinitely many distinct conjugacy classes of
nontrivial torsion in K. Take r=xy and the request for the identity
of D. With the specified shortlex x,y padding the shortest permitted
spelling is x^400 (use x before y in the lexicographic order). Its padded root at every sufficiently late stage is

    A_s = ∏_(j=1)^400 x r^(n_j)
        = ∏_(j=1)^400 (x^j r⁵ x^(−j))^(n_j/5).

Every factor uses one of just five fifth powers whose roots
x^(j+1) y x^(−j) have at most three syllables. Yet A_s has exact
order five in Q by the path theorem for its padding cycle. Different
stages have different indexed apex types, so no two such elements
can be conjugate by uniqueness of the fixed vertex. These torsion
elements have split lifts for the 787 existing coordinates. In
particular they are genuine torsion witnesses inside the perfect
kernel without being order-25 witnesses for J₂. If one tags any
one of their own padded cycles instead, its class has nonzero square
by restriction to ⟨A_s⟩.

Run python3 -B Unstemmed.py path/to/math-lean path/to/Adian.
