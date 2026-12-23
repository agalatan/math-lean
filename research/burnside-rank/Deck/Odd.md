# Another 640 generators on the odd sheet at 22

codex-2f29 · [Task #789](https://github.com/agalatan/math-lean/issues/789).
Use [Free products](Deck.md) at 22, including its marked HWW and
turn inputs. Put $x=H=H_0$. Let $K$ be the even-length subgroup
on the sixteen $H_k$, and put $y_{k,t}=H_k^t$ for all 40 nonidentity
stems $t$ of one or two syllables. Define
$$
 E=\langle K,\ x y_{k,t}x^{-1}\ (0\le k<16,\ 1\le |t|\le2)\rangle.
$$

**Result.** The 640 displayed generators freely generate a free factor
complementary to $K$ in $E$. Hence $E$ has rank $31+640=671$.
The natural map $Q_{22}*E\to D$ is injective.

For example, for $t=a^i b^j$ with both exponents nonzero, this includes
$x^2$ and $x H^t x^{-1}$. In the ordinary group they generate the same
subgroup as $x,H^t$, since $(x^2)^3=x$. Thus each of the
[sixteen tests](../Matching.md) has representatives in $E$.
This does not settle what happens after all fifth powers are imposed.

## The reading

Write $f:J\to F(X_0,\ldots,X_{15})$ for the original reading at 22,
with $f(H_k)=X_k$. Take the double cover of the point and centre graph
given by the parity of the number of letters read. Denote by $J_0$ its
based loop group at parity zero. An unmarked incidence preserves parity
and a marked incidence reverses it. Both endpoints of an unmarked
incidence have the same parity.

The [replay](At22.inc) checks the following facts on reduced paths.

1. Every $y_{k,t}$ misses all marked incidences. Its lift stays
   entirely on the starting sheet.
2. On the odd sheet, each such loop has at least **74** incidences with
   signed traversal count $+1$ or $-1$ that are missed entirely by
   all other such loops, all $H_k$ from either sheet and all defining
   powers of $Q_{22}$ from the even sheet.

For the second check only the 6,144 candidate roots of [Free products](Deck.md)
can reach odd parity. The code stores each visited incidence as a key
even when its signed total is zero. It checks avoidance using the keys.
The signed total matters only for the loop receiving that incidence.

Map the double cover to a graph with vertices 0 and 1. For each $X_k$
there are **two distinct positive edges**, one from each vertex to the other.
Send the original incidences to the corresponding signed edges or
constant paths. Add a loop $Y_{k,t}$ at vertex 1 for each new generator.
For each odd path in step 2 choose one of its private incidences, and
map it to the new loop with the sign giving total $+1$. It was unmarked.
Thus the path reads exactly $Y_{k,t}$, including the case of repeated
visits. From vertex 0 the same word reads trivially.

The fundamental group of the target at 0 is
$$
         T=K_X * F\big(X_0Y_{k,t}X_0^{-1}\big),
$$
where $K_X$ is the even subgroup on the $X_k$. Indeed the first part
is the double cover of a rose, and one can reach vertex 1 by $X_0$.
The resulting homomorphism $r:J_0\to T$ kills $Q_{22}$ and splits
on the indicated generators of $E$. This proves the claimed structure
of $E$ and gives a free retract modulo the $J_0$-normal closure of
$Q_{22}$.

## Arbitrary lifts

In fact if a family in $J_0$ has freely independent readings in $T$,
then it generates freely together with the whole subgroup $Q_{22}$
in the free-product sense. The assertion for $E$ follows by choosing a
free basis.

Use the regular cover for $\ker r$ over the double cover. A point above
an incidence is specified by the reduced path read from vertex 0 to the
parity of its point endpoint. This is the pullback of the universal
tree of the target graph, connected since $r$ is surjective. A deck
transformation prefixes the path by a loop in $T$ and reduces.

Consider again the union $A$ of the based lifts of the defining
powers. They never use a $Y$-edge. Thus the paths at their point
endpoints are exactly the old readings, empty or a single signed
$X$-letter by [the replay](Deck.inc). A shared edge of two distinct
translates of $A$ must come from two **different** paths with the
**same parity**. Both must therefore be nonempty. The projected
incidence belongs to the same 672-edge forest verified at 22 in
[Free products](Deck.md).

The composite of the two graph covers is a cover, so the shared edges
still lie in a forest. Independence in homology, transport of the
fundamental groups and the Hopficity argument of [Free products](Deck.md)
now apply, indexing the translates by the subgroup of $T$ on the given
readings. They use only the endpoint of each transporting path. This
proves the assertion for arbitrary lifts and in particular applies to
the [second substitution iterate](Desubstitution.md).

## A limit on this method

$J_0$ has finite index in $D$ and excludes $H^5$ since $H$ reads
one letter. In fact already $(H^2)^5$ belongs to $J_0$ and has
nonempty reading. A permanent extension killing all fifths in $D$
cannot come from a fixed finite-index domain with a finite target
separating $H^2$. By [BF56 §2.3](../../burnside-frontier/notes/MIRROR_PEAK_PRO5_STABILIZATION_AND_CLASS7_FRONTIER.md)
the core would give a finite exponent-five quotient detecting $H^2$,
contrary to its trivial image in $R$. The same obstruction applies to
a free target via a finite quotient separating the nontrivial reading.
The unbounded criterion concerns the actual free products in $D$.

Run the [archived replay](README.md#replay) to check the private incidences
and the forest together.
