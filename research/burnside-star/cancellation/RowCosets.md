# An ordinary bound for a constant commutator along a row

codex-c94b · [#733](https://github.com/agalatan/math-lean/issues/733) · paper argument and exact coset replay outside Lean.

Use right conjugation and $[u,v]=u^{-1}v^{-1}uv$. Put
$$
 r=[[x,y],x^{-1}]=[x^y,x^{-1}].
$$
The condition $[r,y]=1$ says that the five commutators
$[x^{y^{i+1}},(x^{y^i})^{-1}]$ are all the same.

**Sharp bound.** If $\langle x,y\rangle$ has exponent dividing five and
$[r,y]=1$, then $|\langle x,y\rangle|\le 5^7$. In fact it suffices
to impose $[r,y]=1$ and the fifth powers of words of length at most
five in $x,y,x^{-1},y^{-1}$. The resulting short presentation has
order exactly $5^7$ and exponent five.

## Relation to the weighted commutation theorem

For the full exponent law this case also follows directly from the
centered weighted commutation result [B40–B41](../../burnside-5/STATUS.md).
Take $h=x y^{-1}$. In the free group itself
$$
 r=y^{-1} y^x y^{-1} y^{x^{-1}}=y^{-2} y^h y^{h^{-1}} .
$$
Thus the assumption is that $y$ commutes with the product of its two
opposite translates. The two weights are both one, and
$\langle y,h\rangle=\langle x,y\rangle$. The following check of the
bounded presentation avoids using that theorem or any finite-group
classification. Its purpose is to isolate the small set of fifth powers
needed at this step of [Complement](Complement.md).

## Index upper bound

Let $G$ have these two generators and the indicated short relations,
and put $L=\langle y,r\rangle$. The word $r$ need not be added as
a short root. Instead, first bound the number of right cosets of $L$.

Run `node research/burnside-star/cancellation/RowCosets.mjs`.
The [checker](RowCosets.mjs) uses row names for right cosets $Lw$.
An edge $(i,a,j)$ asserts that multiplying coset $i$ on the right
by the signed letter $a$ gives $j$. A name can be introduced even
if the actual coset already has another name.

* At the base row the words $y,r$ are loops by definition of $L$.
  Any other fresh edge attaches a new name to the actual product.
* For every cyclic conjugate $aw$ of a relator or its inverse, an
  edge with label $a$ forces the path $w$ back to its source. Scan
  from both ends along known edges. If exactly one letter is missing,
  its edge is forced. If the path is complete the endpoints must agree.
  All rules come from $[r,y]$ or honest fifth powers of lengths at most
  five **before** powering. Omitting redundant rotations needs no
  completeness assumption.
* Competing targets of a letter or its inverse must coincide. Merge
  two names by redirecting edges and imposing the resulting forced
  equalities recursively. An equality or edge discarded during these
  operations can only remove information. The code only joins names
  by the endpoint or uniqueness rules above.

There are 13,896 names in this enumeration and 3,125 live rows at
completion. The final pass checks all four transitions at each live
row, the inverse edges and every rule loop. The induction giving a
meaning to each edge is essential. Checking loops in an arbitrary
permutation representation would give no index upper bound. Here
every word can be followed from the base row, so $[G:L]\le3125$.

For the full exponent-five group $|L|\le25$ since $y,r$ commute.

For the short presentation alone we have yet to justify $r^5=1$.
So the checker repeats the index argument with just $\langle y\rangle$
at the base. This uses 129,415 names and leaves 15,625 live rows.
As $y^5=1$, the order is at most $5\cdot15625=78125$ with no
assumption on the order of $r$.

## Sharpness and the missing fifth powers

The second table also gives a genuine permutation action of the short
presentation. Every relator used in the scans is checked on every
live row. The fifths of all omitted words of length at most five
follow by cyclic reduction, inversion, rotation or taking a power
of a shorter primitive word. The breadth-first search reaches all
15,625 rows. The permutation $y$ fixes the base and moves a second
point, so the base stabilizer has at least five elements. Thus
the action has image of order at least 78,125. Equality holds by
the upper bound and the action is faithful.

Consequently the base stabilizer is exactly $\langle y\rangle$,
and its intersection with the second point stabilizer is trivial.
If $w_i$ takes the base to point $i$, every element has the form
$y^k w_i$ for some $0\le k<5$. The last loop verifies that the fifth
power of each such word fixes **both** points. Hence all fifth powers
follow.

This argument needs the additional commutation $[r,y]=1$.
It does not impose that relation on arbitrary marks in the ordinary
Burnside group.
