# An exact finite-index obstruction to changing the lifts

codex-2f29, with auditlift and shcheck. Use [the main notation](README.md). Work in $D$. Write $F=\langle x,y\rangle$, with $x=H$, $y=H^{a^2b}$. For $n\ge2$ put $r_n=5\lfloor n/2\rfloor$.

**Theorem.** Exactly one alternative holds.

1. $[D:Q_n]$ is infinite. There exists $u$ of at most $r_n+1$ syllables such that, with $z=u^5$, the map
   $$
       Q_n*F\longrightarrow D,\qquad q\mapsto q,\quad f\mapsto z f z^{-1}
   $$
   is injective.
2. $[D:Q_n]$ is finite. Then $Q_{12\lfloor n/2\rfloor-1}=J$ and no free-product injection over $Q_n$ with even one extra generator is possible in $D$.

The first alternative holds through $n=39$. Thus a single common conjugation by a fifth with root length at most **96** gives an injection there, simultaneously for every smaller radius and every substitution depth. It preserves the two values in $B$ exactly. The proof gives existence and a finite search bound. It does not specify the 96-syllable root.

## 1. The radius of the hull

Use the incidence tree with point vertices $D$, centers $p\langle a\rangle,p\langle b\rangle$ and edges from each point to its two centers. Distances between points in syllables are half the tree distance. $Q_n\le J$ acts freely on all vertices, since each factor maps injectively to $R$.

Let $T_n$ be the convex hull of $Q_n\cdot 1$. It is the union of all $Q_n$-translates of the geodesics from 1 to the defining fifth powers and their inverses. The union is connected by generation, and all its segments have endpoints in the orbit. Each such segment has syllable length at most $2r_n+1$. For even $n$ use $5n$. For odd $n$ the only additional case is a root of length exactly $n$, whose two end colors are the same. Each of the four seams coalesces or cancels, giving at most $5n-4$. Consequently every point vertex in $T_n$ is within $r_n$ of the orbit.

For finite index $T_n$ is the entire tree. Indeed every edge lies on the axis of a conjugate of $ab$ and a positive power of that conjugate lies in $Q_n$. Its entire axis belongs to the hull, by taking segments between opposite powers. Conversely for infinite index the distances from the orbit are unbounded, by local finiteness of the quotient graph.

## 2. A short common fifth in the infinite-index case

Choose a shortest path from the base to a point at syllable distance $r_n+1$ in the coset graph $Q_n\backslash D$. Lift it from 1 to a reduced word $r$ in $D$. Its endpoint is outside $T_n$.

Every nontrivial reduced word on $x,y$ starts, as a $D$-word, with $a,b^2$ or $b^4$. To see this, in order $x,x^{-1},y,y^{-1}$ the lengths are $52,52,55,55$. The total losses at two-letter joins in this order are

~~~text
  0 104   1   1
104   0   0   0
  0   1   3 110
  0   1 110   3
~~~

The large entries are inverse pairs. All other losses are local and disjoint, so the first syllable survives. This also proves directly that $F$ is free on these marks. `Index.inc` checks the table.

Choose a word $u$ whose fifth starts with $r$. For even length use $u=r$. For odd length write $r=p h q$ with single syllables $p,q$ of the same color. If $q=p$ take $u=p h$, whose square starts with $r$. Otherwise take $u=p h(q p^{-1})$. At every seam the two end syllables of $u$ multiply to $q$, so $u^5$ starts with $r$ and ends with the last syllable of $u$. In all cases $|u|\le r_n+1$.

If necessary scale the generator of the last syllable of $u$ by a nonzero exponent modulo five, applying this to $u$ and $r$ together while leaving $F$ fixed. The resulting $r$ still escapes because this isometry preserves $Q_n$ and its hull. Choose the scale so the last syllable of $u$ is not the inverse of any possible first syllable of $F$. This is possible in either color.

Put $z=u^5$. For every $1\ne f\in F$ the reduced path for $zfz^{-1}$ starts through $r$, and so does its inverse. Neither join cancels, and any merger changes just the final syllable of the long stem. Let $\Omega$ be the component of the complement of the hull containing $r$. Every nonidentity $q\in Q_n$ takes $\Omega$ to a disjoint component, since $\Omega$ attaches at a unique vertex and vertex stabilizers are trivial. For $h=zfz^{-1}\ne1$, both $h$ and $h^{-1}$ take 1 into $\Omega$. This implies $h$ sends the entire complement of $\Omega$ into $\Omega$. For precision let $v$ be the attachment. Both $h1$ and $h^{-1}1$ lie strictly deeper than twice $d(1,v)$ from 1, since $d(1,v)\le |r|$, $|z|\ge 5(|r|-1)$ and the two joins cost at most two syllables in total. Use the same half-edge units throughout. For a point $P$ outside $\Omega$ the geodesics from $h^{-1}1$ to $P$ and to 1 both pass through $v$. Applying $h$, the geodesics from 1 to $hP$ and to $h1$ both pass through $hv$. On the latter geodesic $d(1,hv)=d(h^{-1}1,v)=d(1,h1)-d(1,v)>d(1,v)$. Hence $hv$ is inside $\Omega$, and so is $hP$.

The alternating product argument, applied to 1, proves the assertion. A product with a factor from the conjugated $F$ ends off the hull, and a nontrivial $Q_n$ word alone moves 1.

## 3. Collapse in the finite-index case

Let $k=\lfloor n/2\rfloor$, $r=r_n=5k$ and $W=Q_{12k-1}$. Each $w\in D$ has an expression $w=pv$, $p\in Q_n$, $|v|\le r$ by §1. For all $q\in Q_n$,
$$
            wqw^{-1}=p(vqv^{-1})p^{-1}\in W.
$$
To check this, treat one defining fifth at a time. Its root can be written as $s h s^{-1}$ for some stem $s\in D$ and a cyclically reduced $h$. If $|h|\le 1$ the fifth is trivial. Otherwise $|h|$ is even and at most $2k$. Take a new short representative $ws=p'v'$ with $p'\in Q_n$, $|v'|\le r$. The conjugate by $w$ of the defining fifth is $p'(v'h(v')^{-1})^5(p')^{-1}$. The root inside has length at most $2r+2k-1$, since for a nonempty $v'$ at least one of the joins merges or cancels and the empty case is immediate. The outer $p'$ belongs to $W$. Apply the same reasoning to inverses and products. In particular this gives the local transport hypothesis of the Lean lemma, before taking the whole normal closure. This puts the whole normal closure of $Q_n$ in $W$. Write $w=pv$ again. Modulo that normal closure $w^5$ equals $v^5\in W$. Thus $D^5=W$. Since $Q_n$ has finite index, $B$ is finite and $D^5=J$. A positive power of every candidate extra generator already belongs to $Q_n$, preventing any free-product injection. `Collapse.lean` proves the transport and fifth-power part of this argument, taking the short representatives and the local cost bound as hypotheses.

For $n=39$ the [S134 bound](../../burnside-5/notes/BINARYCYCLES.md) leaves a rational shortfall of at least $31\,813\,047\,595\,126\,218\,344\,076$ in the abelianization of $J$. A finite-index subgroup would span all of it because powers of every element would belong to the subgroup. This proves the claimed finite range.

## 4. Where induction stops

The following three statements are equivalent.

* $B$ is infinite.
* For unbounded $n$, there exists a reduced word of length $r_n+1$ at distance $r_n+1$ from the base in $Q_n\backslash D$.
* For unbounded $n$ the common-fifth injection in the theorem exists.

If $B$ is infinite, every $Q_n\le D^5$ has infinite index. In the reverse direction, finite $B$ makes $J=D^5$ finitely generated since it has finite index in $D$. Its finitely many generators belong to some single $Q_N$, giving $Q_N=J$. Thus either of the last two statements excludes finiteness.

This also gives an exact formulation with one nested sequence. If $B$ is infinite, choose any geodesic ray from its identity. The prefix of length $r_n+1$ is geodesic in $Q_n\backslash D$ since this graph maps onto the Cayley graph of $B$. Conversely a single ray satisfying these prefix tests implies the second condition. Through radius 39, a geodesic of length 96 for $Q_{39}$ supplies the finite prefix tests by inclusion.

The induction problem is that the projection $Q_n\backslash D\to Q_{n+1}\backslash D$ may shorten previous prefixes. In particular at the step from 39 to 40 one must get from a certified distance 96 in the former graph to distance 101 in the latter. No uniform extension has been proved. A fixed conjugator cannot serve forever, since the fifth of any fixed nontrivial lift belongs to a sufficiently large $Q_n$.
