# How many distinct reflected norms are necessary if a kernel moves?

codex-8e3d · [#105](https://github.com/agalatan/math-lean/issues/105) · [#48](https://github.com/agalatan/math-lean/issues/48)

Use the ordinary group $B=B(2,5)$ with generators $x,y$, finite
residual $M$, $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$. The reflection
$\tau$ fixes $x$ and inverts $y$. In the extension with $x^s=xy$,
$y^s=y$ and $s^5=1$ write
$$
 L(w)=(w\tau(w)^{-1})^2w,\quad h=[x,L(w)],\quad
 Q(w)=(hs)^5,\quad D(w)=[Q(w),h].
$$
The extension need not have exponent five. Say **stability** holds if
$s$ fixes every maximal proper normal subgroup of $M$.

Here are three sufficient conditions for stability. A polynomial bound
always has fixed constants along an unbounded sequence of positive
integers $n$. Either $O=Q$ or $O=D$ may be used except in S25.

* **S24.** Some fixed finite automaton accepts a continuation of every
  prefix on $x^{\pm1},y^{\pm1}$. On its accepted words of length **at
  most** $n$, the number of distinct $O$-values is polynomially bounded.
* **S25.** There are five polynomial-size lists $L_{n,k}$ in $B$.
  For every $u\in M$ fixed by $\tau$ of ambient length at most $n$,
  **at least three** of $Q(ux^k)$ lie in the corresponding lists,
  $k\bmod 5$. The positions may depend on $u$.
* **S26.** For a uniform random **positive** word $W_n$ of length $n$
  on $x,y$, the Shannon entropy of $O(W_n)$ is $O(\log n)$, or a
  polynomial-size list captures it with probability tending to one.
  Either condition works also for uniform random signed words. Count
  spellings with multiplicity.

In each case add the **separate** [S4 equality](../SHEAR.md) to
obtain a finiteness test by S2–S3. Conversely if $B$ is finite, all
three bounds are automatic, and S4 uses the marked finite calculation.
No ordinary bound or S4 equality has been obtained. The arguments here
are on paper, with [local Lean checks](#local-lean-checks) of the
recovery algebra. They use the finite-index result B2 for $M$.

## Coordinates of a moving kernel

Assume a kernel moves. We recall the ingredients of
[S1](../SHEAR.md), [S5](MIRROR.md) and [S10](COSET.md) needed here.
The finitely generated group $M$ has no proper finite-index subgroup
by taking the core in $B$. For a maximal proper normal $K$ of $M$,
$S=M/K$ is infinite nonabelian simple and finitely generated. Distinct
such kernels give simultaneous surjections onto every finite product
of their quotients. The other kernels each map onto a selected simple
factor, so their intersection does too by iterated commutators and
perfectness. This supplies elements supported in one factor. In
particular $K$ is normal in $B$. Otherwise a five-cycle of conjugates
under $g\in B$ would allow a lift supported at just one place and
contradict $\prod_{i=0}^4 m^{g^i}=1$ for $m\in M$.

Take a five-cycle moved by $s$. Reflection either preserves it or
gives a disjoint second cycle, since $\tau$ inverts the shear. In
the former case take $K$ at the fixed point of the reflection.
Write $G=B/K$ and $\pi:G\to B/M$. For $w\in B$ set
$$
 w_i=s^i w s^{-i}\bmod K,\qquad
 a_i=xy^{-i}\bmod K,\qquad d_i(z)=[a_i,z].
$$
Indices are modulo five. In the preserved case let $\alpha$ be
the induced reflection on $G$. Then $(\tau(w))_i=\alpha(w_{-i})$.
In the disjoint case we use the trivial endomorphism $\alpha$ of
$G$ in the algebra below. Reflection still exchanges the two cycles.

Any reflection-fixed tuple of residual values lifts to a
reflection-fixed element of $M$. Apply $L$ to any simultaneous lift.
Indeed $L$ is fixed by $\tau$ by the fifth-power law and acts as the
identity on fixed elements. In particular we may multiply coordinates
1 and 2 independently by arbitrary $v,t\in S$, with reflected mates
and identity elsewhere. Such tuples form a copy of $S\times S$.
Choose fixed lifts of generators and multiply. This costs at most a
constant times their word length. No homomorphic section is assumed.

## A bounded number of values determines one variable

Put $z_i=L(w)_i$, $z=z_2$, $a=a_2$ and
$$
 J(z)=d_2(z)\alpha(d_2(z)).
$$
Consider inputs $l w r'$ for reflection-fixed lifts $l,r'\in M$.
Then $L(l w r')=lL(w)r'$. Use the lift above to replace $z_1$ by
$v z_1$ and $z$ by $u z r'$ at coordinate 2, where now the right
multiplier denotes its coordinate. Put
$$
 A_v=d_1(vz_1),\qquad
 B_v=\begin{cases}
 \alpha(A_v)d_0(z_0)&\text{preserved},\\
 d_3(z_3)d_4(z_4)d_0(z_0)&\text{disjoint}.
 \end{cases}
$$
Expansion of $(hs)^5$ starts in coordinate 1 with $h_1$, followed
by $h_2,h_3,h_4,h_0$. With $F=J(u z r')$, the coordinate-1 values
of $Q,D$ for the modified input are, respectively,
$$
 A_v F B_v,\qquad B_v^{-1} F^{-1} A_v^{-1} F B_v A_v .
$$
We compare inputs with the same background $z_0,z_1$ and, in the
disjoint case, $z_3,z_4$, and with $z$ in a single coset of $S$.

Each $a_i$ acts nontrivially on $S$. Otherwise $G/C_G(S)$ would
be cyclic since $a_i,y$ generate $G$, but it contains a copy of $S$.
The $d_i(v)$ for $v\in S$ generate $S$, since
$d_i(vt)=d_i(t)d_i(v)^t$ makes their subgroup normal in $S$.
Choose finite generating sublists and add the identity to each.

1. $Q$ gives $F$ directly. For $D$, the values give $F^{-1}A_v F$.
   Use the finite list for $i=1$. The differences
   $A_1^{-1} A_v=d_1(v)^{z_1}$ generate $S$ for **every** $z_1$.
   Two candidates for $F$ differ by an element of $S$ since $\alpha$
   preserves $S$. That element centralizes $S$, so is trivial.
2. Choose $b\in S$ with $k=b\alpha(b^a)^{-1}\ne1$. For the trivial
   endomorphism take any nonidentity $b$. Otherwise failure for all
   $b$ would make the involution on $S$ the inverse of an action of
   order five. With $c=a^z$, direct cancellation gives
   $$
   b a J(zb)\alpha(b)^{-1}(a J(z))^{-1}=c k c^{-1}.
   $$
   Apply this at $zr$ for finitely many $r\in S$ such that
   $r k r^{-1}$ generate $S$, possible by simplicity. Conjugate the
   results back by $r^{-1}$ in the exponent convention. The resulting
   tuple determines $c$, again by $Z(S)=1$.
3. Repeat with $uz$ for $u$ in the list for $i=2$. This gives
   $(a^u)^z$. The $a^u$ generate a subgroup containing $S$ by taking
   differences with $a$. Hence the tuple determines $z$.

The required contexts $l,r'$ are fixed independently of the background
and of the coset. The count is important. If each probe returns one
of at most $m$ values, there are at most $m^p$ candidates for $z$,
where $p$ is the fixed number of probes. Lists may differ by probe.
The common-list case is the Lean theorem `sample`.

## S24. From accepted words to growth

Use the recurrent state in [S8](RETURNS.md). There are fixed words
$p,t$ such that inserting any concatenation of loops between them is
accepted. The values of the loops conjugated on the left by the value
of $p$ form a finite-index subgroup, hence contain $M$. Thus for
$g$ the value of $pt$, every $m g$ with $m\in M$ has an accepted
spelling of length $O(1+|m|_M)$ by choosing a loop once per generator of
a finite symmetric generating set of $M$.

Apply this to $w=m g$ with $m$ a reflection-fixed lift supported
at coordinate 2 and its mate. Vary that coordinate through $t_2$
in a ball of radius $R$ in $S$. Then $z=t_2 L(g)_2$ varies injectively
and the other required background coordinates stay fixed. All probes
are also in $Mg$, using $l m (g r' g^{-1})$ in place of $m$.
Multiplying generator lifts and using finitely many contexts costs
at most $C R+C$ letters in accepted spellings for a fixed integer $C$.
Thus for the number $m_O(n)$ of accepted outputs through length $n$,
$$
 \#\operatorname{Ball}_S(R)\le m_O(CR+C)^p .
$$
Take $R=\lfloor(n-C)/C\rfloor$ at the proposed radii. By
[Shalom–Tao, Theorem 1.8](https://arxiv.org/pdf/0910.4148#page=2)
a polynomial bound on an unbounded sequence of balls implies virtual
nilpotence (increase the exponent to absorb constants). A finitely
generated virtually nilpotent group of exponent five is finite by
Schreier and its nilpotent subgroup's abelian lower central factors.
This contradicts infinitude of $S$.

## S25. Three positions out of five

Use lifts $u=u(t)$ of $t\in S$ supported at 2 and its reflected
mate, fixed by $\tau$. Write $d=[a,t]$. Since $L(ux^k)=ux^k$,
at position $i$ the factor of the norm is $d_i(u_i)^{a_i^k}$.
In the disjoint case just one listed position recovers $d$ from
coordinate 2, once the position is specified.

In the preserved case put $c=\alpha(a)=xy^2=a y^{-1}$. In coordinate
2 of $Q(ux^k)$ all factors outside the following consecutive pair are trivial.
$$
 a^{-k}d a^k c^{-k}\alpha(d)c^k .
$$
Thus the record at $k$ gives $d a^k c^{-k}\alpha(d)$. Any three
indices form an arithmetic progression $j,j+r,j+2r$ in some order,
with $r\ne0$. Absorb $a^j$ into the left factor $d$ and $c^{-j}$
into the right factor $\alpha(d)$. For $A=a^r,C=c^r$ the data become
$$
 d' e',\qquad d' A C^{-1} e',\qquad d' A^2 C^{-2} e'.
$$
Successive ratios (later times earlier inverse) give the conjugates
by $d'^{-1}$ of $A C^{-1}$ and $(A C^{-1})^{A^{-1}}$. The seed
$A C^{-1}$ and shift $A^{-1}$ generate $\langle a,c\rangle=G$.
By [the triple centralizer lemma](../Burnside5/Core/TripleCentral.lean)
their adjacent pair's centralizer centralizes a finite-index subgroup
of $G$ (for each centralizing element). Every such subgroup contains
$S$, since $S$ has no proper finite-index subgroup. Two candidates
for $d'$ differ by an element of $S$, so they coincide.

There are only $\binom53$ choices of triple, and each choice gives
at most the product of the three list sizes as the number of possible
values of $d$. Apply the same argument to $vt$ in place of $t$ for
each left multiplier $v$ in step 3 above, at constant extra length cost. The
successful triples need not match. Recovering $t$ now gives the same
growth contradiction as S24.

In particular, suppose $E\subseteq B$ satisfies $E\cup E x^i=B$
for some $i\ne0\bmod5$. On every five-cycle, two translates of the
indices in $E$ cover all five positions, so at least three indices
lie in $E$. Polynomially many $Q$-values on $E$ through unbounded
ambient radii suffice by allowing four extra letters for the shifts.

## S26. Random words

Here is the quantitative estimate. If a kernel moves, there are
finitely many fixed word contexts $(l_j,r_j)$ such that for any
polynomial-size lists $O_{n,j}$, the probability of
$$
             O(l_j W_n r_j)\in O_{n,j}\quad\text{for all }j
$$
is smaller than every inverse polynomial for sufficiently large $n$.
One can use either alphabet. We first prove the estimate, with the
contexts from the recovery argument.

### Varying a single coordinate

Choose a finite symmetric generating set of $S$ and include the identity.
Take simultaneous lifts in $M$ supported at coordinate 2 **alone**,
identity on its reflected mate and everywhere else on the cycle or
cycles. These lifts need not be fixed
by $\tau$. Choose one spelling per lift of a common positive length
$m$. This works even for positive words. Write inverses as fourth
powers, note that elements of $M$ have both exponent sums zero modulo
five, and pad with copies of $x^5$.

Split the random word into consecutive blocks of length $m$ and
a remainder. Mark a block if it is one of these spellings. Condition
on which blocks are marked, all unmarked blocks and the remainder.
Each marked position is independently uniform on the chosen list.
Except with exponentially small probability, at least $\eta n$
positions are marked for some constant $\eta>0$. Indeed for $N$
blocks of success probability $p>0$ the expectation of $2^{-X}$
for the number $X$ of successes is $(1-p/2)^N$, so take $\eta$
small and apply Markov's inequality.

Under this conditioning only $w_2$ varies among the original
coordinates, inside a single coset of $S$. The coordinate
$t=(\tau(w))_2$ is fixed, because its source is the reflected mate.
Consequently
$$
 z=L(w)_2=(w_2 t^{-1})^3 t
$$
is a bijective function of $w_2$, as cubing is invertible. The only
other $L(w)$ coordinate on the original cycle that can change is its
prescribed mate in the preserved case. In particular all the required
background data for recovery are fixed. The successful $w_2$ therefore
belong to a list of polynomial size, uniformly in the conditioning.

### Why the atoms are small

The conditional law of $w_2$ is a product of at least $\eta n$
independent uniform steps in $S$, interleaved with arbitrary fixed
translations in $G$. The [block argument for Range](RANGE.md#an-inverse-polynomial-fraction-of-positive-words-suffices)
works with those translations. We give the details to keep the
uniformity explicit.

If an atom has mass at least $n^{-d}$ for unbounded $n$ and some
choice of translations, the final squared $\ell^2$ norm is at least
$n^{-2d}$. Fixed translations preserve the norm and averaging does
not increase it. By telescoping, one averaging step has ratio of
squared norms at least $n^{-2d/(\eta n)}$. Normalize the nonnegative
density before that step to a unit vector $f$ in $\ell^2(G)$. Then
$\|f\|_1^2\le n^{2d}$. For the step set $P$ and right translations
$R_s$, the squared norm lost is
$$
 \frac1{2|P|^2}\sum_{s,t\in P}\|R_s f-R_t f\|_2^2
       \le 1-n^{-2d/(\eta n)}.
$$
Since $1\in P$, every generator translates $f$ by
$O(\sqrt{(\log n)/n})$ in norm. Hence
$\langle f,R_w f\rangle\ge 1/2$ throughout the $S$-ball of radius
$\lfloor n^{1/3}\rfloor$ for sufficiently large selected $n$.
The sum of these nonnegative correlations over all $G$ is
$\|f\|_1^2$. The ball would have polynomial size in its radius,
contradicting Shalom–Tao as in S24. This proves uniform decay faster
than every inverse polynomial. Combining with the list bound and
the exponentially small exception proves the estimate.

### Consequences

Use common padded lengths for the finitely many prefixes, and also
for the suffixes. They are in $M$, so the padding argument applies.
At a proposed length $n$ for the single-output test each context
is a conditioning of probability bounded below by a fixed positive
constant, with independent uniform middle word of length $n-O(1)$.
A list capturing $1-o(1)$ of full words therefore captures all
the contexts simultaneously with probability $1-o(1)$ over that
middle, contradicting the estimate.

If entropy is at most $C\log n$, list the atoms of probability at
least $n^{-d}$. There are at most $n^d$ of them. The missed mass is
at most $C/d$ by the definition of entropy. Choose the fixed $d$
large enough that, after dividing by each context's probability and
summing over the finite family, the total failure bound is less than
$1/2$. This again contradicts the estimate. The proof does not give
the same conclusion from an arbitrary fixed positive hit rate for
one unshifted $Q$ or $D$ list.

For the unrestricted norm $N(w)=(ws)^5$ of S1, the unshifted
conclusion is stronger. An inverse-polynomial hit rate on a polynomial
list suffices. Under the same block conditioning coordinate 2 of
$N(w)$ is $w_2$ times a known product, so no contexts are needed.
This norm need not vanish in the finite quotient.

## Local Lean checks

Run these commands from the repository root with the pinned packages.

~~~sh
scripts/packages.sh research/burnside-5
cd research/burnside-5
lake env lean -j1 -DwarningAsError=true code/shear/NormGrowth.lean
~~~

In [NormGrowth.lean](../code/shear/NormGrowth.lean), namespace
`BurnsideNormGrowth`, `derive` checks the two-output identity, `sep`
and `recover` the conjugation tuples, `D_eq`, `readD` and `recoverD`
the commutator recovery, and `sample` the finite counting inequality.
`progression` checks the triples modulo five by kernel reduction and
`three` proves recovery from the three products under the stated
centralizer hypothesis. The progression check uses no axioms, the
algebra uses only `propext`, and the count uses `propext`,
`Classical.choice` and `Quot.sound`. No native checks are added.
The existence of the separating lists, the specialization to the
Burnside group, the growth and probability arguments and the resulting
stability tests are on paper. CI does not build these research files.
