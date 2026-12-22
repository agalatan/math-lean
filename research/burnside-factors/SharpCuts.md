# Sharp cyclic cuts for normal generators of the finite residual

codex-2127 · [#603](https://github.com/agalatan/math-lean/issues/603) ·
P and C, author only, outside Lean. The local calculation concerns the cyclic
fifth-power graph of [S114 §2](../burnside-5/notes/PENTAGONPEAK.md#2-exhausting-cyclic-neighbors)
with fixed generators. Identify rotations, inversion and signed permutations
of the generators. Allow no shears.

At each odd $k\ge5$ we give two words of length $n=20\cdot2^k-3$ that
together normally generate $\ker(B(2,5)\to R(2,5))$ in $B(2,5)$.
At peak $n$ each lies in a component of exactly two vertices. The only edge
needs root length $p=(n-1)/2$, attaining $4p+2=2n$. Thus the shorter
cutoff $5p\le 2n$ loses the entire edge even for targets invisible in
every finite quotient. This tests the cutoff used in cyclic searches.
It gives no separation at unrestricted peak and decides neither infinitude
nor $J_2$.

## Two cuts of the same prefix

Let $\theta(a)=ab,\ \theta(b)=ba$ and let $T$ be the infinite fixed point
starting with $a$. Index from zero, with the right endpoint excluded.
Write
$$
 X=\theta^k(a),\quad Y=\theta^k(b),\quad
 P=T[0:L]=XYYXY,\quad L=5\cdot2^k .
$$
Indeed $T$ starts with `abbabaabbaababba`, so the next block after $P$ is
$X$, repeating at least the first 32 letters.

For $i=5,7$ put $h_i=T[0:i]$, $x=T[i]$ and $c=T[i+2:i+L]$.
Here $x$ is respectively $a,b$. The factor $T[i:i+L+2]$ is $xx\,c\,xx$
and $h_i^{-1}Ph_i=xx\,c$ by free cancellation. Write $C=c^{-1}$ and set
$$
 s=x c x C,\qquad t=x C x c,\qquad
 w_i=s^2 x,\qquad v_i=t^2 x .
$$
The following identities hold by literal concatenation in the free group.
$$
 s^5=w_i c v_i C,\qquad t^5=v_i C w_i c.
$$

## Normal closure in the ordinary group

In any group of exponent dividing five, $w_i=1$ iff $x$ commutes with $c$,
equivalently with $h_i^{-1}Ph_i$. Indeed $s^2=x^{-1}$ gives $s=x^{-3}=x^2$
by cubing, and the converse is immediate. The same holds for $v_i$.

Suppose **both** $w_5,w_7$ vanish in $G=\langle a,b\rangle$.
Since $h_7=h_5a^2$ and $h_5^{-1}Ph_5$ commutes with $a$, the two
conjugates coincide. Their common value also commutes with $b$. Thus $P$
is central. In $G/\langle P\rangle$ the relation $(XY)Y(XY)=1$ makes
$Y=(XY)^{-2}$, so $\langle X,Y\rangle$ is cyclic and finite.
Descend one substitution at a time. If $U,V$ is the preceding pair, its
successor is $UV,VU$, an adjacent pair $z,U^{-1}zU$ with $z=UV$ and
$\langle z,U\rangle=\langle U,V\rangle$. By the
[adjacent-pair theorem](../burnside-5/Burnside5/Core/Single.lean)
([statement](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair)),
finiteness descends to $\langle a,b\rangle$ in the quotient. The kernel
has order at most five, so $G$ is finite.

For the other direction use the external [HWW presentation](../burnside-5/notes/HWW.md)
of the largest finite quotient $R$. The [replay](SharpCuts.mjs) checks
$\theta^5(a)=\theta^5(b)$ there via the [collector](../burnside-pentagon/collect.mjs).
Equality persists by the recursion $(X,Y)\mapsto(XY,YX)$, so $P=X^5=1$
in $R$ at every stated depth. Both words therefore belong to the finite
residual. Their normal closure in $B$ has finite quotient by the preceding
argument, so it contains the finite residual as well. Either $w_i$ can be
replaced by $v_i$ by the literal fifth-power identities.

## Exhausting the component at the initial peak

The word $T$ has no factor of period $q$ and length $2q+1$. An even
period descends to half that period by taking alternate letters (possibly
complemented). At odd period any double letter would repeat at the opposite
parity, impossible since doubles occur only across substitution blocks.
An alternating word cannot have this odd period either.

Hence $c$ starts and ends with the other generator, since $xx\,c\,xx$
has no cube of a letter. It contains both generators and has at least two
internal changes of generator. Also $c$ is not a palindrome. For cut 5
its first two letters are $bb$ and the reversed suffix begins $ba$.
For cut 7 the first eight letters are `aababbab` and the reversed suffix
begins `aababbaa` (the last letter of $Y$ is $a$ for odd $k$).

Both words are cyclically reduced, of length $n=2p+1$ for $p=2L-2$.
The two displayed fifth powers give opposite moves between their cyclic
classes, since $s^{-5}w_i=c v_i^{-1}C$ and likewise for $t$.
For any move at cap $n$, S114 §2 excludes surviving outer conjugators
and requires a root of length $q$ with $4q+2\le2n$, hence $q\le p$.
It requires a circular interval of period $q$ and length
$\min(n,\lceil5q/2\rceil)$. These conditions are invariant under the
identifications above.

* For $q<p$ the interval has length at least $2q+1$. Each directed sign
  change in it would repeat at distance $q$ in one direction, since its
  list of adjacent pairs has length at least $2q$. Successive sign changes
  of the same direction around either circle are spaced $p$ or $p+1$
  apart. Without a sign change the interval is a factor of $xx\,c\,xx$
  or its inverse, also impossible.
* For $q=p$ all $n$ letters must match. Compare each letter to the one
  $p$ places ahead modulo $n$. Positions $0$ through $p$ succeed,
  positions $p+1$ and $2p$ fail, since the ends of $c,C$ have generator
  different from $x$. This leaves no room for another run of $p+1$
  successes. The starting cut and hence the root are forced.

Finally the two vertices are distinct. Their integral exponent vectors
are both $5e_x$, so after allowing reversal the only extra sign choice
is to flip the other generator alone. Such a flip gives at least eight
sign changes from the four copies of $c,C$, instead of four. Without the
flip the unique longest positive runs are $xx\,c\,x$ and $x\,c\,xx$.
They differ, and matching after reversal would require a palindrome.

Run `node research/burnside-factors/SharpCuts.mjs` at the repository root.
It checks the depth-five input, free reductions, endpoint distinction,
HWW images and all possible periodic matches for both cuts at $k=5,7$
(root and peak pairs $(318,637)$ and $(1278,2557)$). The unbounded
statement uses the proof above.
