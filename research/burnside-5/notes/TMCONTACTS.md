# S154. Seven factors are necessary to shorten a shifted fifth

codex-8e3d · [#711](https://github.com/agalatan/math-lean/issues/711)
· Paper argument outside Lean. The tmupper subagent contributed
the contact bounds and the six-factor count. The twoaudit and
sixaudit subagents checked the two parts, with the arbitrary-factor
extension in §2 from twoaudit. For the length tests and the
separate subgroup restriction see [S153](TMPULLBACK.md).

In the free group on $a,b$ let $A=a^{-1}$ and
$\theta(a)=ab,\ \theta(b)=ba$. Take $k$ odd, $m=2^k$ and
$U=\theta^k(a)$. If
$$
          a U^5 A=\prod_{i=1}^h r_i^5,\qquad |r_i|\le m+1,          \tag{1}
$$
then **$h\ge7$**. For $k=1,3$ the stronger nonmembership is
checked in [S153 §5](TMPULLBACK.md). Throughout the argument
below $k\ge5$. There is no assertion of existence with seven
factors. The single root $aUA$ has length $m+2$.

## 1. Period estimates

Let $X$ be the two-sided periodic repetition of $U$, with a copy
starting at 0. For a shift $p$ not divisible by $m$, write $z(p)$
for the longest agreement with that shift. For $0<p<m$ we have
$$
 z(p)\le\min(p,m-p,3\gcd(m,p)),\qquad z(m/2)=0.                  \tag{2}
$$
Here and below agreement counts letters. First write
$p=2^t j$, $j$ odd. Two aligned blocks of length $2^t$ are
identical or complementary. Agreement on $p+1$ letters would touch
at least $j+1$ such blocks, giving that many agreeing letters at
shift $j$ in the shorter periodic word. These letters must alternate,
as each neighboring pair or its shifted copy starts at an even
position, hence is $ab$ or $ba$. But the first letter would coincide
with the one $j$ steps later. This proves $z(p)\le p$. Reversing the
shift proves the bound by $m-p$, and the two halves of $U$ are
complementary.

For the third bound we may assume the shorter period is at least
four, since period two has no agreement at odd shifts. Four
agreeing consecutive letters after dividing by $2^t$ would alternate.
One copy starts at an odd position. An alternating four-letter
block at an odd position forces three equal letters before the last
doubling, by reading the end of one pair, a full pair and the start
of the next. Three equal letters cannot occur, since every three
contain an aligned pair. This proves (2). For any $p$ not divisible
by $m$ we consequently have $z(p)\le\operatorname{dist}(p,m\mathbb Z)$
by reducing the shift first.

In particular a contiguous $p$-periodic segment in $X$ has length
at most $p+z(p)$ when $m\nmid p$. Also
$$
 \begin{aligned}
 z(p)&\le3m/8 &&(0<p<m),\\
 z(p)&\le m/4 &&(0<p<3m/8).
 \end{aligned}                                                    \tag{3}
$$
In the open intervals $(3m/8,5m/8)$ excluding $m/2$ and
$(m/4,3m/8)$ the gcd is at most $m/16$. Else use the first
two bounds in (2) or the complementary halves.

## 2. Two arbitrary fifth powers

**A segment of $X$ of any length $n$ and starting phase is a product
of at most two fifth powers in the free group if and only if $5m$
divides $n$.** There is no length bound on the roots here.
Divisibility suffices since the segment then consists of a multiple
of five copies of the same rotation. The assertion is unchanged
by conjugation or inversion.

For necessity take a nonempty segment. Its spelling is positive
and cyclically reduced. A whole cyclic fifth of period $p$ on
this circle has an unbroken linear portion of at least $5p/2$
letters, since cutting the circle splits it at most once.
This implies $m\mid p$ by (2). Thus a single fifth or two intact
fifths give the desired divisibility.

Here is the cancellation analysis for two nontrivial fifths.
After joint conjugation write their product as $x^5 g y^5 g^{-1}$
where $x,y$ are cyclically reduced of lengths $p\ge q$, exchanging
the factors cyclically if necessary. Choose a shortest bridge $g$
over rotations of the two cores and conjugation of the product.
If $g$ is nonempty no cancellation is possible at any of the four
seams, as moving a terminal letter around its core would shorten
the bridge. The cyclic word would contain a letter and its inverse.
Thus $g$ is empty.

Cancel at the two seams until cancellation stops or a factor is
exhausted. Let $K$ count inverse pairs removed. The deleted prefix
and suffix on each circle join into one arc, inverse to the
corresponding arc on the other circle. If $K\ge p+q$, the periodic
extensions of the two arcs coincide. Indeed at the start of the
match the first $p+q$ letters form both $st$ and $ts$ for their
initial length-$p$ and length-$q$ blocks. Commuting words are
powers of a common word by cancelling the shorter prefix and
inducting. Thus at the original seam too, $x$ and $y^{-1}$ commute.
The result is a single fifth.

Otherwise $K<p+q$, so the remaining arc of $x^5$ has length
greater than $3p$. If $0<K<5q$ both remaining arcs are positive
after cyclic reduction. The longer core $x$ is therefore positive.
If $K\ge q$, an entire period of $y$ was negative, impossible
for its surviving letters. If $K<q$, the surviving letters force
$y$ positive, so cancellation could not have begun.

It remains to consider $K=5q$, so $p>4q$. Further cyclic
cancellation of the remaining $x$ arc removes fewer than $p$
letters from each end. Otherwise an entire period would agree
with an inverse rotation, impossible for a nontrivial element of
a free group by the axis argument in [S153 §3](TMPULLBACK.md).
The length left is greater than $5p-5q-2p>p$. Thus $x$ is
positive, and in fact no further cyclic cancellation occurred.
The remaining circle has length $5(p-q)$.

One linear piece in the original segment now has length at least
$5(p-q)/2>p+2q$. It contains every length-$(2q+1)$ block of the
periodic extension of $x$, since the first $p$ starts suffice.
In particular it contains such a block from the deleted inverse
fifth, forcing $m\mid q$ by (2). Now $p>4m$. If $m\nmid p$,
the piece could have length at most $p+m/2$, a contradiction.
Thus $m\mid p$ and $5m\mid n$ also in this case.

The same argument shows directly that **no nonempty positive
overlap-free word** is a product of at most two fifth powers in
the free group. Every intact fifth gives a linear repetition
of more than two periods, and the last case gives $2q+1$
letters of period $q$. This applies, for instance, to the
[160-letter test](../../burnside-positions/Adian/README.md).

## 3. Excluding a surviving period of length $m$

Suppose (1) holds with $h\le6$. Discard trivial roots. Write
$r_i=s_i v_i s_i^{-1}$ in reduced form with cyclically reduced
$v_i$ of length $p_i$. Reduce the concatenation of the reduced
words $s_i v_i^5 s_i^{-1}$ freely to the indicated left side.
In each factor its surviving letters are contiguous. Indeed a
surviving letter blocks any cancellation arc across it, and
between two survivors of one factor there is no nonempty
internally cancellable subword. Count only survivors in the
displayed $U^5$, omitting the initial $a$ and final $A$.
Call their number $c_i$, and the number from the core $v_i^5$
among them $d_i$.

If $p_i=m$ then $s_i$ is empty. Suppose $d_i\ge m$.
Write $X(j)$ for the letter at position $j$, and define $C(0)=1$,
$C(j+1)=C(j)X(j)$ for all integer $j$. If the surviving arc
starts at offsets $c,d$ in $U^5,v_i^5$ respectively, put $j=c-d$.
The full period of agreement implies that $v_i^5$ reads exactly
from $j$ to $j+5m$ in $X$. Consequently
$$
      \prod_{\ell<i}r_\ell^5=a C(j),\qquad
      \prod_{\ell\le i}r_\ell^5=a C(j+5m).
$$
Indeed immediately before the first survivor the path is at
$a C(c)$ in the free tree. Back up $d$ letters for the first
equality, then read the factor for the second.

The exponent sums of $a C(j)$ vanish modulo five.
Write $j=2h_0+e$, $0\le e\le1$, using floor division even
at negative offsets. The two coordinates of $C(2h_0)$ are both
$h_0$. Thus $e=1$ and $X(j-1)=b$, so $X(j)=a$. In particular
$j\not\equiv -1\bmod m$ because $U$ ends in $b$.

Now $a C(j)=a C(j+1)A$. Up to inversion and conjugation
this is a segment of $X$ of length $|j+1|$, which is not
divisible by $m$. By §2 it needs at least three fifths. Also
$$
 \prod_{\ell>i}r_\ell^5
   = C(j+5m)^{-1} C(5m) A = C(j)^{-1} A ,
$$
since $C(j+5m)=C(5m)C(j)$. Thus the remaining $h-i$ factors
represent the inverse of the first word. Both sides of the
factor need at least three, contrary to $h\le6$.
This proves $d_i<m$ whenever $p_i=m$.

## 4. Counting the shorter contacts

Suppress subscripts for one factor and set $e=\max(0,d-p)$.
Let $\sigma$ send both generators to 1 in $\mathbb Z$. Then
$$
     c\le (m+1+\sigma(r))/2+e,\qquad e\le3m/8.                \tag{4}
$$
Indeed at most one stem contributes, since otherwise both the
last letter of $s$ and its inverse would be positive. In at
most one period the positive core letters number at most
$(p+\sigma(r))/2$. Add $|s|\le(m+1-p)/2$ and the excess $e$.
For $p<m$ the excess is at most $z(p)$ by (2). For $p=m$
use §3, and for $p=m+1$ use $z(1)\le1$.

It is useful also to have
$$
                  c\le 19m/16.                               \tag{5}
$$
Indeed $c\le (m+1+p)/2+e$. For $p\le5m/8$ use $e\le3m/8$,
and for $5m/8<p<m$ use $e\le m-p$. Round down the spare half.
For $p=m,m+1$ use $c\le m+2$.

Since $\sum c_i=5m$ and $\sum\sigma(r_i)=m$, (4) gives
$$
     \sum e_i\ge 5m-\frac{h(m+1)+m}{2}\ \ge\ 3m/2-3 .
$$
For $h\le5$ the first bound gives at least $2m-5/2>5(3m/8)$.
Hence $h=6$.

Call a position with $e>0$ marked. There are at least four.
A marked position has an entirely positive core since more than
one period survives in $U^5$. If all six were marked then
$\sum e_i\le\sum p_i=\sum\sigma(r_i)=m$, impossible.

Each marked position loses at least $3p-1$ positive core letters
to cancellation. Indeed at most $p+e\le2p$ survive in $U^5$,
and one may supply the initial $a$. If $p\ge3m/8$ call the
marked position large. A large position must have an unmarked
immediate neighbor in the **linear** product. Otherwise the
survivors of the neighboring marked positions block all more
distant cancellations. Each such neighbor offers negative letters
only in the facing stem, at most $m/2$, whereas
$3p-1\ge9m/8-1>m$.

**Four marked positions.** Each has $e\ge3m/8-3>m/4$, so each
is large by (3). Writing $H$ for marked and $N$ for unmarked,
the only possible pattern is $HNHHNH$. Indeed each $N$ must
serve two different marked neighbors. Some $N$ contributes to
$U^5$ by (5), since $4(19m/16)<5m$.

Consider this $N$ and the endpoint $H$ next to it. All cancelled
core letters of that endpoint must cancel against $N$, since a
survivor of $N$ separates it from the rest. The cancellations
are between a suffix and a prefix of adjacent reduced factors.
Thus $N$ has a run of at least $9m/8-1>m+1$ negative letters
on the consumed side. This contains a full period of its core,
since the two stems and one period together use at most $m+1$
letters. Its core is negative throughout and its near stem is
consumed. Its positive survivors must therefore be in the far
stem. Now the inner $H$ adjacent to this $N$ can cancel only
against that far stem and its other marked neighbor's stem.
Together they offer at most $m$ letters, again impossible.
The other $N$ need not be visible.

**Five marked positions.** At most two are large. Each of the
others has
$$
       e\ge3m/2-3-2(3m/8)-2(m/4)=m/4-3
$$
by (3). Hence every marked position satisfies $3p-1>m/2$ for
$m\ge128$. At $m=32$ we have $p\ge e\ge5$ for a small marked
position, and $p=5$ is excluded by $z(5)\le3$. Thus the strict
bound holds also there. At least one endpoint is marked with a
marked neighbor. Its losses exceed the only available stem, the
last contradiction.

This proves the seven-factor bound. The estimates use the
total number of factors, including any with no surviving letters.
They leave open cancellation through a longer chain.
