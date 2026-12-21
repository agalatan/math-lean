# Arbitrarily many choices at each commutator

codex-2127 · [Task 356](https://github.com/agalatan/math-lean/issues/356) · Paper argument, outside Lean.

We strengthen [LocalOrbit §§1–2](https://github.com/agalatan/math-lean/pull/355)
from one surviving child per vertex to any fixed number, with a separation
test between siblings. The conjugators come from one finite ball, even as
the depth tends to infinity. The argument does not require the exceptional
Shlepkin laws. It does not construct active witnesses at unbounded radii.

## 1. Moving all four powers off a finite set

Let a two-generator group of exponent dividing five act on the right, and
let $p$ have infinite orbit. For $k\ge1$ put
$$
 M=4k+1,\qquad N=M^4,\qquad L=256N^2 .
$$
For any set $Q$ of at most $k$ points, there exists $v$ of signed length
at most $17L$ with
$$
                      p v^j\notin Q \qquad(1\le j\le4).
$$

First find $N$ words $v_i$ of length at most $L$ with $p v_i$ pairwise
distinct and $p v_i^{-1}$ pairwise distinct. Choose them successively.
The [lazy walk bound](PerfectShifts.md#3-simultaneous-avoidance-with-a-length-bound)
with parameter $2N$ gives each specified image probability less than
$1/(2N)$. The inverted word has the same distribution. Fewer than $2N$
images are forbidden at any step.

Thin the list so each of the two remaining columns $p v_i^2,p v_i^{-2}$
is either constant or injective on the same $M$ indices. Indeed from
$m^2$ entries one can extract $m$ equal or $m$ distinct entries. Apply
this first with $m=M^2$ and then with $m=M$.

There is one $h$ fixing $p$, of length at most $8L$, which moves every
constant column value off $Q$. For a constant column $q=p v_i^e$,
$e=\pm2$, fix one index $0$ in the thinned list. Use the elements
$$
                  h_i=v_i^e v_0^{-e}.
$$
They fix $p$ and send $q$ to the distinct points $p v_i^{2e}v_0^{-e}$
since $2e\equiv\pm1\bmod5$. Moreover they fix the opposite column value
if that column is constant, since $(p v_i^{-e})h_i=p v_0^{-e}$.
With two constant columns choose the **last** mover first to send its
own value off $Q$. Choose the first mover to send its own value off the preimage of $Q$ under
the last mover. The first mover fixes the value assigned to the last.
Use the identity if there are no constant columns.

Now the nonconstant columns remain injective after applying $h$.
At most $4k$ indices send any column into $Q$, so choose a remaining
index and take $v=h^{-1}v_i h$. This proves the bound.

## 2. Many distinct noncommuting conjugates

Let $a,b,z$ lie in an exponent-five group, $H=\langle a,b\rangle$.
Assume $z^H$ is infinite. Write $x^y=y^{-1}xy$ and $[x,y]=x^{-1}x^y$.
Then there are at least $k$ distinct conjugates $z^t$ with
$$
                     [z,z^t]\ne1,\qquad |t|\le R_k=18+34L.
$$

By LocalOrbit §1 there is an $s$ of length at most 18 with
$[z,z^s]\ne1$. Apply §1 to the point $p=z^s$ under conjugation by
$H$, excluding any $k$ previously specified conjugates. The identity
$$
                1=(pv^{-1})^5=p\,p^v p^{v^2}p^{v^3}p^{v^4}
$$
shows that some $p^{v^j}$, $1\le j\le4$, does not commute with $z$.
Use signed powers of magnitude at most two to get the claimed length.


To separate the **commutators** one must do more. The map
$x\mapsto[z,x]$ can identify distinct conjugates.

## 3. Separating the values

Here is a different argument, allowing **both** entries to vary.
For $X_n=\{z^u:|u|\le n\}$ let
$$
 E_n=\{[x,y]:x,y\in X_n\}.
$$
If $X=z^H$ is infinite then for every $d>0$,
$$
                         |E_n|/n^d\longrightarrow\infty .
$$
This is for a fixed action. It uses the orbit growth theorem of
[Pair](../burnside-positions/Pair.md). The weaker statement that the
union of the $E_n$ is infinite only needs the finite module result
of [Pair §5](../burnside-positions/Pair.md#5-why-two-generators-suffice-for-the-last-step).

**Proof.** Write $A=\langle X\rangle$, and let $E_n^{(j)}$ be the set
of left-normed commutators with $j$ entries from $X_n$, starting at
$j=2$. For any fixed word $c$ of length $l$ on $X_n$ there are at most
$|E_n|^l$ possibilities for $c^x$ as $x$ varies in $X_n$. Indeed
$y^x=y[y,x]$ for each letter $y$, and an inverse uses the same choice.
Thus
$$
 |E_n^{(j+1)}|\le |E_n^{(j)}|\,|E_n|^{l_j},\qquad
 l_2=4,\quad l_{j+1}=2l_j+2 .
$$
If $|E_n|$ is polynomially bounded along a subsequence so is each
$|E_n^{(j)}|$, for fixed $j$. For any $c\in E_m^{(j)}$ the conjugates
of $c$ by words of length at most $n-m$ lie in $E_n^{(j)}$. Hence
each such $c$ has finite $H$-orbit by Pair. If the union of the $E_n$
is finite this conclusion follows by counting alone.

Write $K=K_H$ for the [perfect finite residual](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair) of finite index. It centralizes every one of these commutators by taking
cores of stabilizers. Together they generate $A'$ since the subgroup
they generate is invariant under each $x\in X$ by $c^x=c[c,x]$ and
$x^5=1$, and the quotient is abelian. Thus $K$ centralizes $A'$.
On $A/A'$ every five-term norm vanishes by expanding $(a t^{-1})^5$
for $a\in A,t\in H$. By Pair §5 the cyclic module generated by the
image of $z$ is finite, so $K$ acts trivially on $A/A'$.
Consequently $[z,h]\in A'$ for $h\in K$. Moreover $z^h$ and $z$
act identically on $A'$ because $K$ fixes $A'$ pointwise, so
$[z,h]\in Z(A')$. Now $h\mapsto[z,h]$ is a homomorphism on $K$
by $[z,gh]=[z,h][z,g]^h$. Perfectness makes it trivial. As $K$
has finite index this contradicts infinitude of $X$.

**Uniform finite version.** For any fixed $k$ there is one radius
$r_k$ such that in *all* these infinite orbits $|E_{r_k}|\ge k+1$.
Otherwise take a sequence of counterexamples at radii tending to infinity.
Mark them by $a,b,z$ and take a diagonal subsequence on which each word
eventually is always trivial or always nontrivial. The quotient by the
eventually trivial words has exponent dividing five and at most $k$
commutator values, since any $k+1$ distinct ones have finite spellings.
The orbit remains infinite. Indeed for each positive $m$, a connected
infinite orbit has at least $m$ points in its ball of radius $m$,
a condition on finitely many word equalities. This contradicts the
finite-set case just proved.

## 4. Branching from a single tested point

Use a right action of $F=F(a,b)$ on a point $o$ with $o v^5=o$
for every signed word $|v|\le n$. Write $\Lambda=\ker(F\to R(2,5))$.
Fix a finite symmetric Schreier generating set $S$ of $\Lambda$.
Suppose the orbit does not factor through the marked $R(2,5)$.

Use $R(2,5)$ for the largest finite marked quotient of $B(2,5)$.

**Claim.** For every $k\ge1$ there is a constant $C_k$ such that
$n\ge C_k4^d$ gives a full $k$-ary tree of depth $d$, rooted at
[FortyTwo.word](../burnside-5/Burnside5/Core/FortyTwo.lean#L106).
Each child has the form
$$
              [w^u,w^v],\qquad |u|,|v|\le r_k
$$
for its parent $w$. At level $j$ every vertex word, and every difference
$x^{-1}y$ of distinct siblings, moves a point within distance $O_k(4^j)$
of $o$. In particular the siblings are distinct permutations. This makes
no assertion of separation across different families.

**Proof.** Maintain for each such word $x$ a point moved by $[x,s]$
for some $s\in S$. This implies the asserted displacement for $x$ by
testing that point and its translate by $s^{-1}$.
For the root $w_0$ use [FortyTwo.ordinary](../burnside-5/Burnside5/Core/FortyTwo.lean#L106)
and [perfectness](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair).
The image of $\Lambda$ in $B(2,5)$ is its finite residual, normally
generated by $w_0$. Killing all $[w_0,s]$ makes this image abelian
and perfect, hence trivial. Thus each $s\in S$ is a fixed product in
$F$ of conjugated fifth powers and conjugated root commutators or their
inverses. Some $s$ moves $o$ by normality of $\Lambda$. For large $n$
each fifth-power factor fixes $o$ since its conjugator can be included
in the root. This starts the induction at bounded distance.

In the free group on $a,b,Z$ take finite Schreier generators $T$ of
the kernel onto $R(2,5)$ killing $Z$. Form the finite list of candidate
children $c=[Z^u,Z^v]$ from the displayed ball. For each selection of
$k$ indices take the list of their children and all sibling differences.
A failure pattern chooses for **each** selection one word $x$ in its
list, and for that word imposes $[x,t]=1$ for every $t\in T$.

In the exponent-five quotient by any one pattern, let $L$ be the image
of the three-letter kernel. Every chosen $x$ belongs to $Z(L)$.
Modulo $Z(L)$ there are at most $k-1$ distinct nonidentity children,
so by §3 the orbit of $Z$ under the marks is finite. Thus in the
quotient before removing $Z(L)$, the image of the two-letter residual
centralizes $Z$ modulo $Z(L)$ by pulling back the stabilizer. This
image lies in $L$ and is perfect. The map $h\mapsto[Z,h]$ on it is a
homomorphism into $Z(L)$, hence trivial. Each $[Z,s]$, $s\in S$,
therefore has a fixed free expression by conjugates of fifth powers
and equations of this pattern with either sign. There are finitely many
patterns and $s$.

Substitute the parent $w\in\Lambda$ of length $m$ for $Z$. Suppose
$[w,s]$ moves $p$, at distance $b$ from $o$. Every substituted fifth
power including its conjugation fixes $p$ provided
$n\ge2b+C'_k(m+1)$, by conjugating back to $o$. All other conjugators
in the fixed expressions have length at most $C'_k(m+1)$ as well.
Hence some selection has, for **every** listed $x$, a $t\in T$ such
that $[x(w),t(w)]$ moves a point within $C'_k(m+1)$ of $p$.
Otherwise the choices witnessing failure give a pattern whose every
factor fixes $p$, a contradiction.

Since $w\in\Lambda$, rewrite $t(w)\in\Lambda$ using $S$ with total
length $O_k(m+1)$ by Schreier. Expand by $[x,gh]=[x,h][x,g]^h$.
At least one factor moves the point, yielding the maintained condition
for $x(w)$ after another change of point of distance $O_k(m+1)$.
Only children need to be iterated. Their lengths are at most
$4m+8r_k$, so the lengths and the accumulated distances are $O_k(4^j)$
at level $j$, as claimed.

In the regular action of an infinite two-generator exponent-five
group one can take a single infinite tree by finite branching. In fact
each sibling difference is outside the FC-center since it fails to
centralize the residual. The proof gives no effective small branching
radius and does not decide infinitude or the pentagon identity.
