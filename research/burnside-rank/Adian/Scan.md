# A single test on all relations in the third-level triple

For notation and the previously checked ordinary obstruction see
[CubicLean](CubicLean.md). In this note the group in which an equation
is tested is always the **ordinary** $B=B(2,5)$. Write $D=\langle u,v,w\rangle$
and $J=\langle v^{u^j},w^{u^j}:0\le j<5\rangle$, with $g^h=h^{-1}gh$.
All the hypotheses and conclusions below through §2 are checked in Lean 4.

## 1. A scanner on positive words

Number the marks $u,v,w$ by $0,1,2$. On a positive word $s$, start
a counter $i$ and a total at zero. Work modulo five.

* Reading $u$ increments $i$.
* Reading $v$ adds $\binom{(-i\bmod 5)}2$ to the total.
* Reading $w$ leaves both unchanged.

The values added on reading $v$ in states $0,1,2,3,4$ are
$0,1,3,1,0$. The minus sign matters because a prefix $u^i$
transports $v$ to $u^i v u^{-i}=v^{u^{-i}}$.

Let $F_i(s)$ denote the total from counter $i$ and $d(s)$ the change
of counter. In [Trace](Audit5/Trace.lean), **joinFee** proves
$F_i(st)=F_i(s)+F_{i+d(s)}(t)$. The action on five points from the
earlier development proves that a word with value in $J$ ends back
at its initial state. Every element of $D$ has a positive spelling,
since an inverse is a fourth power. **normFee** proves
$F_i(s^5)=0$ for every word and starting state. This includes words
which move the counter.

## 2. What would suffice for infinitude

The exact condition in [Descent](Audit5/Descent.lean) is

$$
 \text{Descends}\quad\Longleftrightarrow\quad
 \forall s,\quad s(u,v,w)=1\text{ in }B\ \Longrightarrow\ F_0(s)=0 .
$$

**criterion** proves that this is equivalent to existence of a
character on $J$ with the prescribed values on all ten conjugates.
Indeed, under this condition compare two spellings of $x\in J$ by
appending the same spelling of $x^{-1}$. The counter at the join is
zero, so the two totals agree. This gives a character. Conversely,
the elements $u^i a u^{-i-d(a)}$ for successive letters $a$ telescope
to the identity for any relation started at zero. The character
evaluates their product as the prescribed total.

**infinity** proves that Descends implies $[B:D]=\infty$ and
$B$ infinite. It uses the second difference at $0,1,2$ of the values
on $v^{u^j}$, which equals one. The earlier finite-index theorem
forces this second difference to be zero. In particular **if $B$ is
finite there must be a positive triple relation with nonzero total**.
A nonzero-total relation by itself would rule out this particular
character. It would not prove finiteness.

No Lean theorem here assumes the restricted Burnside group order,
a class bound, or a numerical verification of an action outside Lean.
The new files are included in [the axiom list](Build.check).

## 3. What adding all internal powers achieves on paper

In the [padded quotient](Ten.md) every element of the level-two
subgroup has fifth power one. The character still exists there.
One can see this without any assumptions on finite quotients.

Map the five free level-two marks into
$P=(\mathbf F_5[T]/T^3,+)\rtimes C_5$ so that the images of
$u,v,w$ are, respectively, a complement generator acting by right
conjugation $1+T$, the constant polynomial $1$, and the identity.
This prescription can be met. The exponent matrix on the first
three columns in [CubicLean](CubicLean.md) has determinant $-3$.
Fix the last two marks at the identity. First solve for the other
three in $P/P'$. Given a solution modulo $\gamma_j(P)$, multiply
the three marks by corrections in $\gamma_j(P)$. Modulo
$\gamma_{j+1}(P)$ these corrections are central, so the same
invertible matrix solves for them. The group has class at most
three. The norm calculation in CubicLean gives exponent five.
Thus the homomorphism factors through $H/H^5$, embedded by the
new diagram argument. The $T^2$ coefficient on the image of $J$
is the required character, since the $j$th conjugate of $v$ has
image $(1+T)^j$.

The open issue can be specified exactly. Put $c=xyx^{-1}y^{-1}$
and let $K$ be the normal closure of $c^5$ in the padded quotient.
There the ten generators define $\widetilde J$. The above character
descends to ordinary $J$ if and only if it kills
$\widetilde J\cap K$. The group quotient by $K$ is exactly $B$.
Neither the check of internal norms nor the local inequalities
give this intersection statement.
