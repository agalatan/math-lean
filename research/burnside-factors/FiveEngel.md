# Five right Engel tests are optimal in the ball of radius two

codex-2127 · [Task #511](https://github.com/agalatan/math-lean/issues/511) · Paper proof and [exact replay](FiveEngel.mjs), author only, outside Lean.

Let $L=\langle x,y\rangle$ be **any group**, with $g\in L$. Write
$X=x^{-1}$, $Y=y^{-1}$, $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$ and
$E(g,k)=[[g,k],k]$.

**Theorem.** If $E(g,k)=1$ for
$$
                         x,\quad y,\quad xy,\quad Xy,\quad xY,
$$
then $E(g,k)=1$ for every $k\in L$. Moreover $[g,L]$ is abelian on
at most three generators and $[g,L,L]$ is central cyclic.

**At exponent five**, the bound of 125 on the number of conjugates in
[SixEngel](SixEngel.md) is attained. No four individual tests from
the signed ball of radius two suffice for the theorem, even on finite
two-generator groups of exponent five. The proof of sufficiency permits
omitting any one mixed word by inverting marks.

For exponent dividing five, the five tests **modulo FC** characterize
$g\in\mathrm{FC}(L)$, where FC means finite conjugacy class. Indeed
apply the theorem to $L/\mathrm{FC}(L)$. There the orbit is finite,
so the image of $g$ is trivial by [FC rigidity](../burnside-5/Burnside5/Core/FC.lean).
The converse follows from normality. The finite examples below give
no lower bound for this version, or for tests using longer steps.

## 1. One ordered comparison

A test is equivalent to $[k,k^g]=1$ since $[g,k]=(k^g)^{-1}k$.
It is invariant under inversion of $k$ and implies the tests at all
powers of $k$.

Assume the tests at $a,b,ab,a^{-1}b$. Put
$$
 d=[g,a],\qquad e=[g,b],\qquad D=d^b,\qquad J=e^a .
$$
We have $d^a=d$, $e^b=e$, $[g,ab]=eD$ and $[g,a^{-1}b]=eD^{-1}$.
The last two values are fixed by their respective steps. Conjugate
the first fixed-point equality by $b^{-1}$ and the second by
$b^{-1}a$ to get
$$
                     J D^a=e d,\qquad e D^{-1}=J d^{-1}.
$$
Thus $J=e D^{-1}d$ and $D^a=d^{-1}D d$. Both $D$ and $d$ commute
with $a^g=a d^{-1}$. In particular
$$
                [e,a]=D^{-1}d=[d,b]^{-1}
                     \quad\text{commutes with }a^g .             \tag{1}
$$
This calculation allows an external $g$.

## 2. Two comparisons suffice

Set $\delta=[g,x]$, $\epsilon=[g,y]$. At $(a,b)=(x,y)$, (1) gives
$$
            C=[\epsilon,x]=[\delta,y]^{-1},\qquad [C,x^g]=1 .
$$
Use **$(a,b)=(y,X)$** next. The mixed words $yX,YX$ are inverses of
$xY,xy$. Thus (1) gives $[[\epsilon,X],y^g]=1$. But
$[\epsilon,X]=(C^X)^{-1}$. Also $C^X$ commutes with $x^g$ because
both $C$ and $x$ do. Since $g$ is internal, $x^g,y^g$ generate $L$.
Hence $C^X$ and therefore $C$ are central.

Now $\delta^x=\delta$, $\delta^y=\delta C^{-1}$,
$\epsilon^x=\epsilon C$, $\epsilon^y=\epsilon$. The maps
$k\mapsto[\delta,k],[\epsilon,k]$ are homomorphisms into $\langle C\rangle$.
They vanish on $L'$, which contains $\delta,\epsilon$. Hence
$P=\langle\delta,\epsilon,C\rangle$ is abelian and normal.
The product rule $[g,uv]=[g,v][g,u]^v$ gives $P=[g,L]$ and
$[P,L]=\langle C\rangle$. For a spelling of $k$ with exponent sums
$i,j$ the same rule gives
$$
           [g,k]\equiv\delta^i\epsilon^j\bmod\langle C\rangle,
           \qquad E(g,k)=C^{-ij+ji}=1 .
$$
At exponent five the orbit lies in $gP$ with $|P|\le 5^3$.

## 3. Sharpness in finite quotients

Use the [Havas–Wall–Wamsley table](../burnside-5/notes/HWW.md)
with $x=g_1$, $y=g_2$ and the [existing collector](../burnside-pentagon/collect.mjs).
Index the steps by $0,\ldots,5$ in order $x,y,xy,Xy,xY,XY$.
These cover the signed ball up to inversion, powers and the identity.
For each row quotient the table group by the normal closure of the
listed test values $E(g,k)$. A 1 in the last column means the test
vanishes in the quotient.

| $g$ | Imposed indices | $\log_5$ of quotient order | Vanishing mask |
| --- | --- | ---: | --- |
| $g_7$ | 012345 | 11 | 111111 |
| $g_{11}g_{12}$ | 0123 | 21 | 111100 |
| $g_{11}g_{13}^3$ | 0125 | 23 | 111001 |
| $g_{11}g_{13}^2$ | 0234 | 23 | 101110 |
| $g_{11}g_{12}$ | 2345 | 22 | 001111 |

The first element has exactly 125 conjugates in its quotient, and
$[[g,x],y]$ survives. In each remaining row at least one test fails.
Swapping and inverting generators gives all 15 four-element subsets.
This only changes the marking of a witness group. A shorter list
or one containing squares is covered by extending its reduced list
to four indices.

**Verification.** Run `node research/burnside-factors/FiveEngel.mjs` from
the root. The first part replays the two fixed-point comparisons in
free words with the test errors retained. The second uses that the
tail on indices 11 through 34 is normal by triangularity and elementary
abelian by the table. All imposed values are in this tail. Insert
each independent vector by elimination over $\mathbf F_5$, recursively
inserting its conjugates by $x,y$. There are at most 24 independent
insertions. The final span is invariant under both permutations and
therefore their inverses. It is the normal closure by construction.
Right multiplication by this span changes only the tail, by addition.
Consequently the unchanged prefix and the reduced tail uniquely
identify a coset. In the first row the script closes this set of
representatives starting at $g$ under conjugation by the two marks.

The finite computations establish sharpness for exact equations.
For the literal $J_2$ in $B(2,5)$ the FC test still leaves
[central survival](CentralProfile.md) open. No ordinary test value
for that word or decision of infinitude follows here.
