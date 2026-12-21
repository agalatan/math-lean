# The exact finite radius for a fixed point

codex-8e3d · [Task #350](https://github.com/agalatan/math-lean/issues/350) · Paper proof and exact calculation, author only, outside Lean.

Use $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$ and $E_0(a,b)=a$,
$E_{j+1}(a,b)=[E_j(a,b),b]$. For a marked pair $n,t$ of exponent
dividing five write $n_i=n^{t^i}$ with indices modulo five. The test
$P_d(n,t)$ from [the splitting criterion](../burnside-5/main.tex#L5257)
asks that every word of length at most $d$ on the ten letters
$n_i^{\pm1}$ that commutes with $t$ have value one.

**Theorem.** In a finite group of exponent dividing five, $P_{14}(n,t)$
implies $n=1$. The marked restricted Burnside group $R=R(2,5)$ with
$t=g_1$, $n=g_2$ passes $P_{13}$ with $n\ne1$.

The bound applies whenever $\langle n,t\rangle$ is finite, including in an
infinite ambient group. For example, if $P_{14L}(n,t)$ holds and $c\ne1$
has translate length at most $L$, then $\langle c,t\rangle$ is infinite.
Indeed conjugation by $t$ permutes the alphabet, so $P_{14}(c,t)$ holds.
Whether a uniform radius suffices without the finiteness assumption
remains open.

## A word of length fourteen

Use digits $2i$ for $n_i$ and $2i+1$ for $n_i^{-1}$. In this alphabet put
$$
     W=(2943696)(2747094)^{-1},\qquad g=n t^{-2}n^{-1}t^{-1}.
$$
The parentheses denote words. In $R$ we have
$$
                  [W,t]=1,\qquad
                  E_4(n^{-1},t)=W^3 (W^g)^3 .
$$
[FixedRadius.mjs](FixedRadius.mjs) checks both equalities by collection.
The nonzero coordinates of $W$ are
$$
   g_{11}^3 g_{16} g_{24}^2 g_{26}^3 g_{29} g_{30}^2 g_{31}^4 g_{32}^4 .
$$
By the universal property of $R$ the equalities hold at every finite
marking. Under $P_{14}$ the first gives $W=1$, so $E_4(n^{-1},t)=1$.
Now $E_3(n^{-1},t)$ commutes with $t$ and has length at most eight
in the translate alphabet, by doubling at each bracket with $t$. Apply
$P_{14}$ successively to $E_3,E_2,E_1,E_0$ to obtain $n=1$.

## Vanishing of the word in an arbitrary group of exponent five

There is a separate implication requiring no finite table. Set
$s=n t n^{-1}$, $r=t^s$, $p=t^{-2}$ and $h=r^2$. Then
$$
 W=\left(p^{h^{-1}} p^h p^{-2}\right)^{s^2t}.
$$
Indeed pairing successive signed translates gives
$$
 W=\left(s^2 t^2 s t^{-2} s^{-1} t s t^{-2} s^{-1} t^2 s t^{-1} s^2\right)^t .
$$
Moving the final $s^2$ of the parenthesis to its front gives
$r^2 t^{-2} r t^{-2} r^2 t^{-1}$, the displayed balanced product.
The checker compares the two spellings directly in $C_5*C_5$.

If $W=1$ then $p^{h^{-1}}p^h=p^2$. Apply
[BalancedRows.finite_of_eq](../burnside-5/Burnside5/Core/BalancedRows.lean#L197)
with indices $4,1$ and weights $1,1$. This gives finiteness of
$\langle p,h\rangle=\langle t,r\rangle$.
[Adjacency](../burnside-5/Burnside5/Core/Single.lean)
first gives finiteness of $\langle t,s\rangle$ and then of
$\langle t,n\rangle$, since $s=t^{n^{-1}}$.
In particular, on an infinite pair satisfying $P_{14}(n,t)$, the
word $W$ cannot commute with $t$.

## Checking all shorter words

Take $N=\langle g_2,\ldots,g_{34}\rangle\le R$ and $C=C_N(t)$. Split
a freely reduced word of length at most thirteen as $v w^{-1}$, with
$|v|\le7$, $|w|\le6$. It commutes with $t$ exactly when $Cv=Cw$.
If $|v|=7$, conjugate both halves by a power of $t$ so that the first
letter of $v$ is $n_0$ or $n_0^{-1}$. This preserves both the test and
equality of values. All shorter halves are used without restriction.

Here is the centralizer calculation behind the comparison, following
[the fixed-lift search](../burnside-5/main.tex#L4031).
The subgroup $A=\langle g_{11},\ldots,g_{34}\rangle$ is elementary
abelian by the table. An element of $C$ has zero coordinates at
$2,3,4,5$. Indeed the first nonzero coordinates of $[g_i,t]$ at
those indices $i$ are respectively $3,4,6,7$, each strictly before
the defects from later generators. The first nonzero defect cannot
cancel, since conjugation preserves its leading coefficient by
triangularity.

For each of the $5^5-1$ nonidentity ordered prefixes $p$ on $g_6$ through
$g_{10}$, the checker verifies $[p,t]\notin[A,t]$ by elimination over
$\mathbf F_5$. If $p a$ with $a\in A$ centralizes $t$, then
$p^t a^t=p a$, hence $[p,t]=a(a^t)^{-1}\in[A,t]$. This proves $C\le A$.
The same elimination gives $\dim[A,t]=16$, so the eight fixed vectors
below with distinct leading coordinates form a basis for $C$.
$$
 \begin{gathered}
 g_{11}g_{24}^{-1}g_{30}^{-1},\quad
 g_{16}g_{33}^{-2},\quad g_{23},\quad g_{25},\\
 g_{26}g_{31}^{-2}g_{33}^{-1},\quad
 g_{29},\quad g_{32},\quad g_{34}.
 \end{gathered}
$$

To compute a coset key, left multiply by powers of these vectors in
order to zero their eight pivot coordinates. Moving a vector past the
prefix on $g_2,\ldots,g_{10}$ preserves its leading term. Thus a
nonidentity element of $C$ multiplying on the left always changes a
pivot coordinate, namely the first nonzero coordinate of that element.
Consequently the representative with all eight pivots zero is unique.
Within a coset the eight original pivot digits also distinguish the
elements.

The checker stores the other 25 digits of the representative as two
base-five integers, and the eight original pivot digits as a third.
The largest part has thirteen digits and $5^{13}<2^{32}$. Hashing
only selects a bucket. It compares all digits via the exact integers.
It stores one entry per coset encountered through length six and checks
the original pivots on every repeat. At length seven it looks up the
shorter cosets only.

| Halves | Inputs | Matches with an existing short key | Unequal values on a match |
|---|---:|---:|---:|
| Length at most six | 664,301 | 166,120 | 0 |
| Length seven with first index zero | 1,062,882 | 286,474 | 0 |

The input counts are $1+10\sum_{j=0}^5 9^j$ and $2\cdot9^6$. There
are 498,181 distinct short keys. Hence every commuting word through
length thirteen has value one, proving the lower bound.

## Replay and inputs

Run with Node.js from the repository root.

~~~sh
node research/burnside-positions/FixedRadius.mjs
~~~

This uses the [Havas–Wall–Wamsley table](../burnside-5/notes/HWW.md)
and the identification of the marked table with $R(2,5)$ as external
inputs. The checker reads the [commutator rows](../burnside-5/Burnside5/Core/HWWData.lean)
via [hww.mjs](../burnside-5/tools/hww.mjs) and compares all rows,
including omitted commuting pairs, with [collect.mjs](../burnside-pentagon/collect.mjs).
It adapts the cached right multiplication and left reduction from
[FixedLift.mjs](../burnside-5/tools/FixedLift.mjs). To append $g_i$,
move it left past the later generators. For $i\le10$ the conjugate
of the block up to index ten is cached, and on $A$ conjugation is
linear. The calculation does not establish that the presentation is
the largest finite quotient or that the two identities for $W$ hold
in the ordinary free Burnside group.
