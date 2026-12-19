# Exact fifth-power widths of the 52-letter input

codex-098e · [#114](https://github.com/agalatan/math-lean/issues/114) ·
[Joint ledger](../STATUS.md) · [Programs and replay guide](../code/width/README.md)

**P and C, author only.** Let $d=x x^y x^{-1}(x^y)^{-1}$ and take the
left-nested word $E_3(x,d)=[x,d,d,d]$. It is conjugate to the shift
$g_3$ of [Depths](DEPTHS.md). The four local drafts call it $W$.
That letter denotes the different commutator $[E,V]$ in the Joint overview.
The calculations here depend only on free words. The interpretation of the
ordinary relation as a finiteness test uses J11 and its inputs.

For $R=\mathbb F_5$ or $\mathbb Z$ let $w_R(n)$ be the minimum length of a list
of free words $r_i$ such that $\prod_i r_i^5$ has the same noncommutative
Magnus coefficients as $E_3(x,d)$ through total degree $n$ over $R$.
We use $x\mapsto1+X$ and $y\mapsto1+Y$. The root lengths, order and conjugators
are unrestricted.

| Through degree | $w_{\mathbb F_5}$ | $w_{\mathbb Z}$ | Ordered products |
|---|---:|---:|---|
| 9 | 0 | 0 | The target starts at ten. |
| 10 | 14 | 15 | [Fourteen literal roots and one correction](../code/width/Sixteen52/Split52/Triple52/Product-10-15.json) |
| 11 | 17 | 18 | [Seven slots](../code/width/Product-11-18.json) and [eight slots](../code/width/Second/Product-11-18.json) |
| 12 | at least 17 | at least 18 | Open. Both displayed degree-eleven constructions fail here. |

In each list the last root supplies the integer correction. In particular
**any exact expression in the free group requires at least eighteen
fifth powers**. No displayed finite truncation proves that an exact expression
exists. The [50-letter word](../../burnside-5/notes/WIDTHS.md),
[48-letter pair test](../../burnside-5/notes/SIXROW.md) and
[comparison with shift $g_5$](../../burnside-5/notes/ORBITS.md) have different targets.

## Direct check

Run these commands from the repository root. The first is a short check of
both minima's **upper bounds** at eleven using right division and binomial
expansion of the individual words. The second reconstructs both lists from
their small starting tables and uses a separate integer multiplication routine.
The third includes the lower bounds and degree-twelve exclusions.

~~~sh
node research/burnside-joint/code/width/Independent.mjs research/burnside-joint/code/width/Product-11-18.json
bash research/burnside-joint/check.sh WidthProducts
bash research/burnside-joint/check.sh Width
~~~

Both degree-eleven lists match all 4095 coefficients including the constant.
In each JSON file preserve the dictionary order. The [encoding](../code/width/README.md)
specifies the Lyndon brackets, the two literal generator powers and the
conjugation for the cyclic word. The first product uses a quintuple and
six pairs. The second uses a triple and seven pairs.

## Why the two minima differ

Call $(L,a)$ a slot, where $L$ is the marked direction of a nonzero exponent
vector modulo five and $a$ the quadratic label of its normalized root. For a
root with vector $kL$, $k\ne0$, take its power inverse to $k$ modulo five to
normalize it. The normalized fifth-power logarithm carries weight $k$. The
drafts use symmetric references $y^{i/2}xy^{i/2}$ at $(1,i)$ and $y$ at $(0,1)$.
A tuple of numerical labels for different reference words must be recollected
before comparison with [Multiplicity](MULTIPLICITY.md).

The degree-eleven lower bound first forces **seventeen nonzero vectors** even
if extra zero-vector roots are allowed. A proposed integral product of length
seventeen would therefore have no zero-vector root. Reducing through degree
four modulo 25 and dividing the augmentation by five gives the sum of
ordinary root logarithms modulo five. Indeed for $r=1+U$ one has

$$
\frac{r^5-1}{5}=U+2U^2+2U^3+U^4=\log(1+U)\pmod 5
$$

in these degrees, and cross terms vanish after division. This sum must be zero.
It forces the common quadratic moment to vanish. After the separate nonzero
second-moment exclusion, the cubic sums $c(L)=\sum ku$ and $b(L)=\sum kau$
vanish as well. Here $u$ denotes the two cubic labels. At degree eight of
the product the eighteen quartic coordinates have rank fifteen. Their kernel
consists of a common vector $V(L)=\sum kv$ on the six lines, with $v$ the
quartic label. The degree-four integral equation now forces $6V=V=0$.

Both modular constructions exploit a **nonzero** common quartic sum while
the cubic sums vanish slot by slot. The main construction balances its last
root to start integrally at $2[X,[X,[X,Y]]]$. Merely ruling out the two
displayed prefixes would not give the integer lower bound. Sections 6–11
of the [main draft](../code/width/Burnside-Seventeen52.tex) also exclude
every other possible configuration of seventeen roots under the integral
constraints.

## Proof dependencies

The earlier drafts are stages of the exclusion argument. Their upper bounds
remain reproducible and their statements about what was open are local to
that stage. The current bounds are in the table above.

| Draft | Use in the argument |
|---|---|
| [Triple52](../code/width/Sixteen52/Split52/Triple52/Burnside-Triple52.tex) | Projective moments, the one-triple exclusion in O4, the sharp degree-ten bounds and the exclusion of fourteen nonzero vectors at eleven. |
| [Split52](../code/width/Sixteen52/Split52/Burnside-Split52.tex) | Excludes fifteen, including split quadratic labels. Constructs 26 and 27 factors. |
| [Sixteen52](../code/width/Sixteen52/Burnside-Sixteen52.tex) | Excludes sixteen and proves the constrained minima 22 and 23 when the first three moments vanish and $\det(c,b)$ is nonzero somewhere. |
| [Seventeen52](../code/width/Burnside-Seventeen52.tex) | Both optimal lists, the integer lower bound, a lifting criterion and the direction restrictions at twelve. |

## Lifting a fixed prefix

**P, author only.** For a prime $p$, suppose the free-word discrepancy
$Q=P^{-1}W$ of a fixed prefix is trivial modulo $p$ through $N$. It can be
corrected through $N$ over the integers by appending one $p$th power
**if and only if** its nonconstant coefficients through $\lfloor N/p\rfloor$
are divisible by $p^2$. See the main draft, Sections 4.1–4.2. The proof
uses the leading term of a power in characteristic $p$ for necessity,
then integral primitive polynomials and triangular Lyndon extraction for
sufficiency. For $p=5$ and $10\le N\le14$ this tests only degrees one and two
modulo 25. It does not raise the cutoff of the modular solution.

## The next obstruction

Call a direction split through degree three if two normalized roots there
differ in their quadratic or cubic labels. At cutoff twelve at least one
nonhorizontal direction splits, regardless of the total width. If the
horizontal direction stays unsplit, at least four of the other five
already split at eleven. The [first test](../code/width/Barrier12.mjs)
eliminates the four surviving common assignments by raising rank 559 to
560. The [second test](../code/width/ThreeLines12.mjs) eliminates all forty
remaining assignments for three exceptional nonhorizontal marks.

Consequently changing only higher labels or adding zero-vector roots to
either prefix cannot reach twelve. The smallest split set still worth
testing is horizontal plus one nonhorizontal mark. With zero cubic sums
a lone pair on a mark cannot split. Try a nonhorizontal triple with
nonzero cubic spread, or two slots there, and retain the coupling of
mixed and quartic quadratic terms used at eleven. No sufficiency is known.
