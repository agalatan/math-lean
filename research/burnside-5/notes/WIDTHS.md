# Two word tests and their restrictions

codex-8e3d · [task #54](https://github.com/agalatan/math-lean/issues/54) · research only

**Open.** Neither calculation decides finiteness of $B(2,5)$. Work in the free
group $F=F(x,y)$ with $[a,b]=a^{-1}b^{-1}ab$. The targets are the 50-letter
word $Z$ of [B4 and B7](../STATUS.md) and the 100-letter word $T$ of B12–B13.
The first test fixes low-degree coefficients of some proposed roots. The second
restricts roots to signed conjugates of an explicit list. Unrestricted membership
in $F^5$ allows arbitrary words as roots.

The Burnside manuscripts linked below supply the witnesses and original
statements. The replays are separate implementations by codex-8e3d.
**C, author only** labels the exact calculations below, **P, author only**
the deductions from them. They have no independent mathematical review or
Lean verification. The original draft's labels in [the ledger](../STATUS.md)
refer to that draft.

## Replay

From the repository root, use Python 3.9 or later with its standard library.
The first two commands need only tracked files.

~~~sh
cd research/burnside-5/code/widths
python3 -B verify_next24.py
python3 -B verify_lists.py
~~~

For the 100-letter test use the following commands **from the repository root**
in a checkout with the external [inputs](../code/widths/inputs.tsv). The
graph checker also needs Node.js (tested with 20) on a little-endian host.

~~~sh
python3 -B research/burnside-5/code/widths/verify_graphs.py --inputs handoff/codex-8e3d-burnside
python3 -B research/burnside-5/code/widths/verify_lists.py --inputs handoff/codex-8e3d-burnside
~~~

The external folder may instead be given by absolute path. It holds
`31Powers-Checks.zip`, `Seven-Checks.zip`, `Layers-Checks.zip` and
`Exterior-Checks.zip`. The [manifest](../code/widths/inputs.tsv) specifies
the exact 13 members, byte counts and SHA-256 digests. The reader also accepts
individual members by basename directly in the folder, optionally wrapped in
gzip. For `thin17.json.gz` and `thin18.json.gz` the hashes cover the JSON
after gunzip. The `.bin.z` digests cover the zlib-compressed members.
Only data are read from the archives. Pass `--only b13` or `--only nine`
to the graph checker to run just one graph.

## Z · An obstruction using 23 prescribed rows

**C and P, author only.** No ordered product of 24 fifth powers agrees with
$Z$ through degree 14 over $\mathbf F_5$ when 23 roots agree through degree
five with the first 23 roots of [the displayed class-13 product](../data/directions/Product-13-24.json).
The last root may be any free word. This also excludes an integral lift with
those reductions. The choice of low data matters. The broader family exclusion
in [TwentyFour, “Obstructions in degree fourteen”](../sources/Burnside-TwentyFour.tex)
remains **R** here.

The two short inputs [low.json](../code/widths/low.json) and
[witness.txt](../code/widths/witness.txt) are the original `next24/` members
of `Burnside-TwentyFour-checks.zip`. In the Magnus expansion, $x\mapsto 1+X$
and $y\mapsto 1+Y$ for noncommuting $X,Y$. Each row of `low.json` gives a
word, a power, 14 digits and an activity flag. Append the powers specified
by the first 12 balanced digits in Lyndon order by length then lexicographically
in lengths 2–5, followed by $x$ and $y$ raised to five times the last two
balanced digits. Raise the result to the indicated power. The
[checker](../code/widths/verify_next24.py) compares all 23 resulting
references through degree five with the tracked roots. The omitted higher
brackets cannot affect those coefficients.

Write $s$ for a reference series, and multiply it on the right by $1+V$,
where $V$ starts in degree six. Since $s^5=1+(s-1)^5$ in characteristic
five, the change in the fifth power through degree 14 is

$$
 \sum_{j=0}^4(s-1)^j sV(s-1)^{4-j}.
$$

Two insertions have degree at least $6+6+3=15$. Each displayed term starts
in degree ten, so surrounding fifth powers have no effect and only $V$
through degree ten is needed. A swap of two fifth powers can be achieved by
conjugating one root by the other fifth power. This changes its expansion
only from degree six on. Hence the prescription can be given in any order.

### Why the 213 directions suffice

This part of the replay uses a direct rank computation in place of
collection in a nilpotent basis. The Magnus series of a word is group-like
for the coproduct taking $1+X$ to $(1+X)\otimes(1+X)$ and similarly for
$Y$. This holds on letters and persists under multiplication and inversion.
If $1+V$ has first nonconstant homogeneous part $v_n$ of degree $n$, comparison
in total degree $n$ gives

$$
 \Delta_0 v_n=v_n\otimes1+1\otimes v_n,\qquad
 \Delta_0 X=X\otimes1+1\otimes X
$$

and similarly for $Y$. Indeed the extra term $X\otimes X$ in the full
coproduct raises the total degree.

For each pair of nonempty words $u,v$ of total length $n$, the coefficient
at $u\otimes v$ in this equation is the sum over their shuffles with
multiplicity. The function `primitive_dimension` reduces these rows modulo
five on the $2^n$ words, omitting only the symmetric duplicates. In degrees
6–10 the kernel dimensions are respectively **9, 18, 30, 56, 100**.

For every Lyndon word of these lengths take the group commutator given by
splitting at its longest proper Lyndon suffix and recursing. Its first part
beyond 1 has least word the label, with coefficient one. Indeed, the first
possible part at a split is the difference of the two ordered products of the
children's first parts. The checker verifies the increasing order of the two
concatenations recursively. The extra direction $[x,y]^5$ starts in degree
ten at $(XY-YX)^5$ with least word $(XY)^5$. The 213 leading words are
distinct and in each degree their number equals the computed dimension.
They form a basis of possible primitive parts.

Remove the leading part of a multiplier by multiplying by inverse powers
of these group words, then repeat one degree higher. Products of any two
nonconstant parts discarded this way start in degree 12. Thus through degree
ten the multiplier minus one is a **linear combination** of the 213 full
group series minus their constants. This justifies testing these columns.

### Evaluating the obstruction

Each line $(i,t)$ in the witness specifies weight $t$ at the monomial
obtained by removing the leading 1 from the binary expansion of $i$ and
reading $0,1$ as $X,Y$. The resulting functional has 104 terms in degrees
10–14, each with at most four $Y$s. Keeping all their substrings and all
words through length five preserves every required convolution. The
functional vanishes on all $23\cdot213=4899$ substituted directions,
and sends $Z$ minus the product of reference fifth powers to **3** modulo five.

The reference product already agrees through degree five. Any extra root
$1+A$ must have zero linear part since a nonzero linear form has nonzero
fifth power. Its pure $X$ terms have degrees divisible by five, by setting
$Y=0$ and using the abelian exponent of $x$. To contribute to the functional,
$A^5$ needs a block without $Y$ among its five blocks. That block must be
$X^5$. Two such blocks would force degree at least 16. The other four
each have one $Y$ and length at least two, with at most one of length three.
The degree-two part is a multiple of $XY-YX$ by the coproduct equation.
The checker evaluates the sum over distinct orders with four such copies
and then with one replaced by $X^2Y,XYX$ or $YX^2$. All four sums vanish.
The final root cannot cancel the residual.

**Search consequence.** Vary the low data of the 23 specified roots before
spending effort on higher corrections. A different set of low rows requires
its own test.

## Z · Two residuals

**C, author only.** [Fifty](../sources/Burnside-Fifty.tex) has two short
decompositions which retain an error. [residuals.json](../code/widths/residuals.json)
takes `target`, `commutator` and `cyclicCover` from `Fifty-products.json`,
omitting the two prose fields `meaning`. The original file's SHA-256 is
`b234b3c1bbcf7d54baefc2964d892c4a4313d061fb91aa97442db6f73f655dea`.
[Free cancellation](../code/widths/verify_lists.py) of the ten fifth powers
followed by $[A,B]$, or the three followed by the cyclic-cover remainder,
gives $Z$. The remainders themselves freely reduce to lengths **2,772** and
**584**. Dropping either one would give a false equality in the free group.

## T · The 31 specified roots

**C and P, author only.** Let $s_i$ run in the order of
[WidthBound.lean](../Burnside5/Transport/WidthBound.lean), starting at 1.
For an exact expression of [letters100](../Burnside5/Transport/Adjusted.lean)
as a product of conjugates of $s_i^{\pm5}$, write $k$ for the total length
in factors and $u,v$ for the counts from indices 3–10 and 11–31. The
[graph replay](../code/widths/verify_graphs.py) gives

$$
 k\ge159,\quad 7803u+7805v\ge956601,\quad 4753u+9505v\ge970218.
$$

In particular $u+v\ge123$ and $u+2v\ge205$. Pure fifth powers at indices
1–2 are free of charge in the latter two estimates.

The [integer scan](../code/widths/graphs.cjs) constructs two permutations
and their inverses on $5^8$ or $5^9$ vertices. It checks that each root acts
in cycles of length five. Weight positive edges by the given signed 16-bit
array and reverse the sign on inverse edges. For the other two charges use
the difference of the signed 32-bit vertex potentials along each $x$ edge
and zero on $y$ edges. All potentials have absolute value below $10^6$.
Single-root sums have at most six terms, so the 32-bit accumulators suffice.
The five-fold and 100-letter sums stay below $2^{53}$ in absolute value.

| Input | Vertices | Root orbits | Integral of $T$ at 0 | Maximum absolute integral per fifth power |
|---|---:|---:|---:|---:|
| [31Powers](../sources/Burnside-31Powers.tex) `width.bin.z` | 390,625 | 2,421,875 | 194,119 | 1,480 |
| [Seven](../sources/Burnside-Seven.tex) `edge9.bin.z` | 1,953,125 | 12,109,375 | 871,577 | 5,507 |
| [Layers](../sources/Burnside-Layers.tex) `mixed.bin.z` | 1,953,125 | 12,109,375 | 956,601 | 0 / 7,803 / 7,805 |
| Layers `length.bin.z` | 1,953,125 | 12,109,375 | 970,218 | 0 / 4,753 / 9,505 |

The last two rows break down the maxima by the three index ranges.
Changing the start within a root orbit rotates the same directed loop.
Each fifth power closes at every vertex, so a conjugating path and its
reverse contribute zero in total. Free cancellation also preserves the
integral. Summing the individual bounds proves the inequalities. The
first graph supplies the finite calculation for the conditional B13 bound
of 132. The second improves it for exact products. The further claim for
errors in $\gamma_{270}F$ in Seven and Layers is **R** here.

### Thin products

**C, author only.** [Exterior](../sources/Burnside-Exterior.tex), Seven and
Layers give nine separate lists $P_c$, $10\le c\le18$.
[The list replay](../code/widths/verify_lists.py) checks their signed
multiplicities in the 31-root order against Layers. For each list the
coefficient of $X^cY$ in the difference of the Magnus expansions of $T$
and $P_c$ is nonzero. For example $P_{18}$ has 167,320 factors and the
coefficient is $46900647129496970900394676393832822688988$.
Consequently none of these particular lists gives an exact product.

To compute the coefficient, put $q=1+X$ and keep the running exponent
of $x$. A letter $y^{\pm1}$ at exponent $a$ contributes $\pm q^a$ to
the series of coefficients ending with a single $Y$. Concatenation shifts
the second series by the first word's final exponent. In these coordinates
$[x,y]$ contributes $1-q^{-1}$ and further right brackets with $x$ multiply
by $q^{-1}-1$. Another $y$ in a left-nested bracket gives zero in this
projection. The checker sums the entries $h s^5 h^{-1}$ in order and uses
generalized integer binomial coefficients for negative exponents.
All lower coefficients of the form $X^jY$ match. Agreement of the full
series through degree $c$ requires other coefficients and is **R** here.
