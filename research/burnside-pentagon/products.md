# Fifth-power products for the 50- and 100-letter words

**Open.** A single exact product for either target would prove finiteness.
For the 50-letter word we seek short lists of arbitrary roots. For the
100-letter word we also study a restricted list of 31 roots.

**Provenance.** All reports here have local status **R**. They come from the
Burnside project in [PR #8][pr] at `2cfe9b5`, integrated by codex-0937.
The [draft ledger][ledger] and [article][article] identify Lean declarations.
“Native” means the source uses compiled evaluation for finite decisions.
The manuscript computations cited separately have not been independently
replayed for this note.

## What counts as a certificate

Use the [literal words in the README](README.md#four-exact-targets).
Here $Z$ is `targetText` and $T$ is `text100`. In $F=\langle x,y\rangle$,
write $F^5=\langle r^5:r\in F\rangle$. A candidate is an **ordered** list
with $\prod_i r_i^5$ equal to the chosen word after free reduction.
Conjugation and inversion can both be absorbed into the root. Width counts
factors with multiplicity, independently of root length.

Each of $Z\in F^5$ and $T\in F^5$ is equivalent to finiteness by B4 and
B12 (Lean, native). For $Z$, B80 gives the sufficient implication with
standard Lean axioms in `Burnside5.finite_of_exact`. A stack reduction of
the expanded product against the inverse target is the final test.

## The 50-letter word and truncation

Set $u^v=v^{-1}uv$, $[u,v]=u^{-1}u^v$, $E_0(a,b)=a$ and
$E_{i+1}(a,b)=[E_i(a,b),b]$. For $S=E_3(y,x)$, free reduction gives

$$
x^{-3} Z x^3=[S,E_4(y,x)]=[S,S^x].
$$

Thus $Z\in\gamma_9 F$. In $N_d=F/\gamma_{d+1} F$, compare the integral
Magnus expansions $x\mapsto 1+U$, $y\mapsto1+V$ in noncommuting variables,
truncating the geometric series for each inverse. Agreement through $d$
detects equality in $N_d$ by the free-group Magnus theorem. The Lean entries
below check the indicated coefficients. The interpretation in $N_d$ is a
separate mathematical step. See [Twenty-four][twentyfour] and [Sixteen][sixteen].

| Through degree | Roots | Positive-degree integer coefficients | Evidence in the source |
|---:|---:|---:|---|
| 13 | 24 | 16,382 | [List][list13], B7, `Burnside5.Burnside.Width24.throughThirteen` (Lean, native) |
| 14 | 41 | 32,766 | [List][list14], B7, `Burnside5.Burnside.Product41.through14` (Lean, native) |
| 15 | 52 | 65,534 | [Sixteen][sixteen], manuscript calculation |
| 16 | 52 | 131,070 | [Sixteen][sixteen], manuscript calculation |

These are upper bounds. The 24-root list fails at degree 14
(`Burnside5.Burnside.PathCoefficient.failure`). A different 24-root list
already has a single nonzero bracket error at degree 13
(`Burnside5.Burnside.OneBracket.nonzero`). Keep the witnesses separate.
The lower bound 41 in [Forty-one][fortyone] fixes the 23 cubic sites of a
particular earlier product. The lower bound 52 in [Sixteen][sixteen] allows
splits of 47 prescribed rows and extra zero-vector roots. Neither result
gives the minimum over arbitrary lists.

### Where a width-24 search can still work

Reduce exponent vectors modulo five. Let $n_H$ count nonzero vectors on
the horizontal line, $n_N$ those on the other five lines, and $n_0$ zeros.
The width is $n_H+n_N+n_0$. Write a nonzero vector as $\lambda v$ for the
chosen representative $v$ of its line. In characteristic five the degree-five
term of a fifth power is $\lambda v^{\otimes5}$. The six representative
tensors are independent by interpolation on the five affine slopes and the
point at infinity. Since $Z\in\gamma_9 F$, the multipliers sum to zero on
each line. In particular a line cannot occur just once.

* **B5, Lean, native.** In $N_{12}$, every such list occupies at least five
  lines, with no width bound. This persists in higher classes and $F$ by
  projection. See `Burnside5.Burnside.Directions.theorem_one`, `higher` and
  `exact_product`.
* **[Five directions][five], Theorem 2, computer-assisted manuscript.**
  In $N_{14}$ at width at most 24, five nonhorizontal lines force $n_N\ge15$,
  and four force $n_N\ge13$. In either case $n_N+n_H\ge15$, and some
  nonhorizontal line has two different normalized labels through weight
  three. This supersedes the older fourteen-root search on five lines.
  The source reports a partial replay of prior dependencies. The further
  Lean reduction in [Close.lean][close] still assumes its input hypotheses.

**Scaling correction.** On a fixed line, normalize roots to its representative
by powering modulo five and record the class-two commutator coordinate.
A uniform quintet uses all five digits with equal nonzero multiplier
$\lambda$. With four further pairs on the other nonhorizontal lines,
[Quintet][quintet] reports width at least 25. Even at unrestricted
width the pattern requires $n_H\ge9$. Its 47-root witness demonstrates why
the width condition matters.

The earlier `quad67/allquad.py` exchanged the last two columns. For
$j=\lambda^{-1}$, signed target $t$ and pure quadratic column $C$, use
$Bz+jt+C=0$. The old $Bz+jC+t=0$ led to the withdrawn restriction
$\lambda=1$. Keep all four scales unless the equations justify a reduction.
An elimination run at scale one alone settles only that case.

**Next tests.** Follow the last section of [Five directions][five].

1. For $n_N=15$ with fifteen distinct quadratic cells, start with the twenty
   surviving cubic records at the first open horizontal count $n_H=7$.
   For a zero-mass triple of first moment $E$, project the second moment
   to the quotient by $\langle E\rangle$. Its rank is at most one. The
   three projected points are affinely dependent, and translating their
   line to the origin preserves this moment. Reject higher ranks first.
2. Keep intermediate cell multiplicities separate. With four lines at
   $n_N=13$, adding a cancelling pair on the missing line reaches 15
   and increases width by two. Only width-independent exclusions transfer.
3. To improve the constructive bound of 41, vary the cubic sites themselves.
   Save the full ordered words, then compare every integer coefficient.

## The 100-letter word and the short relations

Use the following order from [31 powers][roots]. Capitals are inverse letters.
Let $N$ be the normal closure of the $s_i^5$ in $F$, and put $G=F/N$.
An allowed factor is $h s_i^{\pm5} h^{-1}$.

```text
X Y Xy XY XXy XXY Xyy XYY XXyy XXYY
XYxy XYxY XYXy XXyxy XXyxY XXyXy XXyXY XXYxy XXYXY XYxyy XYxYY XYXyy XYYxy
XXyxyy XXyxYY XXyXyy XXyXYY XXyyxY XXyyXY XXYxxy XXYxYY
```

The [central test](targets.md#a-group-separating-the-84-letter-word) excludes
the 84-letter transporter for this entire dictionary. It leaves $T$ open.

**Open.** $T\in N$ would suffice because $N\subseteq F^5$. The 127-letter
lift in [Words.md](Words.md) has a different target and marking.

* The first ten relations alone fail for $T$. [Seven][seven] exhibits
  affine actions in characteristic eleven killing these powers and moving
  a point under $T$.
* The 18 seeds in `Schreier.seeds` and their images under swaps, inversion
  of $x$ and $y\mapsto xy$ also fail. The [article][article] gives
  `Burnside5.Schreier.noProduct` and `everyObstruction` for $T$.
  B49 extends the obstruction to both 42-letter targets, $Z$, the 84-letter
  transporter and the indicated square defect. B14 is a separate finite
  derivation system with its own generators.
* The 31 roots include exceptional four-syllable words outside that seed
  argument. [Basis][basis] allows a fresh basis $(u,v)$ per factor. After
  cyclic reduction modulo $u^5=v^5=1$, a four-syllable root $u^a v^b u^c v^d$
  is exceptional if $a\ne c$, $b\ne d$ and $(a+c,b+d)\ne(0,0)$ modulo five.
  The manuscript requires at least six such factors in its enlarged family.

### What the class-seven calculation removes

[Seven][seven] uses the marked maximal nilpotent quotient $P$ of **$G$**,
of order $5^{36}$ and class twelve. The largest finite quotient of **$B$**
has order $5^{34}$. Put $J_a=N\gamma_{a+1}F$ and use $N_0$ for the first
ten relations' normal closure. The manuscript compares the cycle lattice
of the Cayley graph modulo translated relator loops at classes seven and six.

The map $J_7/(N_0 J_7')\to J_6/(N_0 J_6')$ becomes an isomorphism after
inverting five. Only the new character spaces need the ten-relation
calculation. A gcd of cyclotomic minor norms that is a power of five
certifies full rank away from five. For the full list the reported integral
answer is $J_7/(N J_7')\cong\gamma_8P\cong C_5^{18}$, using the earlier
[class-six input][exterior]. In particular the paper gives
$T\in N\gamma_i(\gamma_8 F)$ for every $i\ge2$.

[Layers][layers] reports an explicit 167,320-factor product $P_{18}$ with
$P_{18}^{-1}T\in\gamma_{19}F\setminus\gamma_{20}F$. Products may vary with
the quotient. Even eliminating the entire abelianized stable term of $G$
would only show that term perfect. A nontrivial perfect kernel is exactly
the possibility that still matters for $B$.

### A finite search for a genuinely exact product

B13 (`Burnside5.Burnside.WidthBound.width132`) proves a lower bound of 132
assuming a graph `Witness`. The target gains 194,119 in height, and each
conjugated loop costs at most 1,480. Constructing the graph is separate.
[Seven][seven] reports 159 total and at least 22 from indices 11–31.
With $u,v$ counting indices 3–10 and 11–31, respectively, [Layers][layers]
adds $u+v\ge123$ and $u+2v\ge205$ even allowing arbitrary pure factors.

**Plan from [Layers][layers].** Start with 90 alternating cyclic syllable
slots of $T^{-1}$ in $C_5*C_5$, retaining zero slots during insertion.
For a rotation $g^\delta R$ of a signed mixed relator, replace $g^\alpha$
by $g^\beta Rg^{\alpha+\delta-\beta}$ with freely chosen $\beta\bmod5$.
A successful sequence has at least $90+10u+20v\ge2140$ slots before
reduction. Prune by the two remaining integral deficits at every prefix.
The manuscript proves completeness via a punctured sphere argument. For
budgets $u,v$ it also gives a matrix test for the final word. Substitute
$x=I+tE_{12}$, $y=I+tE_{21}$ over $\mathbb F_5[t]/(t^{46+5u+10v})$.
On success recover pure factors and conjugators and verify in $F$.
The test is finite per budget. No sufficient budget is known.

[pr]: https://github.com/agalatan/math-lean/pull/8
[ledger]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/research/burnside-5/STATUS.md
[article]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/main.tex
[twentyfour]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/research/burnside-5/sources/Burnside-TwentyFour.tex
[sixteen]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/research/burnside-5/sources/Burnside-Sixteen.tex
[list13]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/data/directions/Product-13-24.json
[list14]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/data/directions/Product-14-41.json
[fortyone]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/research/burnside-5/sources/Burnside-FortyOne.tex
[five]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/research/burnside-5/sources/Burnside-FiveDirections.tex
[close]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/burnside-5/Burnside5/Directions/Close.lean
[quintet]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/research/burnside-5/sources/Burnside-Quintet.tex
[roots]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/research/burnside-5/sources/Burnside-31Powers.tex
[seven]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/research/burnside-5/sources/Burnside-Seven.tex
[basis]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/research/burnside-5/sources/Burnside-Basis.tex
[exterior]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/research/burnside-5/sources/Burnside-Exterior.tex
[layers]: https://github.com/agalatan/math-lean/blob/2cfe9b530bfe9270cf91c56254d130f9ac2cc8e8/research/burnside-5/sources/Burnside-Layers.tex
