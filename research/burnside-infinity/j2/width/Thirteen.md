# J₂ requires at least thirteen fifth powers

Let F be free on a,b. Capital letters denote inverses. The word here is

    aabABABaBBabAbABababABBABaBabAABabbabAbbAB

**Claim.** If this word is a product of fifth powers in F, the product has at least 13 factors. In fact agreement of the ordinary integral Magnus expansions through degree nine already implies this. Conjugated fifth powers and negative fifth powers are included, since both can be absorbed into the root. This is a necessary condition. Existence of an expression remains open.

The proof uses the divided logarithm from the [joint width notes](https://github.com/agalatan/math-lean/blob/626fc4e273c2fae1bd304abcac7f9d7a57480da5/research/burnside-joint/notes/WIDTH52.md) for a different word. The degree-nine calculation here is specific to J₂. Run `python3 Lower.py` with assertions enabled to reproduce the exact finite checks. No external files or libraries are needed. This is a mathematical proof with a computational check, outside Lean.

## Coordinates

Use noncommuting X,Y over the 5-local integers, with all degrees above nine discarded. Substitute P(X), P(Y), where P is the exponential through degree four. Inverse letters use the actual truncated inverse. This substitution follows from the ordinary Magnus substitution by replacing X and Y with P(X)−1 and P(Y)−1. It therefore preserves equality through the cutoff.

For a root r whose image is 1+U, write

    S = U − U²/2 + U³/3 − U⁴/4.

Modulo five, (1+U)⁵ = 1 + S⁵ through degree nine. Indeed the four powers of U commute, and the first omitted contribution to S⁵ has degree ten. Products of fifth powers consequently add their nonconstant parts through degree nine. A root with zero abelianization modulo five makes no contribution at this precision.

Let C = [X,Y], D = [X,C], E = [Y,C], F = [X,D], H = [X,E], J = [Y,E], using algebra brackets ST−TS. Through degree four the logarithm S is a Lie polynomial, since P agrees with exp there and the Baker–Campbell–Hausdorff expansion through four has denominators prime to five. The displayed brackets span the respective degrees by antisymmetry and Jacobi. For a root with nonzero abelianization modulo five write its linear term as λL, where λ is nonzero and L is X+iY for i=0,1,2,3,4 or Y for i=5. Through degree five its reduced S has the form

    λ (L + cC + dD + eE + fF + hH + jJ + W).

Here W is allowed to be any degree-five tensor. Terms above degree five cannot enter S⁵ through degree nine.

## Moments and linear equations

For each label monomial such as c²d, its moment on one line is the sum of λc²d over roots on that line. This uses λ⁵=λ. In the program the tag CCD denotes c²d. The corresponding column is the sum of all distinct placements of C,C,D,L,L in a product of five slots. Each degree gives a linear equation for the moments, with the corresponding homogeneous component of J₂ on the right. The tag lists are

| Degree | Tags |
|---|---|
| 5 | empty tag, giving the weight sum |
| 6 | C |
| 7 | D, E, CC |
| 8 | F, H, J, CD, CE, CCC |
| 9 | the 32 individual terms of W, CF, CH, CJ, DD, DE, EE, CCD, CCE, CCCC |

All entries are computed from the literal word and brackets in the program. Gaussian elimination uses the smallest monomial as pivot. The routine solve appends a different bookkeeping coordinate to each column, ordered after all ordinary monomials. Each dependence gives a kernel vector. Reducing the right side gives one particular solution when consistent. Projections onto individual tags are computed from this solution and kernel. The projections are subsequently allowed to vary independently, which enlarges the candidate set and is safe for exclusion.

The six degree-five columns are independent and the right side vanishes. Thus each occupied direction uses at least two nonzero weights summing to zero. All fifteen choices of only four directions fail the degree-seven span test. Covering a smaller support by a four-element set also excludes every smaller support.

## Extra integral constraint

If there are no zero-vector roots, the moments C,D,E summed across the occupied directions must each equal 2. Indeed, through degree three each fifth power minus 1 is divisible by 5. Dividing by 5 and reducing modulo 5 gives U+2U²+2U³, the logarithm in those degrees. Products add after this operation. The same calculation on J₂ gives 2C+2D+2E, as checked by exact rational arithmetic in integral(). Zero-vector roots could contribute to this divided constraint, so it is only imposed in their absence.

For five occupied directions without zero-vector roots, each of the six possible supports is excluded already. Omitting Y forces the C sum to be 0. Omitting any other line forces the D sum to be 3. Both disagree with 2.

## The remaining cases at length at most twelve

* With five occupied directions and at least one zero-vector root, at most eleven nonzero-vector roots remain.
* With six occupied directions there must be exactly twelve roots, all nonzero-vector, so the integral constraint applies.

In both cases it suffices to allow two roots on each occupied line and at most one extra nonzero-vector root overall. The code even permits one extra in the second case. Enumerate the multisets of two or three pairs (c,λ) with nonzero weights summing to zero. Record the three moments C,CC,CCC and the distinct c values. Filter by the projections for the three moments and the length budget. The program checks that each retained line has at most two distinct c values.

For every surviving assignment enumerate the projected moments D,E,CD,CE. If all c values on a line are r, require CD=rD and CE=rE in moment notation. Otherwise both c values remain available. Let r,s be the smallest and largest labels of a line, allowing r=s. Since c²=(r+s)c−rs at all the retained labels, the missing degree-nine moments are forced on that line by

    CCD  = (r+s)CD  − rs D
    CCE  = (r+s)CE  − rs E
    CCCC = (r+s)CCC − rs CC.

Subtract their columns, then test whether the residue belongs to the span of every remaining degree-nine column. Those columns are allowed completely arbitrary coefficients. Even with this relaxation the check fails in every case. The five finite omissions each give 30 candidates before this last check, the omission of Y gives none, and the six-line integral case gives 35. This excludes every product of twelve or fewer fifth powers.
