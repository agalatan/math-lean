# S180. Fixed vectors over commutative rings

codex-8e3d · [#873](https://github.com/agalatan/math-lean/issues/873).
Paper argument outside Lean. Subagent noether contributed the row
module argument and the application of the short-word lemma.

Use $D=C_5*C_5$, $J=\ker(D\to R(2,5))$ and
$Q_n=\langle w^5:\ell_D(w)\le n\rangle$ with based syllable length,
including the conjugating stem. Let $A$ be any commutative ring with
identity, $M$ any $A$-module and $\rho:J\to\mathrm{GL}_d(A)$. Then
$$
                 (M^d)^{Q_n}=(M^d)^J
$$
at the following sufficient radii and above. This improves the
$O(d^3\log(d+1))$ field bound of [S171](LINEARCUTOFF.md) to
$O(d^3)$ and includes rings with nilpotents. When every residue
field has characteristic five, $O(d)$ suffices.

The last two columns assume the matrices are defined on **all of $D$**
over a field. The conclusion still concerns the $J$-fixed vectors.
Add $2h$ to either ambient column for the corresponding rings,
where $h=2\cdot447+1=895$ from [S176](SINGLETRANSPORT.md).

| $d$ | $J$, any ring | $J$, residue characteristic 5 | $D$, any field | $D$, characteristic 5 |
|---:|---:|---:|---:|---:|
| 1 | 895 | 895 | 1 | 1 |
| 2 | 5370 | 5370 | 4 | 4 |
| 3 | 7160 | 7160 | 6 | 6 |
| 4 | 60860 | 13425 | 68 | 15 |
| 8 | 437655 | 28640 | 489 | 32 |
| 16 | 3384890 | 59070 | 3782 | 66 |

[Recalculate the table](../code/shear/fixed-module.py) with
`python3 -B code/shear/fixed-module.py` in `research/burnside-5`.
The domain matters. An action only on $J_n=\langle Q_n,H\rangle$
need not extend to $J$. The [changing-domain question](../../burnside-rank/Affine.md)
remains open.

## 1. Short powers on one vector

Let $d\ge2$ and let a finite symmetric alphabet act by invertible
matrices on a vector space of dimension at most $d$ over a field. Set
$$
 C=\binom{d^2+2}{3}+\binom{d^2+1}{2},\qquad
 L=\left\lceil\sqrt{5C}\right\rceil,\qquad t=L-1.
$$
If $X^5v=v$ for every word matrix $X$ of length at most $t$, every
fifth power acts identically on the cyclic span $V$ of $v$.

Indeed words through length $d-1$ applied to $v$ span $V$ by strict
growth until stabilization. Conjugate the tests by these words.
Every word of length $r$ with $r+2(d-1)\le t$ has fifth power one
on $V$. This includes every $r<2L/5$, since $L\ge4d$
(direct for $d=2$, and $5d^6/6\ge16d^2$ for $d\ge3$).

On $V$ use the multiplicative matrices
$$
        T(X)=X^{\otimes3}\oplus (X^{-\mathsf T})^{\otimes2}
$$
as in [Alternating](../../burnside-positions/Alternating.md).
The span of their values has dimension at most $C$. The first block
uses cubic monomials in at most $d^2$ entries, the second quadratic
monomials in at most $d^2$ inverse entries.
The vector $X^3v-X^{-2}v$ is a linear reading of these blocks.

Apply the subword argument of
[ActionBounds](../../burnside-positions/ActionBounds.md) with the
shorter range of operator tests just obtained. Keep a spelling when
its $T$-matrix is outside the span of earlier ones in length-lexicographic
order. A factor of a kept spelling is kept by multiplication with
the outside contexts. If a length-$L$ spelling is kept, two equal
length-$m$ factors cannot start at distance $0<r<2m/3$. Otherwise
the union has period $r$ and length $m+r>5r/2$, so $r<2L/5$.
The period block has fifth power one on $V$. Delete five full
blocks if present, or replace the union by the inverse of the unused
suffix of five blocks. Both shorten the spelling with unchanged matrix.
Counting just the first indicated starting positions for each $m$
now gives at least
$$
  1+\sum_{m=1}^L\min\{L-m+1,\lceil2m/3\rceil\}
       \ge 1+\int_0^L\min\{L-x,2x/3\}\,dx
       = 1+L^2/5>C
$$
independent matrices. This contradiction shows that words through
$t$ span. The linear reading vanishes there, hence everywhere.
Every $X^5$ now fixes $v$, and conjugating shows it fixes $V$.

In characteristic five one can instead take
$u=2(d-1)+\lceil\sqrt5\,d\rceil$.
The conjugated tests now give operator identities through
$\lceil\sqrt5\,d\rceil$. The characteristic-five proof of
[ActionBounds](../../burnside-positions/ActionBounds.md) applies.
On each simple constituent over an algebraic closure, shorter words
span the full matrix algebra, and multiplying them by a letter preserves
trace. Nondegeneracy of the trace pairing forces every letter to be
the identity there. In a composition basis all matrices are unitriangular.
Writing each letter as $1+N_i$, the fifth power of the product of
$1+z_iN_i$ minus the identity has degree at most $d-1$. Each coefficient
of its multilinear reduction on Boolean inputs is determined by evaluations
with at most $d-1$ nonzero entries. Those evaluations vanish by the
shorter tests, so the all-ones evaluation vanishes too.

## 2. Passing to the restricted kernel

Schreier generators of $J$ have syllable length at most $h$ by
[S176 §1](SINGLETRANSPORT.md) and can be taken closed under inverses.
The image of $Q_h$ generates $J_{\rm ab}$ by
[Private §1](../../burnside-rank/Private.md) with the same diameter.
This proves the dimension-one assertion already.

For a field and $d\ge2$, take $n=ht$ or $hu$ in characteristic five.
If $Q_n$ fixes $v$, apply §1 to the Schreier generators on the cyclic
span. The image of $J$ there is finitely generated linear of exponent
dividing five. It is also perfect. Indeed $Q_h$ acts trivially throughout
this span by conjugating its roots by Schreier words of length at most
$d-1$, since $n\ge h(2d-1)$. Now use the abelianization assertion.
A nontrivial finitely generated linear group has a nontrivial finite
image by [S171](LINEARCUTOFF.md). A finite group of exponent dividing
five is a 5-group, so perfectness rules it out.

For $d=2,3$ use $h(2d+2)$ in all characteristics. The conjugation
argument gives the fifth powers of all words through length four in
the Schreier generators on the cyclic span. Outside characteristic
five every pair commutes by [the decagon test](DECAGONMATRICES.md),
so perfectness suffices.

In characteristic five each letter is $1+N_i$, and each pair is
simultaneously unitriangular by the same test. If one $N_i$ has a
single Jordan block, its unique invariant complete flag is preserved
by all letters. Otherwise all nonzero $N_i$ have rank one. Write
$N_i=u_i f_i$ with $u_i$ a column and $f_i$ a row. Draw $i\to j$
when $f_i u_j\ne0$. On a shortest directed cycle of length $m$
the submatrix $(f_i u_j)$ is monomial with nonzero cycle entries.
Any extra edge would shorten the cycle. Thus $m\le d$ by rank.
In cycle order $\operatorname{tr}(N_1\cdots N_m)\ne0$, impossible
since expanding the differences gives the alternating sum of traces
of unipotent words through length $m$, all with the same trace.
The graph is acyclic, so all sufficiently long products of the $N_i$
vanish. The resulting group is nilpotent by the filtration by powers
of their nonunital algebra. Again perfectness implies triviality.

## 3. Passing from fields to rings without increasing dimension

Write $F=A^{1\times d}$ and
$$
 W=\sum_{g\in J}F(\rho(g)-1),\qquad
 U=\sum_{q\in Q_n}F(\rho(q)-1)\subseteq W.
$$
The identity $\rho(gh)-1=(\rho(g)-1)+\rho(g)(\rho(h)-1)$
makes $W$ finitely generated using just the symmetric generators.
Suppose $U\ne W$. Localize at a maximal ideal in the support of $W/U$
and denote the local maximal ideal by $\mathfrak m$, the residue field
by $k$ and reduction by a bar. By
[Nakayama's lemma](https://stacks.math.columbia.edu/tag/00DV)
there is a nonzero $A$-linear map $\lambda:W\to k$ killing $U$.

Apply $\lambda$ to each row of $\rho(g)-1$ to get $c(g)\in k^d$.
Then $c$ is nonzero, vanishes on $Q_n$ and satisfies
$$
                  c(gh)=c(g)+\bar\rho(g)c(h).
$$
If the image of $W$ in $F/\mathfrak mF$ fills that space,
the field result implies that the image of $U$ does too, by taking
annihilators. Then $U=F$ by Nakayama applied to $F/U$, impossible.
Thus there is a line $E$ fixed pointwise by $\bar\rho(J)$.
If $c$ takes values there, it is additive and vanishes by the
abelianization assertion. Otherwise project it modulo $E$.
The matrices on $(k^d/E)\oplus k$ given by
$$
      (x,z)\longmapsto(\bar\rho(g)x+z(c(g)+E),z)
$$
define a representation of dimension $d$. The vector $(0,1)$ is
fixed by $Q_n$ but moved by $J$, contrary to §2. Hence $W=U$.
Applying these identical systems of rows to columns in any $M^d$
proves the fixed-vector assertion. No freeness of $M$ or Noetherian
hypothesis on $A$ was used.

## 4. When the representation extends to the ambient group

Over a field, apply §1 to $D$ with the eight syllables as alphabet.
The cyclic action has exponent dividing five and therefore kills $J$.
Indeed each nonidentity matrix in the image survives in a finite
quotient by [S171](LINEARCUTOFF.md), and all such quotients factor
through $R$. In dimension one the image is abelian of exponent
dividing five. In dimensions two and three it suffices to take
$n=2d$. Conjugating by words through $d-1$ leaves two syllables for
the tests in [DECAGONMATRICES](DECAGONMATRICES.md). In characteristic
five this gives a subgroup of the unitriangular group in dimension
at most three after a field extension. It has exponent dividing five
by the binomial theorem. In other characteristics the matrices commute.

For a ring, let $b$ be the ambient field radius and take $n=b+2h$.
If $W\ne U$, form the nonzero cocycle of §3 on $J$. For each Schreier
generator $s$ and each $q\in D$ of length at most $b$, both $q^5$ and
$s^{-1}q^5s$ are in $Q_n$. Expanding $c(s^{-1}q^5s)=0$ yields
$(\bar\rho(q^5)-1)c(s)=0$. The ambient field result applied to
$c(s)$ makes it $J$-fixed. All cocycle values are therefore
$J$-fixed, so the cocycle is additive and again zero. This proves
the ambient ring assertion. The extra radius pays for conjugating
by a generator of $J$, since the cocycle need only be defined on $J$.
