# S164. Abelian quotients left by short fifth powers

codex-8e3d · [Task #748](https://github.com/agalatan/math-lean/issues/748)
· Paper argument with a [small replay](../code/shear/pentagon-abelian.py)
and the cited research inputs, outside Lean. The p748_affine subagent
found the computation in §1 and the application of the degree bound.

Let $F=F(a,b)$, $R=R(2,5)$ and $N=\ker(F\to R)$. For the normal closure
$S$ of a list of fifth powers in $F$, write
$$
                   C=N/(S[N,N]).
$$
Use the marked HWW input and [ShortBasis](../../burnside-star/moments/ShortBasis.md).
We consider lists spanning $N/[F,N]N^5$. Then $C$ is a finite abelian
group of order prime to five. Indeed $N$ has finite index in $F$,
so $C$ is finitely generated. The coinvariants of $C/5C$ under $R$
vanish, so nilpotence of the augmentation ideal gives $C/5C=0$.

## 1. The selected 33 roots

For the specific list in [ShortBasis.mjs](../../burnside-star/moments/ShortBasis.mjs),
**the coinvariants $C_{R'}$ have order exactly eleven**.
This only computes the quotient on which the action factors through
$R_{\rm ab}$. The six-point action is a separate, nonabelian test.

Work over $D=\mathbb Z[1/5]$, which leaves $C$ unchanged.
Take $R'$-coinvariants of the Cayley graph chain sequence
$$
     0\longrightarrow N_{\rm ab}\otimes D
     \longrightarrow D[R]^2\longrightarrow D[R]
     \longrightarrow D\longrightarrow0 .
$$
Averaging makes this exact. It gives the corresponding chain sequence
on $R_{\rm ab}=C_5^2$. The group ring there splits as $D$ and six
copies of $\mathcal O=D[\zeta]$ for a primitive fifth root $\zeta$.
Indeed evaluate on the trivial character and one per projective line
of nonzero character exponents. Fourier inversion on all characters
has denominator 25, and summing the four conjugate contributions on
each line gives coefficients in $D$.

The two generator laws kill both slots in the trivial component.
On a nontrivial character the cycle module has rank one over
$\mathcal O$, since at least one of the two boundary entries is a
unit. On the axes a generator fifth kills that rank-one component.
For the remaining four choices normalize the character to
$(\zeta,\zeta^t)$, $1\le t\le4$. The $b$-edge coordinate is an
isomorphism because $\zeta-1$ is a unit. Read the word from left
to right with the right affine action
$$
           a(x)=\zeta x,\qquad b(x)=\zeta^t x+1.
$$
For a loop this translation is the $b$-edge coordinate with the
character inverted, multiplied by $\zeta^{-t}$. A positive edge at
prefix character $p$ contributes $p^{-1}\zeta^{-t}$ by the suffix
product, and a negative edge contributes $-p^{-1}$. These changes
do not affect ideal indices. Thus a fifth inserts zero for a root of
nontrivial multiplier and five times its translation otherwise.
All translates generate exactly the ideal of those entries.

Number the roots from one. The checker reads the list directly and
computes norms by the four-by-four integral multiplication determinant.

| $t$ | Root number | Root | Translation | Norm |
|---|---:|---|---|---:|
| 1 | 14 | AAbbAb | $2+\zeta$ | 11 |
| 1 | 28 | AAbABAB | $\zeta-\zeta^2-\zeta^4$ | 11 |
| 2 | 7 | AABaB | $-\zeta^2-\zeta^3$ | 1 |
| 3 | 5 | AAbab | $1+\zeta^4$ | 1 |
| 4 | 18 | ABaBAb | $1-\zeta-\zeta^4$ | 1 |

The first two rows are exhaustive for $t=1$. Both translations
vanish at $\zeta=9$ modulo eleven, so their two principal ideals
equal the same ideal of index eleven. The last three rows are unit
witnesses. This proves the assertion. Run
`python3 -B research/burnside-5/code/shear/pentagon-abelian.py`.

## 2. Every short root at once

Now let $S=S_{\le L}$ use **all** roots of signed cyclic length
at most $L$, with $L\ge7$. The span hypothesis holds by
[S162](J2CUTOFF.md). Write $G=F/S$. The following are equivalent.

1. $C=0$.
2. Every solvable image of $G$ factors through the marked projection to $R$.
3. Every finite solvable image of $G$ is a 5-group.

Indeed $N/S$ is perfect in case 1, so it dies in every solvable
image. This gives 2 and then 3. If $C\ne0$, the group
$F/(S[N,N])$ is itself a finite solvable extension of $R$ by $C$
and is not a 5-group.

**Size restriction.** [S168](DEGREE125.md) strengthens the factor 125
below to 625 by eliminating degree 125 in every remaining class.
Using [Monomial](../../burnside-star/rank/Monomial.md),
for every prime $\ell\ne5$ the valuation $v_\ell(|C|)$ is divisible by
$125\operatorname{ord}_5(\ell)$. In particular $|C|$ is a perfect
125th power, and if nontrivial it is at least $11^{125}$.

For the proof take any simple summand $V$ of $C/\ell C$ over
$\mathbb F_\ell[R]$. Semisimplicity gives a projection onto it.
Quotient the extension above by the kernel on $C$. The resulting
extension by $V$ splits by coprime order, for instance by the
[averaging formula](../../burnside-star/rank/DerivedFive.md#6-a-size-bound-for-finite-solvable-images-outside-the-5-groups).
Divide out the kernel of the linear action inside the complement
to obtain a surjection
$$
             G\twoheadrightarrow V\rtimes Q,\qquad Q\text{ a quotient of }R .
$$
Conversely such a surjection with $V\ne0$ forces $C\ne0$.
The image of $N$ lies in $V$ since the linear quotient has exponent
five. It is nontrivial since otherwise the entire image would
factor through $R$, and it is all of $V$ by irreducibility.

Over an algebraic closure, each irreducible constituent $U$ receives
a nonzero translation on projecting $V$, since $V$ spans the scalar
extension. This conclusion requires no surjection onto the additive
group of an algebraically closed field. The argument in Monomial
excludes degree 25, and DerivedFive excludes all smaller degrees.
Every degree is a power of five. Each Frobenius orbit of constituents
has size divisible by $\operatorname{ord}_5(\ell)$, by the primitive
fifth-root scalar of a central element in the linear image on $U$.
Multiplicities are constant on the orbit. Thus the stated divisibility
holds for $\dim V$ and for the dimension of every quotient of
$C/\ell C$. Multiplication by $\ell^j$ maps that module onto
$\ell^j C/\ell^{j+1} C$. Summing the dimensions gives the valuation.
Finally $\ell^{\operatorname{ord}_5(\ell)}$ is a prime power greater
than one congruent to one modulo five, hence at least eleven.

**Where to test.** By [S165](CLASS6.md), with the class-five input of
[BF38 §§2.1–2.2](../../burnside-frontier/notes/INFINITE_ORDER_J2_AND_CLASS6_COHOMOLOGY_FRONTIER.md),
the linear quotient $Q$ must have class at least seven. Indeed the
surjection gives an affine cocycle that is not a coboundary since
it takes nonzero values on the kernel of the linear action.
Inflate to $G_5$ and apply the all-prime exclusion through class
six. Also $Q/\gamma_6(Q)$ is nonmetabelian of order at
least $5^8$ by BF38 §2.1, so $|Q|\ge5^{10}$.

These are restrictions on the full short presentation. They decide
neither perfection at seven nor the value of $J_2$ in $B(2,5)$.
