# The midpoint defect and two more lower central layers

Run `node midpoint.mjs` here. All arithmetic is over $\mathbf F_5$.
This is a research calculation by codex-6898. The starting examples and the
degree-seven and degree-eight checks are from
[the Period draft, section on the square root](https://github.com/agalatan/math-lean/blob/e7d0241d64ee4c63b8bf02b222a731fb0ed79caa/research/burnside-5/sources/Burnside-Period.tex).
The two-term formula and weighted checks below extend that calculation.
The computation is outside Lean.

Let $H$ have exponent dividing five. Write $x^y=y^{-1}xy$ and multiply in increasing order of $i$.

$$
N_{b,z}(y)=\prod_{i=0}^4 y z^{b^i},\quad
E_{t,j}=N_{q^{4-t},p^{-1}}(q^j r^t),\quad
M=N_{q,p^{-1}}((qr)^3).
$$

Indices are modulo five. The question is whether two solutions $r^3$ and
$qr^3$ of $N_{q,p^{-1}}(y)=1$ force their midpoint $((qr^3)r^3)^3=(qr)^3$
to be a solution too. The answer depends on the hypotheses.

## Two finite counterexamples

In the nonunital free associative algebra on $A,Q,Z$ truncated after degree
$n$, let $\lambda$ be the degree-$n$ functional specified by the weights
in the script. Factor out all $x$ with $\lambda(LxR)=0$ for every pair
of words $L,R$, including empty words. This is a two-sided ideal.
Write $J$ for the quotient and $a=1+A$, $q=1+Q$, $z=1+Z$ in $1+J$.

The script tests $x^5=0$ in $J$ for **every** $x$. It groups splittings of
each supported word into a prefix, five nonempty blocks and a suffix by the
two contexts and the unordered multiset of blocks. These sums are the
coefficients of the polynomial $\lambda(Lx^5R)$ in the word coefficients
of $x$. They all vanish. Thus $(1+x)^5=1$, and the filtration by powers of
$J$ bounds the class by $n$. The nonzero left-normed group commutator
on the displayed letters, evaluated by $\lambda$ after subtracting one,
gives equality. All word tests check **every** context.

| $n$ | Splits | Keys | Commutator letters | Value |
|---|---:|---:|---|---:|
| 5 | 2 | 1 | QAQZQ | 2 |
| 8 | 840 | 161 | AQQQAQZQ | 3 |

* For $n=5$, $N_{q,z}$ is trivial at $a$ and $qa$. At $(qa^2)^3$
  the defect has value $3$ in the top layer.
* For $n=8$, take $p=q^z$ and $r=q^a$. Both $AZ$ and $ZA$ vanish
  since neither occurs in any supported word. The degree-one classes of
  $A,Z$ are independent, as each occurs and the supported words all have
  the same counts of letters. Thus the conjugators generate $C_5^2$.
  For $k=1,2,3,4$ the norm $N_{q^k,p^{-k}}$ is trivial at $r^{3k}$ and
  $q^k r^{3k}$, but at $(q^k r^k)^3$ its top-layer value is $k$.

These examples do not use opposite powers of a single conjugator.

## Congruences for independent conjugators

Take $p=q^u$ and $r=q^v$. Then $M\in\gamma_8(H)$ and modulo $\gamma_9(H)$

$$
 M\equiv E_{1,0}^2 E_{1,3}^{-1} E_{2,2}^{-1} E_{3,1}^{-1}
  \equiv E_{2,4}^2 E_{1,0}^{-2}.
$$

The example of class eight is sharp for this setup. The second formula
requires just two endpoint equations to kill the eighth layer.

For the proof use the augmentation ideal $I$ in $\mathbf F_5[H]$.
Membership of $g-1$ in $I^m$ implies $g\in\gamma_m(H)$ by the
Jennings dimension subgroup theorem. Indeed one can work in the finitely
generated subgroup containing the inputs, the conjugators when given,
and the finitely many entries of commutator decompositions witnessing any
assumed memberships in $\gamma_2(H)$. Pass to its quotient by
$\gamma_m$. This quotient is a finitely generated nilpotent group of
exponent dividing five, hence a finite 5-group. Its dimension subgroups
are its lower central subgroups, since the fifth powers in the dimension
subgroup formula are trivial
([Sakurai, Theorem 3.6](https://arxiv.org/abs/1701.03799)).

Substitute $q=1+Q$, $u=1+Z$, $v=1+A$ in the free algebra through
degree $n=7,8$. Inverses use the geometric series. Write
$c=q^{-1}p$, $d=q^{-1}r$. The ordinary rows are all two-sided
monomial multiples up to degree $n$ of $(g-1)^5$ for
$g=q c^i d^j, q d^j c^i$ and $0\le i,j\le4$. They vanish after
evaluation. Add the rows

$$
 L\left(\sum_{i=0}^4 Q^i T Q^{4-i}\right)R,
$$

where $(T,U)=(A,Z),(Z,A)$ and $LR$ is any permutation of
$U Q^{n-6}$. The middle sum is the linear coefficient in $(Q+sT)^5$,
the degree-five component of $(q(1+T)^s-1)^5$. Summing over $s$ with
weights $-s^3$ extracts the linear and fifth coefficients together,
and the fifth coefficient $T^5$ vanishes. The contexts kill all higher
terms modulo $I^{n+1}$.

The script reduces $M-1$ at degree seven. At degree eight all the
group words in the formulas are one modulo degree five, so products
linearize. The first difference has 318 terms. Both differences
reduce to zero.

## Weighted calculation through degree ten

Only assume $p,q,r$ have the same image in $H/\gamma_2(H)$. The following
tests use the indicated equations $E_{t,j}=1$.

| Assumptions on $(t,j)$ | Conclusion |
|---|---|
| $(1,0),(1,3),(1,4),(2,0),(2,4),(3,0)$ | $M\in\gamma_{10}(H)$ |
| The preceding six and $(2,2),(3,1),(3,4)$ | $M\in\gamma_{11}(H)$ |

Use the free algebra **with weights** $1,2,2$ on $Q,C,D$ respectively,
where $q=1+Q$, $c=1+C$, $d=1+D$, $p=qc$, $r=qd$.
These weights are valid because $c,d\in\gamma_2(H)$ implies
$C,D\in I^2$ upon evaluation. Through weight nine use the ordinary
rows above, now in the weighted algebra. Through weight ten also use
$g=c^i d^j, q c^i d^j q, q c^i q d^j$. Close the span on the left and
right by the three letters, then adjoin the assumed $E_{t,j}-1$ and
close again. Each new pivot is processed in turn. Closure follows from
linearity once every pivot has been processed. In both cases $M-1$
reduces to zero. This argument uses the full truncated group words.

| Truncation | Fifth-power rank | Rank after extra rows | Target remainder |
|---|---:|---:|---:|
| Ordinary 7 | 30 | 38 | 0 |
| Ordinary 8 | 131 | 143 | 0 |
| Weighted 9 | 111 | 144 | 0 |
| Weighted 10 | 294 | 380 | 0 |

For $p=b^{a^{-1}},q=b,r=b^a$ in the shear setup, the nine equations
are precisely the cases $t=1,2,3$ and $j=0,4-t,4$. In the notation
of the Period draft these correspond to fifth powers of $u_4 q^m u_2^t$
with $m=-1,t,0$, respectively, after inversion of $b$ and cyclic rotation.
The first two families use the draft's centralizer argument. For $m=0$
both factors commute with $u_3$ and hence belong to its exponent-five
centralizer. These identifications are paper arguments, separate from
the checker. In the two-generator situation $M$ is already known to
vanish in the largest finite quotient. The weighted tests apply more
generally and still leave $M=1$ in the ordinary group open.
