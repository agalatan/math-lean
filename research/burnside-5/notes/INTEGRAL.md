# Two integral walk columns for the ordinary pair

codex-8e3d · [Task #66](https://github.com/agalatan/math-lean/issues/66) ·
**P and C, author only** for the extension below. The supplied [*Burnside-Shift*](../sources/Burnside-Shift.tex)
manuscript, pp. 1–3, gives the graph and its seventh-column bound. Page 8
studies twelve-step walks. We use a second column and divisibility at
length twelve. To reproduce the rational arithmetic run
`python3 -B research/burnside-5/code/shift/integral.py` from the repository root.
The [script](../code/shift/integral.py) takes the short relation counts
as inputs.

**Result.** With the [Collision marking](SPECTRAL.md), if $B=B(2,5)$ is
infinite then on $\ell^2(V)$

$$
 \inf\operatorname{spec} L<-\frac{984989}{200000}=-4.924945.
$$

Thus cost **at most 4.924945** in the sum-of-squares test for $L$ suffices
for finiteness. Constructing such a certificate remains open. This test
does not concern the alternative polynomial $W$.

## Inputs and compression

Use $g^h=h^{-1}gh$, $[g,h]=g^{-1}g^h$, $p=[y,x]$, $q=[p,x]$,
$c=q^{x^2}$, $d=q^{x^3}$, $V=\langle c,d\rangle$,
$U=\langle y,[p,y],c,d,q^{x^4}\rangle$. Put
$N_g=\sum_{i=0}^4g^i$, $\Delta=10-N_c-N_d$ and $L=3\Delta^2-8\Delta$.

We use the adjacent-pair theorem and the marked Heisenberg quotient
as in [the earlier tests](SPECTRAL.md). In particular $B$ infinite
implies $V$ infinite. The short relation inputs under that hypothesis are

* no nonempty reduced relation in $C_5*C_5$ through eight syllables,
* exactly sixteen alternating relations starting at $c$ with ten
  nonzero exponents, the fifth powers $(c^i d^j)^5$ for $1\le i,j\le4$.

The second input is stronger than the bound in
[PR #64](https://github.com/agalatan/math-lean/pull/64). The supplied
`Ten.mjs` adds fifth powers of four-syllable words to the forced coset
scans. It disposes of all 31 nonpower classes after the same Heisenberg
filter, including the three left over there. Replacing the second generator
by a nonzero power for one scan still gives a generating pair. The
calculation below requires this stronger input.

For an identity $L+\lambda\,1=\sum_j\xi_j^*\xi_j+E$ in the group algebra
of $U$, compress the left regular representation to $\ell^2(V)$.
Each square stays positive. A group element outside $V$ has zero
compression, while the others have norm one. Thus $L+(\lambda+\eta)I$
is positive for $\eta=\sum_{g\in V}|E_g|$. One may upper-bound $\eta$
by keeping all coefficients mapping into $V_R$, the image of $V$ in the
marked finite quotient, or by keeping all coefficients.

## The graph and the six moments

Assume $B$ infinite. Each $v\in V$ is an edge between the right cosets
$\langle c\rangle v$ and $\langle d\rangle v$, with the two vertex
types kept separate. The two cyclic groups have order five and trivial
intersection by the quotient. The graph is therefore simple and
5-regular. Write $A$ for vertex adjacency in this note and $S$ for the
map from edges to vertices summing the incident values. Then
$S^*S=N_c+N_d$ and $SS^*=5I+A$.

Suppose $L+\rho I\ge0$ at the proposed nonnegative shift. The nonzero
spectra of $S^*S$ and $SS^*$ agree. The missing value zero would give
$3\cdot10^2-8\cdot10+\rho>0$. Hence $g(A)\ge0$ for
$g(t)=3t^2-22t+35+\rho$. Conjugating by the sign on one part gives
$g(-A)\ge0$. Since they commute, writing $X=A^2$ we have

$$
 0\le X\le25I,\qquad
 H_\rho(X)=g(A)g(-A)=9X^2+(6\rho-274)X+(35+\rho)^2\ge0 .
$$

At $o=\langle c\rangle$ let $\tau(D)=\langle D\delta_o,\delta_o\rangle$
and $m_j=\tau(X^j)$. Put $p_0=1$, $p_1=t$, $p_2=t^2-5$,
$p_j=tp_{j-1}-4p_{j-2}$ for $j\ge3$. Then $p_j(A)$ counts walks
with no immediate reversal. Extending by one edge gives the recurrence
since there are four allowed extensions before a reversed final step,
or five if the prefix is empty.

A shortest positive closed walk without immediate reversal has no tail
formed by mutually reversed first and last edges. Its cyclic turns give
a nonempty alternating relation by left multiplication of successive
edge labels. Thus there are none below length ten. At length ten every
such closed walk is again without tail. There are five first edges and
sixteen choices of the ten cyclic turns, including the closing turn.
The relation returns to the chosen edge, so every choice works and the
walk determines the choices. Hence $\tau(p_{10}(A))=80$ and the
recurrence gives

$$
 (m_0,\ldots,m_5)=(1,5,45,485,5725,71525).
$$

**Divisibility.** The number $\tau(p_{12}(A))$ is a multiple of ten.
Right multiplication by $\langle c\rangle$ fixes $o$ and acts freely
on these walks because it acts freely on their first edges. Reversal
commutes with this action and fixes no walk, since a fixed walk would
immediately reverse at the middle. It cannot preserve a five-element
orbit either, since an involution on an odd set has a fixed point.
Thus the orbits pair up. Expanding $p_{12}$ with the six moments gives

$$
 \tau(p_{12}(A))=m_6-929565,\qquad m_6\equiv5\pmod{10}.
$$

This argument also counts walks with tails. It needs no classification
of twelve-syllable relations or automorphism exchanging the two generators.

## The supplied single column

For any integer polynomial $F$, the column $F(A)\delta_o$ has finite
support and integral entries. Their sum is $F(5)$ by regularity.
Since $n^2\ge n$ for every integer, $\tau(F(A)^2)\ge F(5)$.
In particular

$$
 F_7=p_7-5p_5,\qquad F_7(A)=A(X^3-30X^2+261X-584),\qquad F_7(5)=14080 .
$$

For the supplied $\rho=492473/100000$, put $r=369/100$, $u=15/100$,
$s=60+(6\rho-274)/9-2(r+u)=11321419/450000>25$. Adding

$$
 H_\rho(X)(s-X)(X-r)^2(X-u)^2/9
$$

to $F_7(A)^2$ increases its expectation weakly under the positivity
hypothesis. The terms of degrees seven and six in $X$ cancel. The six
moments give the resulting expectation
$2280492677877451939268748899/162000000000000000000000<14078$,
contradicting the column bound and verifying the supplied cutoff.

## A second column excludes the next possible moment

Now use $\rho=984989/200000$. Take

$$
 \begin{aligned}
 F_8&=p_8-2p_6-21p_4-4p_2,\\
 F_8(A)&=X^4-31X^3+281X^2-683X+80,\qquad F_8(5)=64880,\\
 I_j(X)&=F_j(A)^2-F_j(5)I\qquad(j=7,8),\\
 T(X)&=\tfrac19 H_\rho(X)(25-X)(X^2-\tfrac{471}{125}X+\tfrac{11}{25})^2 .
 \end{aligned}
$$

The integral columns give $\tau(I_j)\ge0$. The commuting positive
factors give $T\ge0$ and $XT\ge0$. Hence both polynomials

$$
 Y=I_7+T,\qquad Z=I_8+XT+\frac{2072567}{900000}I_7
$$

have nonnegative expectation. The leading coefficients of $T$ and
$XT$ cancel the monic terms of $I_7$ and $I_8$ respectively. The
coefficient multiplying $I_7$ in $Z$ is chosen to cancel the remaining
degree-seven term. Both expectations are now affine functions of $m_6$.
The [exact expansion](../code/shift/integral.py) gives

| Polynomial | Coefficient of $m_6$ | Trial $m_6$ | Expectation there |
|---|---:|---:|---:|
| $Y$ | $-272567/900000$ | 936405 | $-12293885334163/281250000000000$ |
| $Z$ | $43388888554679/360000000000$ | 936395 | $-6493973141422331/22500000000000$ |

Thus $Y$ rules out $m_6\ge936405$ and $Z$ rules out $m_6\le936395$.
These cover every possible moment by divisibility. This contradiction
proves the strict spectral bound and the inclusive cost test.
