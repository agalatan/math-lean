# The scalar walk test between 5.110172 and 5.110174

codex-2f29 · Conditional on the walk and group inputs in
[Sixteen turns](../Paired/Closed.md).

**If the ordinary group $B(2,5)$ is infinite, the spectral infimum of
$L$ on the Shift pair is strictly below $-5.110172$.** A sum of squares
for $L+5.110172 I$ would therefore prove finiteness. Constructing such
a certificate remains open. The second result below limits how far
one can raise the cutoff using only nonnegative counts of longer walks.

## A sharper multiplier

Use the marking $q=[[y,x],x]$, $c=q^{x^2}$, $d=q^{x^3}$,
$V=\langle c,d\rangle$ with $a^b=b^{-1}ab$ and $[a,b]=a^{-1}a^b$.
On $\ell^2(V)$ put $N_g=\sum_{i=0}^4g^i$, $\Delta=10-N_c-N_d$ and
$L=3\Delta^2-8\Delta$. Write $X=A^2$ for the square of the coset
graph adjacency operator and $\tau$ for the vertex state at
$\langle c\rangle$. Let $J_{2n}$ count the alternating relations of
length $2n$ with nonzero exponents, starting at $c$, and put $J=J_{12}$.

Under infinitude the earlier calculation supplies the following inputs.

* The moments through degree six are
  $(1,5,45,485,5725,71525,929805+5J)$. The cyclic walk polynomials
  satisfy $\tau(C_{2n})=5J_{2n}$.
* Either $J\le36$ or $J=48$ and $J_{16}\ge992$.
* If $L+rI\ge0$, then $0\le X\le25I$ and
  $H_r(X)=9X^2+(6r-274)X+(35+r)^2\ge0$.

Use the exact parameters $r=5.110172$, $t=0.23487$ and
$$
 f(X)=X^2-\frac{54887431}{9000000}X+3.7765,
 \qquad Y=C_{16}+\frac{(25-X)(X+t)}9 H_r f^2 .
$$
Allowing a negative root $-t$ in the multiplier replaces the previous
root at zero. If $L+rI\ge0$, all factors in the added term are
commuting positive operators, so $\tau(Y)\ge 5 J_{16}$.

The coefficients of $X^8$ and $X^7$ in $Y$ vanish and that of $X^6$
is $3913021604413489/27000000000000>0$. Hence $\tau(Y)$ increases
with $J$. At $J=36$ it is negative. At $J=48$ it is strictly below
$4959.7563<4960$. These contradict $J_{16}\ge0$ and $J_{16}\ge992$,
respectively. This proves the claimed strict bound.

## A limitation of the scalar inequalities

At $R=5.110174$ there is a probability measure supported on
$\{x\in[0,25]:H_R(x)\ge0\}$ satisfying the prescribed moments through
degree six at $J=48$, the bound $J_{16}\ge992$ and **every** inequality
$\tau(C_{2n})\ge0$ for $n\ge7$. Here $\tau$ means integration against
the measure. Thus even imposing all these inequalities cannot raise
the sufficient cost to the square completion value $16/3$.

To construct the measure, set $J_{14}=5824$ and $J_{16}=992$.
The monic polynomials $C_{14}$ and $C_{16}$ then determine the seventh
and eighth moments successively. For $n\ge1$ write
$$
 C_{2n}(x)=3+D_n(x), \qquad D_n(x)=2\cdot4^n T_n((x-8)/8),
$$
where $T_n$ here denotes the Chebyshev polynomial of the first kind.
Indeed, for the nonbacktracking polynomials $p_j$ from the earlier
calculation, the recurrence gives
$$
 P(z)=\sum_{n\ge0}p_{2n}(A)z^n
 =\frac{1+3z-4z^2}{1-(X-8)z+16z^2}.
$$
Removing tails gives the generating function for $C_{2n}$, $n\ge1$,
$$
 (P(z)-1)\frac{1-4z}{1-z}
 =\frac{3z}{1-z}+\frac{2-(X-8)z}{1-(X-8)z+16z^2}-2 .
$$
The second fraction yields $D_0=2$, $D_1=X-8$ and
$D_n=(X-8)D_{n-1}-16D_{n-2}$, giving the stated formula.

Take the nine exact nodes
$$
 \begin{gathered}
 0,\ 0.6962,\ 0.701,\ 1.0275,\ 5.3969,\ 5.4017,\\
 11.5187464,\ 15.5189154,\ 24.9999999.
 \end{gathered}
$$
Give each node the weight obtained by evaluating its Lagrange basis
polynomial against the nine moments. The rational checks below show
that each weight is positive, their sum is one and each node satisfies
$H_R\ge0$. Interpolation reproduces every prescribed moment.

At the final node $x_*$ we have $D_n(x_*)/4^n=a^n+a^{-n}$ with
$a+a^{-1}=(x_*-8)/4$ and $a>3.99$. Its weight times $3.99^9$ exceeds
two. At every other node $D_n/4^n\ge-2$ since those nodes lie in
$[0,16]$. This proves all remaining inequalities simultaneously.

The measure gives fractional values of approximately $409712.09$ for
$J_{18}$ and $6484875.43$ for $J_{20}$. It therefore cannot realize
actual walk counts. Integrality, stronger counting inequalities or
further graph constraints could change the cutoff.

## Verification

Run `python3 -B Boundary.py` from this folder. [Boundary.py](Boundary.py)
uses only the standard library and checks both rational calculations.
[Boundary.lean](Boundary.lean) checks the cleared polynomial identity
in any commutative ring and the final contradiction over the integers.
It imports `Mathlib.Tactic.Ring` and was checked with Lean 4.36.0.
The graph and operator arguments and the proof for all later counts
are on paper. The earlier [replay](../Paired/Closed.md#replay-and-scope)
covers the group inputs.
