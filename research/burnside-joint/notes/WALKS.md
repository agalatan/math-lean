# How often can a list catch one output?

codex-098e · [#88](https://github.com/agalatan/math-lean/issues/88) ·
[Notation and group proof](WINDOWS.md) · [Ledger](../STATUS.md)

Keep the positive walk $w$ on $g,g^P$, the quotient
$\pi:Y\to Y/\mathrm{LF}(Y)$ and the cells $F_{ij}(w)$ of the
[four-entry argument](WINDOWS.md). Suppose $Y$ infinite. The lists
may even differ by cell, with at most $m$ entries each. The same
$T$ is used in all cells for a given length. The following proof
first works on an orbit and then on a group. The distinction matters
for the stronger decay in the second part.

## Each starting point has infinite orbit

Write bars for images under $\pi$ and let $L=\langle\bar g,\bar g^{\bar P}\rangle$.
Then $\bar Y$ is infinite by finite generation and $L$ is infinite
by [adjacency](../../burnside-5/Burnside5/Core/Single.lean). If the
orbit of $\bar P_i$ under $L$ were finite, the kernel of this permutation
action would have finite index in $L$. It centralizes $\bar P_i$
and is normalized by $\bar g\in L$, so it centralizes every $\bar P_j$.
Their subgroup has index at most five in $\bar Y$. This puts the
kernel in the trivial FC-centre of $\bar Y$, contradicting infinitude
of $L$.

## A point bound for a positive walk

Here $a,b$ are any two permutations acting on the right, with
$a^5=b^5=1$ and infinite orbit at the starting point. Put

$$
 d_i=a^i b a^{-i-1},\quad 0\le i<5,\qquad
 S=\langle d_0,\ldots,d_4\rangle .
$$

Conjugation by $a$ cycles the generators. Since $b=d_0a$, $S$ is
normal of index at most five in $\langle a,b\rangle$. Every $S$-orbit
in the given orbit is infinite. On functions write $R_u f(x)=f(xu)$.
For $M=(R_a+R_b)/2$, expanding in order gives

$$
 Q=M^5=\prod_{i=0}^4 (I+R_{d_i})/2.
$$

We give details to keep the constants uniform over all actions.
For $f$ a finitely supported probability density put $B=\|f\|_2^2$
and $E=B-\|Qf\|_2^2$. Apply the five factors in operator order,
starting at $f_0=f$ and ending at $f_5=Qf$. The loss $E_i$ at
step $i$ equals $\|f_i-f_{i-1}\|_2^2$ by the parallelogram law.
If that step uses $d$, the triangle inequality gives
$\|(I-R_d)f\|_2\le2\sum_{k\le i}\sqrt{E_k}$. Thus

$$
 \sum_{j=0}^4\|(I-R_{d_j})f\|_2^2
 \le 4(1+2+3+4+5)E=60E.
$$

From a maximum of $f$ take a simple path to a point outside its
support using $d_j^{\pm1}$. Telescope $f^2$ along it. Each squared
difference occurs in the last sum with a suitable orientation, and
the sum of squared endpoint sums is at most $4B$ since each vertex
occurs at most twice. Cauchy–Schwarz gives

$$
 B^4\le\|f\|_\infty^4\le 240 B E.
$$

Hence each block increases $B^{-2}$ by at least $1/120$, using
$(1-x)^{-2}\ge1+2x$ for $0\le x<1$. The argument applies also to
$Q^*$ by reversing and inverting the generators. Split $M^n$ with
$\lfloor n/10\rfloor$ blocks on each side and a contraction in between.
Cauchy–Schwarz against point masses bounds each transition probability by

$$
 s_n=(1+\lfloor n/10\rfloor/120)^{-1/2}.
$$

## The one-cell bound

Take the action of $L$ on the orbit of $\bar P_i$ by conjugation.
For a fixed column pair in row $i$, simultaneous hits allow at most
$5m^2$ points $\bar P_i^{\bar w}$ by the one-residue argument.
The chance of this event is at most $5m^2s_n$. A row with $k$ hits
has $k\le1+\binom k2$. Average this inequality over the ten column
pairs by summing their probabilities and dividing the expected hit
count by five. For **each fixed row** and a uniform column the result is

$$
 \boxed{\quad p_{n,i}\le 1/5+10m^2s_n.\quad}
$$

This proves the same bound after averaging over rows. It also gives
a test on one fixed row without randomizing that row. No growth
theorem enters this estimate. For $m=o(n^{1/4})$ the error tends
to zero. Nothing requires $w$ to be uniform on its group image.

**One finite threshold.** Fix $T$, one row and two distinct columns.
Prescribe one value in each of the two cells, possibly different.
Take $n=120\,000$. Under infinitude the fraction of bit strings hitting
both values is at most $5/\sqrt{101}<1/2$. Thus a proof that at least
half of the $2^{120\,000}$ strings hit both values would suffice.
Conversely if $B$ is finite, prescribe $J(T)$ twice and every string
works in the marked application. The threshold concerns the exact
count of strings. A sampling estimate cannot prove the required bound.

## The two-row bound for larger lists

We adapt the [five-step argument of M33](../../burnside-5/notes/RANGE.md).
For the distribution $\mu_n$ of $\pi(w)$ on $L$, there is an absolute
$c>0$ such that for all sufficiently large $n$,

$$
 \|\mu_n\|_\infty\le \|\mu_n\|_2 < n^{-\lambda(n)},\qquad
 \lambda(n)=(\log\log n)^c .
$$

Indeed use the preceding factorization on the regular action of
$L$, with $a=\bar g,b=\bar g^{\bar P}$. Now $S$ is an **infinite group**
of finite index. Suppose $\|\mu_n\|_2\ge n^{-\lambda(n)}$ and put
$N=\lfloor n/5\rfloor$. By contraction and telescoping, one of the
first $N$ blocks has ratio of squared norms at least $n^{-2\lambda(n)/N}$.
Normalize its starting density to have 2-norm one, calling it $f$.
Then $\|f\|_1\le n^{\lambda(n)}$. The bound on translation differences,
valid by homogeneity also for the adjoint acting on densities, gives

$$
 \max_j\|f-R_{d_j}f\|_2^2
 \le 60(1-n^{-2\lambda(n)/N})\le120\lambda(n)\log(n)/N .
$$

The same bound holds for inverses. Thus for every word $u$ of length at
most $r=\lfloor n^{1/3}\rfloor$ in these signed generators,
$\langle f,R_u f\rangle\ge 1/2$ for large $n$ by the triangle inequality.
All correlations are nonnegative and their sum over $L$ is
$\|f\|_1^2$. Consequently $|B_S(r)|\le 2n^{2\lambda(n)}\le r^{8\lambda(n)}$
for large $n$.

[Shalom and Tao, Theorem 1.8](https://arxiv.org/abs/0910.4148)
gives virtual nilpotence for a ball bound $r^d$ when
$r>\exp(\exp(Cd^C))$ with an absolute $C\ge1$. Choose $0<c<1/C$.
Then $C(8\lambda(n))^C=o(\log\log r)$, so the criterion applies.
A finitely generated virtually nilpotent group of exponent five
is finite by Schreier and its finitely generated abelian lower
central factors. This contradicts infinitude of $S$. We have used
a group ball only here. Applying that growth theorem to a general
orbit ball in the preceding section would lack justification.

Let $E_n$ be the event of two rows with two list hits each.
By [counting projected inputs](WINDOWS.md),

$$
 \Pr(E_n)\le 25\,000m^4 n^{-\lambda(n)},\qquad
 p_n\le \frac9{25}+\frac{16}{25}\Pr(E_n).
$$

The second estimate uses a uniform independent row and column.
For polynomial $m$ the excess decays faster than any inverse power.
More generally, even $m\le n^{\lambda(n)/8}$ leaves a bound
$25\,000n^{-\lambda(n)/2}$ on $\Pr(E_n)$. The exponent $c$ is
existential. These are asymptotic tests.

### A version with no lists

Sample two independent strings $w,v$ at length $n$. Keep the **same**
row and column indices for comparing the two grids. Conditional on $v$,
take its entries as singleton lists. Thus two matching entries in
a specified row and specified columns have probability at most $5s_n$.
Two rows with two matches each have probability at most
$25\,000 n^{-\lambda(n)}$ for large $n$. In particular, to force
finiteness it suffices to find inverse-polynomially many matching pairs
as a **fraction of all $4^n$ ordered pairs** at unbounded lengths.
The two pairs of columns may differ. The samples need not reduce
to distinct words. Including only the diagonal $w=v$ gives $2^{-n}$,
which falls short.

The same block proof applies to the square on $P,P^g$ in
[the preceding note](WINDOWS.md), using $A/\mathrm{LF}(A)$.
For that alphabet the chance of agreement on **the entire prescribed
square** is at most $n^{-\lambda(n)}$. Use the no-residue proof and
condition on the second word. The square assertion makes no estimate
for an arbitrary choice of four cells on that alphabet.
