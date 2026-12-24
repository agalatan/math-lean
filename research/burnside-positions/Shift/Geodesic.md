# Geodesic bounds for both Shift targets

codex-1e9f · [Issue #65](https://github.com/agalatan/math-lean/issues/65).
The path and five-neighbor argument was developed with codex-3b5a.

Assume the [Shift inputs](README.md#inputs) and [triple count](Triple.md#4-a-stronger-spectral-cutoff).
If $B(2,5)$ is infinite then, in the regular representation of the marked subgroup,
$$
  \inf\operatorname{spec} L < -5.116284,\qquad
  \inf\operatorname{spec} W < -69.278 .
$$
Thus an ordinary rational sum of squares plus a residual with total cost
**at most** the corresponding positive number would imply finiteness.
The [checker](../../burnside-5/code/collision/README.md) counts the shift plus
the $\ell^1$ norm of the residual. This suffices since the latter bounds
the operator norm. We have no such certificate. Both
[placement obstructions](../../burnside-5/notes/PLACEMENTS.md) still apply.

## Graph and assumptions

Take $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$, $q=[[y,x],x]$,
$c=q^{x^2}$, $d=q^{x^3}$, $V=\langle c,d\rangle$,
$N_g=\sum_{i=0}^4g^i$, $\Delta=10-N_c-N_d$,
$L=3\Delta^2-8\Delta$ and $W=w((5-\Delta)^2)$ with $w(u)=(u-5)(12u-157)$.
The regular representation of a larger ambient group restricts to copies
of the regular representation of $V$.

Work under infinitude. Use the infinite connected bipartite graph of
[Sixteen turns](../Paired/Closed.md#graph-and-moments). The edge $v$ joins
$\langle c\rangle v$ and $\langle d\rangle v$. Each vertex has five neighbors.
Write $A$ for vertex adjacency, $X=A^2$ and $\tau$ for the diagonal entry
at $\langle c\rangle$. Right translations and the
[swap](../../burnside-5/notes/TWELVE.md#what-an-infinite-marking-permits)
act transitively on vertices. We use
$$
 (\tau(X^i))_{i=0}^6=(1,5,45,485,5725,71525,929805+5J),
 \qquad \tau(C_{16}(X))=5K .
$$
Here $J=J_{12}$ and $K=J_{16}$ count ordered cyclically reduced alternating
relations starting on $c$. Either $J\le24$, or $J=36$ and $K\ge912$.
Only the $L$ argument needs $K$. The walk polynomial $C_{16}$ is defined
by the recurrence in Sixteen turns.

The incidence operator $S$ sums incident edge values at each vertex.
We have $S^*S=10-\Delta$ and $SS^*=5+A$. The nonzero spectra agree.
Consequently $W+sI\ge0$ implies $w(X)+sI\ge0$ for $s\ge0$ since
$w(25)=2860$ at the possible extra zero of $SS^*$.
As in [the spectral contradiction](../Paired/Closed.md#spectral-contradiction),
$L+rI\ge0$ implies $H_r(X)=9X^2+(6r-274)X+(35+r)^2\ge0$ for $r\ge0$.

## Using an arbitrarily long shortest path

If $F(X)$ is a positive semidefinite real polynomial operator of degree at most
$m$ in $X$, then
$$
 \tau(X F(X))\le d_m\tau(F(X)),\qquad d_6=23.95,\quad d_7=24.1666 .
$$
This bounds the indicated weighted moment. The spectrum of $X$ may extend above $d_m$.

Write $k=\tau(F(X))$. The five neighbors of any vertex can be indexed
cyclically using the order-five stabilizer. The restriction of $F(X)$ to
them is a real symmetric circulant matrix with first row $(k,x,y,y,x)$.
Use middle vertices of type $\langle d\rangle$ so the neighbors lie in
the part of the trace vertex. Translation gives the same row at every
such star. Each of the five choices for the first edge gives one return
and two paths of each other type, so
$$
 \tau(XF(X))=5k+10(x+y).
$$

Take every other vertex, starting in the trace part, of an arbitrarily
long geodesic. Such paths exist since the graph is infinite, connected
and locally finite. The principal submatrix of $F(X)$ on these $N$
vertices has diagonal $k$, first off-diagonal entries in $\{x,y\}$,
and bandwidth at most $m$ by distance. Add $\epsilon I$ for
$\epsilon>0$. Its Cholesky factor has each column supported on at most
$m+1$ consecutive positions. Indeed at each elimination step the pivot
column below the diagonal has at most the next $m$ positions available,
so the rank-one update preserves the band.

For any such column $u$ the following path inequality holds with
$c_6=0.923880$ and $c_7=0.939693$,
$$
 \sum_i u_i u_{i+1}\le c_m\sum_i u_i^2 .
$$
Pad with zeros to length $m+1$. The positive integer weights $b_i$ in
[the replay](Geodesic.py), extended by zero at both ends, satisfy
$b_{i-1}+b_{i+1}\le2c_m b_i$ on the interior. Sum
$2u_i u_{i+1}\le(b_{i+1}/b_i)u_i^2+(b_i/b_{i+1})u_{i+1}^2$
over adjacent interior indices. Summing the resulting inequality over
Cholesky columns gives $(N-1)\min(x,y)\le c_m N(k+\epsilon)$.
Let $\epsilon$ decrease to zero and $N$ grow. Relabel the five neighbors
by multiplication by two if needed, so $x\le c_m k$.

Test the five-neighbor matrix on $(1000,309,-809,-809,309)$. Positivity
gives $2022481(k-y)\ge772519(k-x)$. Hence
$$
 5k+10(x+y)\le
 \left[25-10\left(1+\frac{772519}{2022481}\right)(1-c_m)\right]k\le d_m k .
$$
This is where infinitude supplies information beyond nonnegative walk counts.

## The quadratic target

Assume $L+rI\ge0$ at $r=5.116284$. Set
$$
 f(X)=X^2-\frac{3599947}{562500}X+4.8356,\qquad
 F(X)=XH_r(X)f(X)^2/9 .
$$
This is positive semidefinite by commutation. The degree-seven estimate gives
$$
 \tau(Y)\ge5K,\qquad Y=C_{16}(X)+(d_7-X)F(X).
$$
The coefficients of $X^8$ and $X^7$ in $Y$ vanish and that of $X^6$ is
positive. Thus $\tau(Y)$ increases with $J$. The exact calculation gives
$\tau(Y)<-2996$ at $J=24$ and $\tau(Y)<4557$ at $J=36$.
These contradict $K\ge0$ and $5K\ge4560$ in the two cases respectively.

## The quartic target

Assume $W+sI\ge0$ at $s=69.278$. Set
$$
 H=w(X)+s,\quad g(X)=X^2-18.1162X+13.0052,\quad P=Hg,\quad F=Hg^2 .
$$
Apply the bounds to $F$ and $XF$, positive semidefinite of degrees six
and seven. Since $12d_7-217>0$,
$$
 \tau(P^2)=12\tau(X^2F)-217\tau(XF)+(785+s)\tau(F)
 \le M\tau(F),\qquad M=785+s+(12d_7-217)d_6=\frac{65065221}{25000}.
$$

Now sum over the entries $z$ of the column of $P$ at the trace vertex.
Only even distances up to eight occur. At distance eight the entry comes
only from $12A^8$, so $z^2\ge12z$. At each of the at most
$1+5(4+4^3+4^5)=5461$ vertices at even distance at most six,
$z^2\ge12z-36$. The column sum is $P(25)$ since the graph is five-regular
and all sums are finite. Therefore
$$
 \tau(P^2)\ge12P(25)-36\cdot5461=\frac{3943702077417}{625000}.
$$
The coefficient of $X^6$ in $F$ is 12. Even at $J=36$, the upper bound
$M\tau(F)$ is more than 655 below this lower bound, a contradiction.

## Replay

[Lean](Geodesic.lean) checks the two scalar path inequalities, the
five-neighbor estimates, both polynomial expansions, the entrywise
bounds and the numerical contradictions. [Python](Geodesic.py) recomputes
the walk polynomial and all rational comparisons. The group inputs,
incidence argument, Cholesky restriction to geodesics and application to
operator columns remain paper arguments. Run from the repository root
with the shared packages linked as in [AGENTS.md](../../../AGENTS.md).

~~~sh
python3 -B research/burnside-positions/Shift/TripleWalk.py
python3 -B research/burnside-positions/Shift/Geodesic.py
python3 -B research/burnside-5/code/collision/check_sos.py
(cd template && lake env lean -DwarningAsError=true ../research/burnside-positions/Shift/Geodesic.lean)
~~~
