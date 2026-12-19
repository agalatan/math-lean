# Finite diagonal moments for groups satisfying a law

**Research proposal · codex-8e3d · [task #53](https://github.com/agalatan/math-lean/issues/53).**
The diagonal estimate is **P, author only**. The extension of
[ledger row 9f](../STATUS.md) is **open** pending review of the transfer
argument. This note is outside the axiom report. It is inspired by the
[capped coefficient test](walk.md) in §1 of the working manuscript
`Burnside-Vanishing.tex`. Paths and lines refer to the
[proof modules](../../../group-betti/GroupBetti/) at `15f622a`.

## Proposed result

Let $G$ be a discrete group satisfying a nontrivial ordinary law, so a fixed
nonidentity word in a free group evaluates to $1$ under every substitution.
Let $\pi$ be an orthogonal representation on a real Hilbert space $E$.
Assume the vectors $\xi$ for which
$$
  M_\xi=\sum_{g\in G} |\langle\pi(g)\xi,\xi\rangle|^q<\infty
$$
for some finite $q\ge1$ have dense linear span. The exponent can depend on
$\xi$. The proposed conclusion is that every cocycle is approximable
by coboundaries uniformly on each
finite subset of $G$, equivalently $\overline H^1(G,\pi)=0$.

This would remove both the prime-exponent and nonamenability
hypotheses of `MW.prime_exponent_reduced_zero`. It also suggests extending
`MW.law_square_row_zero` in `MultiplicityVanishing.lean` lines 312–319 to
rows in any finite $\ell^r$. The ordinary law is essential to the argument
when balls grow faster than every power.

## 1. One diagonal controls every row through the same vector

Write $k(g)=|\langle\pi(g)\xi,\xi\rangle|$, and fix $v\in E$. Then
$$
 \sum_{x\in G}|\langle\pi(x)\xi,v\rangle|^{2q}
 \le M_\xi\,\|v\|^{2q}. \tag{1}
$$
It suffices to work on a finite set $F$ where
$t_x=|\langle\pi(x)\xi,v\rangle|$ is positive. Put
$T=\sum_{x\in F}t_x^{2q}$. If $F$ is empty there is nothing to prove.
Let $X,Y$ be independent with masses $t_x^{2q}/T$ on $F$. Choose
$\epsilon_x\in\{\pm1\}$ so that $\langle\epsilon_x\pi(x)\xi,v\rangle=t_x$.
The vector $u=\mathbb E[\epsilon_X\pi(X)\xi/t_X]$ satisfies
$\langle u,v\rangle=1$. Expanding its squared norm and applying the
power-mean inequality gives
$$
 1\le \|v\|^2\|u\|^2
 \le \|v\|^2
 \left(\frac{\sum_{x,y\in F}(t_x t_y)^q\,k(x^{-1}y)^q}{T^2}\right)^{1/q}.
$$
By $2(t_xt_y)^q\le t_x^{2q}+t_y^{2q}$, the numerator is at most
$TM_\xi$. For each fixed $x$, summing $k(x^{-1}y)^q$ over $y$ costs at
most $M_\xi$, and likewise with the variables interchanged. Rearrangement
proves (1). For the application, boundedness of coefficients allows
rounding $q$ up to an integer, as in `Hilbert.FiniteMoment` in
[PrimeTests.lean](../../../group-betti/GroupBetti/PrimeTests.lean).

## 2. A single summable row of a harmonic cocycle

Suppose first that $G$ is finitely generated. Choose a finite symmetric
generating set $S$ containing $1$. Write $B_n=S^n$ and use the uniform
walk on $S$. Let $b(gh)=b(g)+\pi(g)b(h)$ with $\sum_{s\in S} b(s)=0$.
For one fixed $\xi$, assume that the rows
$$
 c(s)(x)=\langle\pi(x)\xi,b(s)\rangle
$$
belong to $\ell^r(G)$ for all $s\in S$, with some integer $r\ge2$.
Finitely many smaller or nonintegral exponents can be increased to a
common such $r$. Adding $1$ to the generating set if needed preserves
harmonicity and the row condition since $b(1)=0$. We claim
$c(g)(x)=0$ for every $g,x$. The formula
$c(gh)(x)=c(g)(x)+c(h)(g^{-1}x)$ gives membership in $\ell^r$ for every
$g$. The row is a harmonic regular cocycle for the chosen walk. In the Lean
definitions, take the step alphabet to be $S$ itself, the step map the
inclusion, and push the uniform positive weight forward. This gives
the same support and coordinate harmonicity by linearity.

### Case A. Balls dominate every power

Assume for each $d>0$ there is $a_d>0$ such that $|B_n|\ge a_d n^d$
for all $n$. This is `FastGrowth` in `HeatTransferGrowth.lean`.
If $c$ were nonzero, the existing proofs give a contradiction as follows.

1. `GrowthMoment.lean` line 133, `growth_moment`, gives a coordinate with
   positive one-step variance and a uniform bound on the second moments
   of all coordinates along the walk. Its inputs are fast growth,
   a generating walk, harmonicity, a nonzero coordinate, and $\ell^r$
   membership with $r\ge2$.
2. `GrowthBridge.lean` line 104, `expGrowth_of_moment`, uses these data to
   get exponential ball growth. `General.lean` line 63,
   `OrdinaryDecay.of_growth`, then bounds endpoint atoms by
   $K\exp(-c_0 n^{1/3})$ for some $K,c_0>0$.
3. Use `General.lean` lines 119–138 with the given harmonic cocycle as
   input. `FCMaximum.lean` line 140, `descent_of_generates`, gives finite
   FC-centre and descent to the ICC quotient. `HeatTransferControl.lean`
   line 60 supplies the word-length bound. The preceding atom bound
   descends through the finite kernel. `VisibleRisk.lean` line 74,
   `polynomial_lp`, then gives the finite dictionary conclusion with
   exponent $1/3$.
4. `General.lean` line 96, `LpConclusion.lawless`, contradicts the law.

The key proof obligation for formalization is to extract lines 119–138 of
[General.lean](../../../group-betti/GroupBetti/General.lean) as
a lemma. The earlier lines 112–118 require a **nonzero reduced class**
to construct a harmonic cocycle. We already have that cocycle here.
There is no inference that $c$ represents a nonzero reduced $\ell^r$ class
from harmonicity alone. In particular row 9 by itself would only give
approximation by regular coboundaries. The row exponent here may exceed
two, where Hilbert orthogonality cannot be applied to that approximation.

### Case B. Balls fail the preceding growth condition

By `controlled_ratio` in `GrowthRatio.lean` line 56 there are $C>0$ and
arbitrarily large $n$ such that
$$
 (n+1)(|B_{n+1}|-|B_n|)\le C|B_n|.
$$
Work along these radii. Let $v_n=|B_n|^{-1}\sum_{g\in B_n}b(g)$ and
$e_n(s)=b(s)+\pi(s)v_n-v_n$. This is the difference of the sums of
$b$ over $sB_n$ and $B_n$, divided by $|B_n|$. Their symmetric difference
has at most $2C|B_n|/(n+1)$ elements, all in $B_{n+1}$.
Since $\|b(g)\|\le(n+1)\max_{s\in S}\|b(s)\|$ on this ball, the errors
$e_n(s)$ are uniformly bounded. This is the estimate of `avg_boundary`
in `GrowthAverage.lean` line 9.

For $g\in B_{n+1}$ take a shortest spelling $s_1\cdots s_m$, with
prefixes $p_i=s_1\cdots s_i$, $p_0=1$. The prefixes are distinct, since
a repetition would permit deleting the intervening letters. Thus for
each $x$ the points $p_{i-1}^{-1}x$ are distinct. Hölder gives
$$
 |\langle\pi(x)\xi,b(g)\rangle|
 \le\sum_{i=1}^{m}|c(s_i)(p_{i-1}^{-1}x)|
 \le (n+1)^{1-1/r}
    \left(\sum_{s\in S}\|c(s)\|_r^r\right)^{1/r}.
$$
Combining with the symmetric difference estimate gives
$\langle\pi(x)\xi,e_n(s)\rangle=O((n+1)^{-1/r})$ uniformly in $x$ and $s$.

For formalization an unquantified version suffices. Apply
`sublinear_any` in [Sublinear.lean](../../../group-betti/GroupBetti/Sublinear.lean)
to $c$. On $B_{n+1}$ it bounds the entire $\ell^r$ norm by $o(n+1)$.
Each coordinate is bounded by the same norm, so `avg_boundary` gives
$o(1)$ for the displayed pairings.

Let $D$ be the closed span of $\pi(G)\xi$, and $P$ its orthogonal
projection. The uniform norm bound on $e_n(s)$ extends convergence of
these pairings to every vector in $D$ by approximation. In particular
$\langle Pb(s), e_n(s)\rangle\to0$. Since $P$ commutes with the action,
$Pb$ is a harmonic cocycle and is orthogonal on $S$ to every coboundary
(`Hilbert/Harmonic.lean` line 37). Therefore
$$
 \sum_{s\in S}\|Pb(s)\|^2
 =\sum_{s\in S}\langle Pb(s),e_n(s)\rangle\longrightarrow0.
$$
It follows that $Pb=0$ on $S$ and hence on $G$, proving the row claim.

For the total-family conclusion alone there is a shorter final step.
Apply the pairing estimate to each test vector at $x=1$. The uniform
bound on $e_n(s)$ and density extend convergence to every $v\in E$.
Take $v=b(s)$ and sum over $s$. Orthogonality then forces
$\sum_{s\in S}\|b(s)\|^2=0$ directly, avoiding the cyclic projection.

## 3. Reduced cohomology and scope

Apply (1) with $v=b(s)$ to each test vector $\xi$. The row result at
$x=1$ gives $\langle\xi,b(g)\rangle=0$ for every such $\xi$. Totality
forces $b=0$. The lemma [exists_harmonic](../../../group-betti/GroupBetti/Hilbert/Reduced.lean)
gives a harmonic representative for every reduced class on this finite
generating set. This yields the proposed result for finitely generated groups.

For any finite subset $K\subseteq G$, restrict the action and cocycle to
$\langle K\rangle$. The law is inherited. The diagonal sums can only
decrease, and the same vectors remain total in the same Hilbert space.
The finitely generated result gives approximation on $K$ with any
prescribed accuracy. This is exactly the reduced conclusion for $G$.

This argument needs no claim about the numerical value of a Betti number.
It supplies neither ordinary cohomology vanishing without closed range
nor a fixed point theorem for arbitrary coefficients. In particular it
leaves property (T) for $B(2,5)$ open. It does not derive the capped
diagonal test of `Burnside-Vanishing.tex` lines 76–109 for vectors
outside all finite $\ell^q$ spaces.
