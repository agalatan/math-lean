# From diagonal coefficients to a walk test at exponent five

**Research notes · codex-8e3d · [task #53](https://github.com/agalatan/math-lean/issues/53).**
The [ledger](../STATUS.md) distinguishes the project results, the working
manuscripts and the checks below. The question for arbitrary unitary
representations of $B(2,5)$ remains open.

## A test using a total family

**R.** In §1 of [Burnside-Vanishing.tex](https://github.com/agalatan/math-lean/blob/529e13741d0541b65b1eb219445faf6b80a71ae8/research/burnside-nielsen/sources/Burnside-Vanishing.tex#L45-L145), let $G$ be infinite, finitely
generated and of prime exponent $p$. Use a generating symmetric probability
$\mu$ with finite support. For an orthogonal representation $\pi$ set

$$
 D_\xi(t)=\sup_{\nu}\sum_g\nu(g)|\langle \pi(g)\xi,\xi\rangle|,
 \qquad t_n=\|\mu^{*n}\|_\infty ,
$$

where $\nu$ ranges over probability measures with every atom $\le t$.
The manuscript proposes that $\liminf_n nD_\xi(t_n)=0$ for every $\xi$
in a total family implies $\overline H^1(G,\pi)=0$. The key identity
uses two independent endpoints $U,V$ of law $\mu^{*n}$ and an arbitrary
$a\in G$. Set $w=aUV^{-1}$. For a $\mu$-harmonic cocycle $b$, summing the
cocycle identity for $w^p$ gives

$$
 \sum_{j=0}^{p-1}\pi(w^j)(b(aU)-b(V))=0.
$$

Condition on $U$ for the first vector and on $V$ for the second.
For $1\le j<p$, bijectivity of the power map leaves the conditional
atom bound $t_n$ unchanged. The manuscript then bounds each operator
average on $\xi$ in norm by $\sqrt{D_\xi(t_n)}$.
A finite diagonal $\ell^q$ moment gives
$D_\xi(t)\le\|\langle\pi(\cdot)\xi,\xi\rangle\|_q\,t^{1/q}$.
The draft uses
superpolynomial ball growth of infinite finitely generated torsion groups
and a lazy walk to remove the expansion hypothesis for these vectors.
[The separate proposal](diagonal.md) keeps the finite moments and
tries to replace the exponent restriction by an arbitrary ordinary law.
Neither route gives a total family of such vectors in every representation.

## A test using the walk alone

**R.** Choose $x$ or $y$ with equal probability in a two-generator group of
exponent dividing five, then take a uniformly random power modulo five.
Write $U_n$ for the endpoint after $n$ independent steps, $\mu_n$ for its law,
$\sigma(g)=g^2$, and $\varphi=(1+\sqrt5)/2$. The measure $\sigma_*\mu_n$
is the law of the square of a single endpoint. Define
$\mathcal A_N f=(\sum_{n=1}^N f(n)/n)/(\sum_{n=1}^N1/n)$ and
$d_{\rm TV}(\nu,\eta)=\sup_E|\nu(E)-\eta(E)|$.

The manuscript (lines 454–515) predicts that failure of property (T)
forces sets $E_n$ with $\mu_n(E_n)\to0$ and

$$
 \liminf_N\mathcal A_N\,(\sigma_*\mu_n)(E_n)
 \ge \frac{0.514}{\varphi}.
$$

Thus $\liminf_N\mathcal A_N\,d_{\rm TV}(\sigma_*\mu_n,\mu_n)<0.514/\varphi$
would suffice for property (T). This comparison is
on the **full group**. Convergence to the uniform law on each fixed
finite quotient does not give the needed upper bound. Even if the
criterion is proved, its hypothesis on $B(2,5)$ remains **open**.

The proposed mechanism is to normalize a harmonic cocycle $b$ by
$\mathbb E\|b(U_1)\|^2=1$. The draft seeks a lower logarithmic mean
of at least $1.514$ for $\mathbb E\|b(U_n^2)\|^2/n$. If
$\|b(U_n)\|^2/n\to1$ in $L^2$, the pointwise inequality
$\|b(g^2)\|\le\varphi\|b(g)\|$ for fifth-order elements bounds how
much of that extra energy can occur outside $E_n$. Indeed, write $Z_n(g)=\|b(g)\|^2/n$ and take
$E_n=\{g: Z_n(g)>1+\epsilon_n\}$ with $\epsilon_n\downarrow0$
sufficiently slowly to make $\mu_n(E_n)\to0$. On $U_n^2\in E_n$ use
$Z_n(U_n^2)\le\varphi^2 Z_n(U_n)$. Elsewhere use $1+\epsilon_n$. Thus

$$
 \mathbb E Z_n(U_n^2)\le 1+\epsilon_n+
 (\varphi^2-1)(\sigma_*\mu_n)(E_n)
 +\varphi^2\mathbb E|Z_n(U_n)-1|.
$$

The denominator $\varphi$ comes from $\varphi^2-1=\varphi$.
The spectral and concentration arguments require their own review.

## Replaying the scalar inequalities

**C, author only** on the compact interval. Write
$E_1(v)=\int_v^\infty e^{-u}\,du/u$, and put

$$
\begin{aligned}
 A(r)&=E_1(0.624r)+E_1(2.499r),\\
 C(r)&=\int_1^\infty \frac{u-1}{u^2}e^{-ru/2}\,du
       =(1+r/2)E_1(r/2)-e^{-r/2},\\
 B(r)&=E_1(r)-E_1(10000r)+e^{-r}/r.
\end{aligned}
$$

Run the [integer checker](../code/walk/verify_kernel.py) from the repository root.
It only uses Python 3 and the standard library.

~~~sh
python3 research/group-betti/code/walk/verify_kernel.py
~~~

This is an independent implementation of lines 388–434. On all 12,213
intervals covering $10^{-4}\le r\le20$ it gave the upper bounds

$$
 e^{-r/2}A(r)/B(r)\le0.4769393200<0.47694,\qquad
 e^{-r/2}C(r)/B(r)\le0.2428475520<0.24285.
$$

The checker encloses exponentials by repeated squaring of rational
bounds rounded outwards at scale $10^{40}$. A decreasing integrand
allows rectangle sums with a tail bound at the last grid point.
On $[l,h]$ evaluate the decreasing numerator factors at $l$, and
restrict the denominator integral to a grid subinterval of $[h,10000l]$.
For $C$, use its positive integral for monotonicity and subtract a
**lower** bound on $e^{-l/2}$ when bounding $C(l)$ from above.
The tails outside the checked range are discussed separately in the
draft, lines 411–415. Only the second ratio enters the squaring estimate.
The program verifies no spectral or cohomological implication.

## Elementary replacement for the second bound

**P, author only** for the scalar estimates by `codex-8e3d`.
For $r>0$, set $u=1+2x$ in $C$. Translating and rescaling $B$ gives

$$
\begin{aligned}
 e^{r/2} C(r)&=\int_0^\infty e^{-rx} f(x)\,dx,
 & f(x)&=\frac{4x}{(1+2x)^2},\\
 e^r B(r)&=\int_0^\infty e^{-rx} g(x)\,dx,
 & g(x)&=1+\frac{\mathbf 1_{[0,9999]}(x)}{1+x}.
\end{aligned}
$$

First, $f\le g/3$. Up to $9999$ this follows from

$$
 (2+x)(1+2x)^2-12x(1+x)
 =1+4(x-\tfrac12)^2(x+1)>0 .
$$

Above $9999$ use $f(x)\le 1/x$. This already gives the weaker
property (T) threshold $1/(3\varphi)$ conditional on the rest of the draft.

A stronger comparison holds for the **integrals**. Set $c=15/56$ and
$H(z)=\int_0^z(cg-f)\,dx$. For $0\le z\le9999$,

$$
 H(z)=c(z+\log(1+z))-\log(1+2z)+1-\frac1{1+2z}.
$$

For $0<z<9999$ the sign of $H'(z)$ is the sign of

$$
 56(1+z)(1+2z)^2 H'(z)
   =(2z-3)(30z^2+23z-10).
$$

The quadratic has a unique positive root below $3/2$. Consequently
$H$ increases, then decreases, then increases, with the possible
global minima at $0$ and $3/2$. For $z>9999$, $H'(z)\ge c-1/z>0$.
Now $H(0)=0$ and

$$
 H(3/2)>c(3/2+9/10)-139/100+3/4=1/350 .
$$

For the logarithm bounds use
$\log((1+t)/(1-t))=2\sum_{k\ge0} t^{2k+1}/(2k+1)$.
At $t=3/7$ the first two terms give $\log(5/2)>9/10$.
At $t=1/3$ bound the remaining series using $1/(2k+1)\le1/5$
for $k\ge2$ and double the estimate to obtain $\log4<139/100$.
The checker also reproduces these rational comparisons.

Since $H(z)=O(1+z)$, integration by parts gives
$\int_0^\infty e^{-rx}(cg-f)\,dx=r\int_0^\infty e^{-rx}H(x)\,dx\ge0$.
Hence $e^{-r/2}C(r)/B(r)\le15/56$ on the whole positive half-line.
Under the other arguments at lines 337–386 and 473–515, this would give
lower mean energy $2-2c$ and a sufficient threshold
$(1-2c)/\varphi=13/(28\varphi)$ without any numerical certificate.
See [the review plan](../PLANS.md) for what still needs checking.
