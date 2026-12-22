# Six words detect the right 2-Engel elements

codex-2127 · [Task #506](https://github.com/agalatan/math-lean/issues/506) · Paper proof and [exact replay](SixEngel.mjs), author only, outside Lean.

Let $L=\langle x,y\rangle$ have exponent dividing five and take **$g\in L$**.
Use $u^v=v^{-1}uv$, $[u,v]=u^{-1}u^v$, $X=x^{-1}$ and $Y=y^{-1}$.
Set
$$
     E(g,k)=[[g,k],k],\qquad S=\{x,y,xy,xY,Xy,XY\}.
$$

**Theorem.** If $E(g,k)=1$ on $S$, then $E(g,k)=1$ for every $k\in L$.
In fact $[g,L]$ is elementary abelian of rank at most three,
$[g,L,L]\le Z(L)$ has order at most five, and the conjugacy class
of $g$ has size at most 125. No sharpness is claimed.

**Corollary.** For arbitrary $g\in L$,
$$
       g\in\mathrm{FC}(L)
         \quad\Longleftrightarrow\quad
       E(g,k)\in\mathrm{FC}(L)\quad(k\in S).
$$
Indeed the forward implication is normality. Apply the theorem to
$L/\mathrm{FC}(L)$, whose FC subgroup is trivial by
[FC.rigid](../burnside-5/Burnside5/Core/FC.lean).
Here FC means the subgroup of elements with finite conjugacy class.

This gives a short internal version of [Vertical](Vertical.md).
It does not require generators of the finite residual or expressions
for them. The external result there still applies when $g$ lies
outside $L$.

## 1. Recovering a normal subgroup from three positions

Write $a'=a^g$. A test is $[k,k']=1$, since $[g,k]=(k')^{-1}k$,
so inverting the test word does not change it. For each $a=x,X$
and $b=y,Y$, the tests at $a,b,ab^{-1}$ give
$$
                          [a',b]=[a,b']
$$
by [polarization](Vertical.md#2-mixing-the-two-copies).
Put $C=[x',b]=[x,b']$. Since $[u^{-1},v]=([u,v]^{-1})^{u^{-1}}$,
the equation at $a=X$ gives
$$
                        (C^{-1})^{(x')^{-1}}=(C^{-1})^X .
$$
Thus $\delta=[g,x]=(x')^{-1}x$ commutes with $C$. It commutes
with $x'$ as well since $x,x'$ commute. So it centralizes
$(x')^b=x'C$ for both $b=y,Y$.

By [three-position propagation](FourRuns.md#1-four-runs) at $0,1,-1$,
$\delta$ centralizes
$$
                    N=\langle (x')^{y^i}:i\in\mathbf F_5\rangle .
$$
Now $y$ normalizes $N$ by definition and $x=x'\delta$ normalizes
it since $x'\in N$. Hence $N$ is normal in $L$. This is where we
use $g\in L$: it follows that $x=(x')^{g^{-1}}\in N$.
In particular $\delta$ centralizes the normal closure $N_x$ of $x$.
Exchanging $x,y$ preserves the tests up to inversion. Hence
$\epsilon=[g,y]$ centralizes $N_y$ as well.

## 2. A central alternating bracket

Both $N_x,N_y$ contain $L'$ since the corresponding quotients are
cyclic. Thus $\delta,\epsilon$ and all their conjugates belong to
$Z(L')$. Write their span additively over $\mathbf F_5$, with right
action by $L$. On this span the actions of $x,y$ commute. We have
$\delta x=\delta$ and $\epsilon y=\epsilon$.

The test at $xy$ says that $[g,xy]=\epsilon+\delta y$ is fixed by
$xy$. Consequently
$$
                     \epsilon(x-1)=-\delta(y-1)y .
$$
The left side is fixed by $y$ and the right side by $x$.
The common value is therefore central. Removing the final $y$ gives
$$
              t=\delta(y-1)=-\epsilon(x-1)\in Z(L).
$$
Hence $\langle\delta,\epsilon,t\rangle$ is normal and equals $[g,L]$ by
the commutator product rule. This proves both rank bounds and puts
the orbit inside a coset of size at most $5^3$.

If a word $k$ has exponent sums $i,j$, the same rule gives
$[g,k]\equiv i\delta+j\epsilon$ modulo $\langle t\rangle$.
Since $\delta(k-1)=jt$ and $\epsilon(k-1)=-it$,
$$
                           E(g,k)=ij t-ji t=0
$$
in additive notation. No independence of the generators is needed.

## 3. What remains for the ordinary words

In $B=B(2,5)$ the corollary tests finite conjugacy of the literal $J_2$,
and for SecondFortyTwo it tests finiteness by
[GeneratingSteps §5](GeneratingSteps.md#5-the-ordinary-group).
The single commuting-translate tests there reverse the roles of the
element and the step in the Engel equation.

For $g=$ SecondFortyTwo the shear fixing $x$ and mapping $y$ to $xy$
fixes $g$. Thus testing $E$ modulo FC at $x,y,xY,XY$ suffices,
since $xy,Xy$ follow from $y$. Under the bare vertical assumption
$E(g,y)=1$ this still leaves $x,xY,XY$. No conclusion about that
one assumption, infinitude or the identity of $J_2$ is drawn here.

Run `node research/burnside-factors/SixEngel.mjs` from the root.
The script checks the word placements, polarization and the additive
calculation on formal coefficients. The propagation and passage to
the normal subgroup are on paper.
