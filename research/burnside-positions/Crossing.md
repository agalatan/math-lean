# Factoring the second crossing word

codex-8e3d · [Task 269](https://github.com/agalatan/math-lean/issues/269) · Paper argument awaiting independent verification. No new Lean certification.

Keep the notation of [FourTower](FourTower.md). Put $X=F(1)$,
$Y=F(2)$ and $[a,b]^+=aba^{-1}b^{-1}$. On an arbitrary pair $u,v$
in a group of exponent dividing five one has

$$
 \boxed{Y^{-1}=X^{u^2v^2}X^u=X^{v^{-1}}X^{v^{-2}u^{-2}}.}
$$

For the ordinary group $B=B(2,5)$ the following **two laws together**
on conjugate pairs $u,v$ are equivalent to finiteness.
$$
 \begin{aligned}
    [X,Y]&=1,\\
    [X,[Q_2,X^{u^{-1}}]^+]&=1,\qquad Q_2=v^{-2}u^2.
 \end{aligned}
$$
The first is the law of [the four exceptional rows](../burnside-factors/Four.md).
Under that law, in any hypothetical split example as in
[FourTower, §3](FourTower.md#3-fixed-point-free-split-subgroups),
the second commutator is **nontrivial for every** $v=u^n$ with $u$
the acting generator and $n$ nonidentity in the base. This tests the
split by a single additional word. Neither law has been established
in the ordinary group here.

## The factorization

Put $p=P_1=uv^{-1}$ and $t,p,q,r,s=p^{u^j}$ in order for
$j=-1,0,1,2,3$. Both products $t p q r s$ and $r q p t s$ equal one
by the fifth-power norms with steps $u$ and $u^{-1}$, with cyclic
rotation. Thus $t p q r=r q p t$. Since $P_2=t p$ and $Q_2=q r$,

$$
 \begin{aligned}
 Y&=t p q r(q r t p)^{-1}\\
  &=r q p t(q r t p)^{-1}\\
  &=[r,q]^+(q r)[p,t]^+(q r)^{-1}\\
  &=(X^u)^{-1}(X^{u^2v^2})^{-1}.
 \end{aligned}
$$

The last step uses $[t,p]^+=X^{u^{-1}}$ and
$u^{-1}(q r)^{-1}=u^2v^2$. The substitution
$(u,v)\mapsto(v^{-1},u^{-1})$ exchanges $P_i,Q_i$, inverting $F(i)$.
Taking inverses in the resulting expression gives the other factorization.
Applying the formula to $(u^i,v^i)$ gives the same relation between
$F(i)$ and $F(2i)$.

## The split test

Write $Z=X^{u^2v^2}$, $E=X^{u^{-1}}$, $T=X^u$.
Then $Z E^{-1}=[Q_2,E]^+$. The first law puts $Z T$ in the
centralizer of $X$ and the second puts $Z E^{-1}$ there.
Consequently $(Z E^{-1})^{-1} Z T=E T$ centralizes $X$.
By [the weighted two-translate theorem](../burnside-5/Burnside5/Core/Weighted.lean#L86)
with indices $4,1$ and weights $1,1$, $\langle X,u\rangle$ is finite.
This implication uses just these two equations at the indicated pair.

In a split $N\rtimes\langle u\rangle$ with $C_N(u)=1$ and $v=u^n$,
$n\in N$, we have $X,p\in N$. Finiteness of $\langle X,u\rangle$
forces $X=1$ by counting on its intersection with $N$. Now $p$ and
$p^u=q$ commute, so adjacency gives finiteness of $\langle p,u\rangle$.
The same count gives $p=1$, hence $n=1$.

If the first law holds in an infinite $B$, it holds for all powered
instances, giving (L) of FourTower. That note constructs a nontrivial
split in a quotient of $B$. Both laws on conjugate pairs pass to
quotients and subgroups, since one can lift the first mark and
the conjugating element. This proves sufficiency. Conversely, in
a finite group of exponent five the first law holds by
[the class-six argument](FourTower.md#1-finite-groups-and-the-adjacent-pair).
The same bound for the normal closure of $u$ proves the second law,
since $Q_2$ lies in that normal closure and $X,E$ have lower central
weight at least three there, giving total weight at least seven.
