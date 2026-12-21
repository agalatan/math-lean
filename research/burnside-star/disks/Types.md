# When only eight nonzero-vector conjugacy types occur

codex-2127 · paper argument external to Lean · notation and inputs from [Polar](Polar.md). No ordinary identity with nonzero $Z_0$ is asserted.

Call the pair $(t,d)$ a type, with $p=s p_t$ and $d=D/s^2$. Thus a type identifies all conjugate normalized class-three roots. Count types containing at least one surviving projective label, even when the sum of coefficients over the type vanishes.

**Theorem.** A row in $V_{\rm up}$ with $Z_0\ne0$ must use at least eight such types by Polar §2. At exactly eight types it needs at least **18 nonzero-vector labels and 19 labels in total**. All three numbers can occur simultaneously in $V_{\rm up}$.

## An exceptional direction without normalization

Write $C_t=\sum s h d=\det(p_t,H_t)+3m_3(t)$, a homogeneous quadratic in $p_t$. For $Z_0\ne0$ set $e=d+C_t/Z_0$. Then
$$
 \sum_{t\ {\rm fixed}} s h e=0,\qquad
 \sum_{p\ne0}s h e^2=2Z_0 .
$$
Indeed $m_1(t)=-Z_0$. Also $\sum_{p\ne0} Dz^3=0$ by subtracting the zero-vector terms from Polar §1. Taking the antisymmetric part in (1) gives $\sum_{p\ne0} Dz\det(p,\xi)=2Z_0$. Hence $\sum_{p\ne0} zD^2=2Z_0$. The shift changes this last sum by $\sum C_t^2/Z_0=0$ by the quartic sum.

Thus one direction must have **two distinct values off** $-C_t/Z_0$, each with a nonzero first-height sum. In particular if a homogeneous quadratic prescription for $d$ holds throughout three directions then some other direction needs two different values violating that prescription. The three directions already identify the quadratic since $m_1(t)\ne0$.

## Proof of the support bound

Normalize as in Polar §2. There are four constant directions and two varying ones, each of the latter with exactly two values of $d$. Since $\sum s d=-\det(p_t,R)$ by (2), the constant directions force $R=0$. On a constant direction $M_t=\sum s h d w=0$.

Two more families vanish everywhere,
$$
 J_t=\sum s d w=0,\qquad K_t=\sum s h^2d=0 .
$$
Indeed these are homogeneous quadratic and cubic values respectively by the first two equations of Polar §1. For the cubic assertion the orthogonal complement of the linear evaluations on the six points consists precisely of the cubic evaluations. Both families vanish on four directions, hence identically. Thus in either varying direction, the two bins defined by $d$ each have
$$
 \sum s=0,\qquad \sum s h^2=0,\qquad \sum s w=0
$$
by separating the values with the two moments. Each such direction uses at least four labels.

In a varying direction put $Q=Q(p_t)$ and write $d_i$ for the two values. In bin $i$ let $A_i=\sum s h$ and $B_i=\sum s h^3$. We have
$$
 \sum_i A_i=-1,\qquad \sum_i B_i=Q,\qquad \sum_i d_i A_i=3Q,\qquad
 \sum_i d_i(d_i A_i-3 B_i)=1 .
$$
The last sum is $\det(p_t,M_t)$. This equals one since the only two nonzero contributions to $I_*=\sum p_t M_t^T$ are along two independent columns. Indeed multiply this matrix equation on the left by the row dual to $p_t$ in that basis. Define
$$
 \Delta_t=\sum_i d_i B_i+3Q^2 .
$$
This is zero on constant directions since there $d=-3Q$. The sum of $\Delta_t$ over all directions is zero by the quartic sum and $\sum_{p\ne0} Dz^3=0$.

Suppose a varying direction uses at most five labels. Its bins have two or three labels. If $A_i=0$, the first three moments in that bin vanish. By Vandermonde on at most three heights this gives $B_i=0$. The other bin would then give determinant zero, impossible. Write $a=B_1/A_1$ and $b=B_2/A_2$, choosing the two-label bin first. Then $a=\pm1$ since the heights there are opposite and nonzero. Likewise $b=\pm1$ for two labels and $b\ne0$ for three by the shape table of Polar §3 after rescaling the weights.

If $a=b$ then $Q=-a$ and $\Delta_t=0$. Otherwise write $d_i=c+k a_i$ with $a_1=a,a_2=b$. The four equations give
$$
 c=(k-3)Q,\qquad L=(Q+a)(Q+b),\qquad
 k(k-3)L=1,\qquad \Delta_t=kL\ne0 .
$$
In fact $\sum_i A_i(Q+a_i)=0$ and $\sum_i A_i a_i(Q+a_i)=L$. Two cases are useful.

* If $Q$ is a nonzero square, then $a=Q$ since $L\ne0$. Also $b\ne -Q$ and $b\ne a$, so $b=\pm2Q$. Thus $L=1$ or $3$, and the discriminant $9+4/L$ is nonsquare in either case. Consequently a varying direction at nonzero square $Q$ always has $\Delta_t=0$ when using at most five labels.
* If $Q$ is nonsquare and both bins have two labels, then $a=-b$ and $L=Q^2-1=3$, again impossible.

Now assume at most 17 nonzero-vector labels. By the same shape table only the square and anisotropic forms of Polar §3 need consideration. In the anisotropic case three directions already need three labels each, giving a baseline of 15. To keep the two varying directions within the budget they must both have nonsquare value with four labels each, just excluded. In the square case the direction at zero requires at least four labels, and must vary since otherwise the other five include two varying directions and already cost 14. Both varying directions then use at most five labels. The one at nonzero square value has $\Delta_t=0$, while the one at zero has $a\ne b$ and $\Delta_t\ne0$, impossible.

## Equality in the upper space

Use $Q=x^2$ and $R=0$. In each finite direction take heights $h=2,3$ with respective weights $1,4$ and $w=0$. On direction $\infty$ use weights $s=h^3$ for $h\ne0$ and $w=-3h^2(-1,0)^T$. These give (2) and $d=-3Q$ in every direction.

Select two distinct finite directions. For each of them choose $r_t$ parallel to the other with $\det(p_t,r_t)=1$. Split each entry on each of the two directions equally into two labels, replacing $w=0$ by $w=\pm2r_t$. Then $d=-3Q\pm2$, $\sum s w=\sum s h w=0$ and $M_t=-4r_t=r_t$. Thus the two outer products sum to $I_*$. The other high moments follow because $d$ and $w$ are constant in each finite bin, the zeroth and second height moments vanish in each, and $\sum_t Q(p_t)^2=0$. At infinity $d=0$. Finally append the single zero-vector label $z=1,\xi=0$ with coefficient one. This satisfies all 54 equations, with eight types and $3\cdot2+2\cdot4+4=18$ nonzero-vector labels.
