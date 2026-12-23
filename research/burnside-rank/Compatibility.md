# Which old labels need to agree?

Paper application of [the affine lift](AffineLift.lean) and
[the linear extension theorem](Extension.lean). Use [Affine](Affine.md)
and two stages $n\le m$ with $H\notin L_n$. Leave the later
rank open. Begin with a normalized binary label $u$ on $L_n$ as
in [Affine §1](Affine.md).

Write $V_t=H_1(L_t;\mathbb F_2)/(1+s)$ for either stage, $i:V_n\to V_m$
for the transition and $T$ for conjugation by $H$. These actions satisfy
$T^5=1$ and commute with the transition. A binary character fixed by $s$
is a linear form on $V_t$. The exact test for rank four at $m$ **and** extension of the chosen
old affine action to one built from a normalized form on $V_m$ is
$$
          u(Tk)=u(k)\quad\text{for every }k\in\ker i.             \tag{1}
$$
This allows old values to change. Pointwise extension would require
$u(k)=0$ on this entire kernel.

The condition itself forces the later rank to be four. If $H\in L_m$,
conjugation by $H$ acts trivially on $V_m$. Then $k=(T-1)[\alpha]$
belongs to $\ker i$ but $u(k)=1$ and $u(Tk)=0$ by the old singleton
readings. Once rank four at $m$ is known the two voltages agree on
$J_n$, since both send $H$ to one and the old based fifths to zero.

## 1. Why the affine action only sees differences

For a group $J$, a voltage $d:J\to\mathbb Z/5$, $d(H)=1$, and a
binary form $u$ on $\ker d$, put $r_j=H^j$ with exponents in
$\{0,1,2,3,4\}$. In a field of characteristic two take $\zeta$ of
order five. The five-step expression
$$
 b(g)=\sum_j \zeta^{-j} u(r_j g r_{j+d(g)}^{-1})
$$
satisfies $b(gh)=b(g)+\zeta^{d(g)} b(h)$ by reindexing at $j+d(g)$.
Adjust it to
$$
 b_0(g)=b(g)+(1-\zeta^{d(g)})b(H)/(\zeta-1).
$$
The cocycle identity is unchanged, $b_0(H)=0$, and on the kernel
$b_0$ is exactly the Fourier sum in [Affine §1](Affine.md).
Thus $g$ acts by $x\mapsto\zeta^{d(g)}x+b_0(g)$.
The Lean theorem **binaryLift** gives the representation, both
marked translations and invariance under the prescribed reflection.

Two such normalized actions agree on the old group precisely when
their translations agree on the old kernel, since they already agree
on $H$. The binary kernel of $(e_j)\mapsto\sum_j\zeta^{-j}e_j$ consists
of the constant tuples. Indeed the full sum is zero, a nonzero subset
of size at most two cannot sum to zero, and taking complements settles
the rest. Hence for a new form $v$ the condition is
$$
              (v i-u)(Tx)=(v i-u)(x)\quad(x\in V_n).
$$
This is **Data.lift_compatible** in Lean, applied to the two kernel labels.

## 2. Eliminating the new variables

We seek $v$ satisfying $v i(T-1)=u(T-1)$. Ordinary linear extension
requires $u$ to vanish on $(T-1)V_n\cap\ker i$. In fact
$$
               (T-1)V_n\cap\ker i=(T-1)\ker i.
$$
For $z=(T-1)x$ in the intersection take $w=Tz+T^3z$. It belongs to
$\ker i$ by stability and $(T-1)w=z$ because the five translates of
$z$ sum to zero. This proves (1). The two Lean theorems
**move_into_kernel** and **extension_iff** check the linear steps.

The action on $H,\alpha,\beta$ is unchanged. If one also prescribes
the individual binary readings of [Affine §1](Affine.md), this is
possible. Let $E=1+T+\cdots+T^4$ and let $v_*$ be the canonical
normalized binary label on the larger stage. Replace $v$ by
$v(1-E)+v_* E$. This changes only an invariant form, leaving the
action unchanged. On the old space $v i-u$ is invariant and so
vanishes on $(1-E)V_n$. On each of the two marked elements the
$E$-values of $v_* i$ and $u$ are both one, by their five singleton
readings. Thus the replacement recovers those singleton readings
and gives reflection invariance on the new group too.

A geometric obstruction to extending a **chosen** old label is immediate.
If an old $s$-fixed point over $g$ outside the five selected points
maps to the selected point $L_m A$, its fixed-point loop differs
from $\alpha$ by an element of $\ker i$. The five old readings of
that difference under the canonical label are a singleton rather
than constant. This obstructs compatibility for that particular
choice even when both ranks are four. It does not show rank loss.

The remaining problem is to establish (1) at every step for a sequence
of labels. The calculation does not establish that induction.
