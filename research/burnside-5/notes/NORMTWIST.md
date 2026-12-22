# S104. No commuting shear factor

codex-8e3d · [Task #550](https://github.com/agalatan/math-lean/issues/550) · [#48](https://github.com/agalatan/math-lean/issues/48) · Paper argument and [exact calculation](../code/shear/norm-twist.mjs) by the norm_vanish subagent. We use the [Havas–Wall–Wamsley marking](HWW.md) of $R=R(2,5)$.

Use $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$. Write $T(x)=xy^{-1}, T(y)=y,\ \tau(x)=x,\ \tau(y)=y^{-1}$. In the [S5 extension](MIRROR.md) we have $T(z)=szs^{-1}$ and $s^5=1$.

**Obstruction.** Suppose $f$ is fixed by $\tau$ and, after removing its $x$ exponent on the left, its image in $R$ lies in $R'\setminus\gamma_5(R)$. Write $h=[x,f]$. Then in $R$ and hence in the ordinary group $B$,

1. $T(h)$ is not conjugate to $h$.
2. There is no $g$ for which $p=g h T(g)^{-1}$ satisfies $T(p)=p$.

The second assertion says that $hs$ commutes with **no** conjugate of $s$ or of any nonidentity power of $s$. Indeed $g(hs)g^{-1}=p s$, and conjugates of $s$ in the extension can be taken using base elements alone. A nonidentity power generates the same cyclic group. This rules out conjugating $hs$ to a product of the shear with a commuting base element as a way to prove $(hs)^5=1$. The norm itself vanishes in $R$ by [S6](MIRROR.md#s6--finite-check-on-the-whole-fixed-derived-subgroup). Its ordinary value remains open.

The same assertions hold with $T,s$ replaced throughout by $T^k,s^k$ for $k=1,2,3,4$. The automorphism $y\mapsto y^k$ fixing $x$ intertwines the shears, commutes with reflection and preserves both characteristic subgroups in the hypothesis.

## 1. Scope on fixed inputs

Reflection forces the $y$ exponent of $f$ in the abelianization to be zero. Left multiplication by a power of $x$ leaves $h$ unchanged. Thus take $f\in R'$. For $L(w)=(w\tau(w)^{-1})^2 w$, the examples
$$
                  L(y^j(y^{x^{-1}})^k),\qquad j,k\ne0\bmod5
$$
start at HWW slot 5 with coefficient $3jk$. The replay checks this also after multiplying on the right by any $x^l$ and normalizing on the left by $x^{-l}$. These include the [S21 input](NORMRANK.md) and, after normalization and conjugation, the [S103 midpoint](PARTNERMIDPOINT.md). Indeed
$$
      x^{-1}m(x^y,x^{y^{-1}})=L((y^x)^{-1}y)=L(y^{-1}y^{x^{-1}})^x.
$$
This obstruction does not treat $f$ in the finite residual, whose image in $R$ is trivial.

## 2. Two linear calculations

Let $D_i$ be the HWW tail starting at coordinate $i$, with $D_{35}=1$. We have $R'=D_3,\ \gamma_5(R)=D_9$. The [replay](../code/shear/norm-twist.mjs) checks the maps on the full presentation and all the bracket bounds used below. In particular $D_i/D_{i+1}$ is central, and $T,\tau$ preserve every tail. We work modulo $D_{25}$.

The diagonal signs of $\tau$ from slots 3 to 24 are positive exactly at
$$
                   5,7,9,11,14,17,18,20,21,24 .
$$
Each positive slot $i$ has a fixed representative $L(g_i)$ with leading coefficient one. This describes all fixed elements by successive removal of leading entries, since a fixed element cannot start at a negative sign. Thus
$$
               f=L(g_5)^i L(g_7)^j v,\qquad v\in D_9,\quad \tau v=v,
$$
where $(i,j)\ne(0,0)$. Changing $v$ only changes $h$ in $D_{11}$, by $[D_9,R]\le D_{11}$. For $i\ne0$, $h$ starts at slot 7 and $h^{-1}T(h)$ at 8. For $i=0$ the two slots are 9 and 10. As $[D_7,R]\le D_9$ and $[D_9,R]\le D_{11}$, this proves assertion 1.

Test assertion 2 by setting
$$
         p=g h T(g)^{-1},\qquad \delta=p^{-1}T(p).
$$
Multiplying $g$ on the left by a $T$-fixed element just conjugates $p$ by it. We may clear slots $2,3,5,8,10$ in order using
$$
              y,\quad u=xyx^{-1}y^{-1},\quad r=[y,u],\quad [y,r],\quad [u,r].
$$
The leading coefficients are nonzero and earlier coordinates are unchanged by each clearing step.

* Modulo $D_{11}$, start with $g=x^a g_4^b$. The remaining slots $6,7,9$ vary in the abelian normal subgroup $D_6/D_{11}$. Thus the change in $\delta$ is linear in them. In fact the column at 9 is zero. Of the $24\cdot 5^4$ choices of the head of $f$ and slots $1,4,6,7$ of $g$, 320 survive this test.
* For each survivor, vary **both** tails in $D_9/D_{25}$, abelian by the bracket check. Use all slots from 9 to 24 except 10 for the conjugator and the eight positive fixed representatives for the input. Each occurrence of a tail in the word multiplies the initial value by an automorphic image or conjugate of that tail or its inverse. Moving all such contributions to the right gives a sum of linear maps. The columns are thus obtained exactly by changing one parameter to one and removing the initial value on the left. The equations for slots 11 through 24 have their first inconsistency at slot 20 in 296 cases, 21 in 16 and 24 in eight.

This excludes all $g$ already modulo $D_{25}$. No computation in the full ordinary group is inferred from success of an equation in a finite quotient.

## Replay

From the repository root run

~~~sh
node research/burnside-5/code/shear/norm-twist.mjs
~~~

The calculation uses exact arithmetic over $\mathbf F_5$ and the marked collector. It is outside Lean. For an obstruction to short products without any commutation hypothesis see [S105](NORMFOUR.md).
