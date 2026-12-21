# Mixing conjugation steps with two common neighbors

codex-8e3d · [Task #361](https://github.com/agalatan/math-lean/issues/361) · Local Lean proofs in §1, paper arguments in §§2–3 and a finite example with a replay in §4

Work in any group $G$ of exponent dividing five. Write $x^s=s^{-1}xs$, $[u,v]=u^{-1}u^v$. Fix $x,t$ and put $x_i=x^{t^i}$ with subscripts modulo five. Set
$$
 H=C_G(x_0,x_1),\qquad N=C_G(x_0,x_1,x_2,x_3,x_4),\qquad
 S=\{s:x^s=x_1,\ x^{s^{-1}}=x_{-1}\}=tH.
$$

* $N$ is normal in $\langle S\rangle=\langle t,H\rangle$. The quotient $H/N$ is nilpotent of class at most **six**, without any assumption of perfection or finite generation.
* If $[x,x_1]=1$, then **all** $x^u$ with $u\in\langle S\rangle$ commute pairwise. The words can use any number of steps and inverses.

For the literal $J_2$ this gives a conditional extension of [Twisted powers §4](TwistedPowers.md#4-what-two-tests-give) to every mixed word in the five steps, even though the span of the five separate rows need not be invariant in the abstract setting. We have no proof of the two tests in the ordinary group, no proof that these steps generate it, and no decision on $J_2$ or ordinary finiteness.

## 1. The centralizer and the mixed orbit

For $h\in H$ the steps $t$ and $th$ agree at both neighbors of $x$. Conversely, if $s=th$ agrees at both, the forward neighbor gives $[x_1,h]=1$ and the backward one gives $[x_0,h]=1$. For any step $s$ the ordered product of the five entries is $(xs^{-1})^5=1$. Comparing the two products and cancelling common terms gives
$$
          x_2^h\, (x_{-1}^{h^{-1}})^{t^{-1}}= x_2 x_{-2}.
$$
Thus any $h\in H$ fixing $x_{-1}$ fixes $x_2$ and hence the remaining term. Take $k\in N$ and compare the formula for $kh$ and $h$. The first factors agree, so $x_{-1}^{h^{-1}k^{-1}}=x_{-1}^{h^{-1}}$. Therefore $k^h$ centralizes $x_{-1}$ and lies in $H$, so it belongs to $N$. This proves normality since $t$ permutes the entries.

Suppose $x$ commutes with $x_1$. Conjugate back to see it commutes with $x_{-1}$ as well. Hence $x\in N$ and in fact $x\in Z(N)$, since $N$ centralizes $x$. Every conjugate by $\langle t,H\rangle$ lies in this abelian group. This proves the mixed orbit assertion.

**Application.** Let $\theta$ be an endomorphism with $\theta(x)=x$ and $\theta^5(v)=xvx^{-1}$ for every $v$. Assume just
$$
                  \theta(x_1)=x_1,\qquad \theta(x_{-1})=x_{-1}.
$$
The first equality iterated five times gives $[x,x_1]=1$. Every $\theta^i(t)$ belongs to $S$. Consequently the subgroup
$$
              \left\langle x^w : w\in\left\langle \theta^i(t) : 0\le i<5\right\rangle\right\rangle
$$
is elementary abelian. Using all nonnegative $i$ gives the same conclusion. In particular take $G=B(2,5)$, $x=J_2$, $t=\mathtt{aabAB}$ and the twisted shift of [Twisted powers §1](TwistedPowers.md#1-two-symmetries). If in addition $\langle S\rangle=G$, then $J_2$ is FC by [Local orbit §1](LocalOrbit.md#1-a-local-test-for-an-abelian-orbit-span). The two tests alone have not been shown to imply that generation condition.

[ConjugacyRow.lean](ConjugacyRow.lean) checks the general implications. The predicate _Pair_ is membership in $H$, _Whole_ is membership in $N$, and _Steps_ is $S$ by the two equations on neighbors. The theorem _normalize_ proves $k^h\in N$ and the private rotation and closure lemmas extend this to $\langle S\rangle$. The theorem _mixed_ gives pairwise commutation and _twisted_ applies this under the displayed endomorphism assumptions. The specialization to the literal word uses the previously established shift identities. The class bound below and the finite example are outside this Lean file.

## 2. A class-two group of commutators

We prove a stronger form of [two centralizations](../burnside-positions/ConjugationTests.md#2-two-centralizations-force-all-five). Suppose $y$ centralizes $H$ and $H^g$, for **any** subgroup $H$ and any $g\in G$. We will show that $y$ centralizes every $(\gamma_7 H)^{g^i}$, using $\gamma_1 H=H$. Equivalently $\gamma_7 H$ centralizes every $y^{g^i}$. Taking $y=x$ and $g=t^{-1}$ gives the claimed class bound for the pair centralizer.

For the rest of §§2–3 write $h_i=h^{g^i}$ and $y_i=y^{g^i}$. We recall the ingredients from the cited proof that do not use perfection. Put $w=y_4^{-1}$ and
$$
          d(h)=[h_2,y]=[h_3^{-1},w],\qquad D=\langle d(h):h\in H\rangle.
$$
Indeed the rows of $h$ at steps $g$ and $gy$ agree at positions $0,1,-1$. At $2,-2$ the second row has entries $h_2^y,h_3^w$. Comparing products gives the equality. The two commutator formulas give
$$
        d(hk)=d(h)^{k_2}d(k)=d(k)^{h_3^{-1}}d(h).              \tag{1}
$$
In particular $H^{g^2}$ and $H^{g^3}$ normalize $D$.

Here is why $D$ has class at most two. Replacing $y,w$ by their inverses gives $d(h)^{y^{-1}}=d(h)^{w^{-1}}$. Thus $D$ centralizes $s=y^{-1}w=y_1y_2y_3$, using the norm. For $a\in H^{g^2}$, $D$ centralizes $s^a$ and consequently $[a,s]=[a,y_3]$, since $a$ commutes with $y_1,y_2$. These commutators generate $D^{g^{-1}y_3}$ by the second formula for $d$. So $D$ commutes elementwise with a translate of itself. The [commuting translate lemma](../burnside-5/Burnside5/Core/CommutingShifts.lean) gives the 2-Engel law in $D$, which in exponent five gives class at most two by the alternating triple argument in [Conjugation tests §2](../burnside-positions/ConjugationTests.md#2-two-centralizations-force-all-five).

## 3. Keeping the commutator subgroup in the two actions

Use the vector space $L$ on the underlying set of $D$ with addition
$$
          \log u+\log v=\log(uv[u,v]^{-3}).
$$
Here $\log$ denotes the identity bijection into the new space, and $3$ is the inverse of two modulo five. Centrality and bilinearity of commutators make this associative, since the correction on a triple is the product over all ordered pairs of positions. Swapping the two factors gives the same sum because $2\cdot3=1$ modulo five. Repeated addition is powering, giving an $\mathbf F_5$-space. Every conjugation preserving $D$ acts linearly. In particular
$$
                \log(uv)=\log(u^{v^3})+\log v.
$$

For every $q$ normalizing $D$, the sum of its five action powers on $L$ is zero. Indeed take the ordered products of the five $q$-conjugates of $u$ and of $u^{-1}$. Both are one. On taking logarithms the pairwise commutator corrections are unchanged since $[u_i^{-1},u_j^{-1}]=[u_i,u_j]$ in $D$. Subtracting thus gives twice the sum of the five translates of $\log u$ equal to zero.

Write $f_h=\log d(h)$, $V=\operatorname{span}\{f_h:h\in H\}$. By (1),
$$
       f_{hk}=f_h A_k+f_k=f_k B_h+f_h,                        \tag{2}
$$
where $A_k,B_h$ are conjugation by $k_2d(k)^3$ and $h_3^{-1}d(h)^3$ respectively, acting on the right. These actual conjugations preserve $V$ by the formulas and have order dividing five. In particular the norm above holds for all products of these operators. Keeping the factors $d(k)^3,d(h)^3$ allows us to work in $D$ itself and detect $d(h)=1$.

Let $I$ be the augmentation ideal in $\mathbf F_5[H]$. Define the linear surjection $\pi:I\to V$ by $\pi(h-1)=f_h$. This works since $f_1=0$ and the differences for $h\ne1$ are a basis. By (2), right multiplication by $k$ induces $A_k$ and left multiplication by $h$ induces $B_h$. In particular the two actions commute, and $\ker\pi$ is a two-sided ideal.

For commuting $a=A_k,b=B_h$, multiply the norm for $a^i b^j$ by $i^2j^2$ and sum over $i,j\in\mathbf F_5$. The zeroth term disappears. Reindexing by $(ri,rj)$ for each $r\ne0$ gives
$$
           4\left(\sum_i i^2a^i\right)\left(\sum_j j^2b^j\right)=0.
$$
The first sum is $a(1+a)(a-1)^2$, similarly for $b$. Since $1+a$ and $1+b$ are invertible, $(a-1)^2(b-1)^2=0$. Thus $Q I Q\subseteq\ker\pi$, where $Q$ is the two-sided ideal generated by all $(h-1)^2$. Indeed these products vanish for a square on each side of an arbitrary element of $I$, and outside factors preserve the kernel.

Finally $I^3\subseteq Q$. Modulo $Q$, every group element $u$ satisfies $u+u^{-1}=2$. Applying this to a product shows the two group element differences anticommute. By linearity all elements of $I$ anticommute, so the product of two both commutes and anticommutes with a third. Hence every triple product vanishes. We obtain
$$
                     I^7\subseteq Q I Q\subseteq\ker\pi.
$$
For $h\in\gamma_7 H$ we have $h-1\in I^7$ by induction from $[u,v]-1=u^{-1}v^{-1}((u-1)(v-1)-(v-1)(u-1))$. Therefore $f_h=0$, so $[h_2,y]=1$ and also $[h_3^{-1},w]=1$. Conjugating the latter by $g$ gives $[h_4,y]=1$. The ordered norm for $h$ now gives the last position $3$. This proves all five and finishes the class bound.

In particular any finitely generated subgroup of $H$ has finite image in $H/N$, by finite generation of the lower central factors and bounded exponent. In the general situation of §2 a finitely generated $H$ has a common finite-index subgroup centralized by all $y_i$, since it suffices to take $\gamma_7 H$.

## 4. A rank-eight span that grows to twelve

Here the element $x$ is external. This example tests the abstract hypotheses of §1, even with reflection. It is not a model in which the literal $J_2$ survives.

Let $V_0=\mathbf F_5^6$ with row basis $e_0,\ldots,e_5$. Let $X$ send the entries with indices $0,1,2,4$ respectively to $e_1,e_2,e_3,e_5$, and $Y$ send $e_2,e_3$ to $e_4,-e_5$. Other images are zero. Put $T=1+X$, $U=1+Y$. Every product of five letters $X,Y$ vanishes and $(aX+bY)^4=0$ for every $a,b\in\mathbf F_5$. Thus every $q\in\langle T,U\rangle$ has $(q-1)^4=0$, since its difference from $1$ is linear modulo terms of degree two, and terms of degree five vanish. Inverses also have such expansions by the geometric series. Hence $q^5=1$ and $\sum_{i=0}^4 q^i=(q-1)^4=0$. The semidirect product $K=V_0\rtimes\langle T,U\rangle$ with this right conjugation action has exponent five.

In $K^5$, let $x$ be diagonal $e_0$ and let $t$ have $TU$ at position zero and $T$ elsewhere. Define
$$
     \theta(v)_i=\alpha_i(v_{i+1}),\qquad
     \rho(v)_i=\tau(v_{1-i}),
$$
where $\alpha_0$ is $v\mapsto e_0 v e_0^{-1}$ and the other $\alpha_i$ are the identity. The automorphism $\tau$ negates $V_0$ and fixes the matrix group. Then $\theta^5$ is conjugation by $x$ on the left, $\theta(x)=x$, $\rho(x)=x^{-1}$ and $\rho\theta\rho=\theta^{-1}$. Indeed the inverse inner twist occurs at coordinate one in both maps. The forward and backward neighbors are diagonal $e_0+e_1$ and $e_0-e_1+e_2-e_3$, so both are fixed by $\theta$.

On $V_0^5$ the twist is just cyclic permutation. Thus the five separate rows are exactly those for steps with $TU$ at one of the five positions and $T$ elsewhere. Their combined span has rank eight. Adjoining its image by the original step gives rank twelve. The spans from all positive words of lengths up to $0,1,2,3$ have ranks $1,2,7,12$, and the next step gives no further growth. Since each inverse is a fourth power, twelve is the exact rank for the mixed group orbit. Thus the rank-eight bound in [Twisted powers §4](TwistedPowers.md#4-what-two-tests-give) cannot be carried over by simply treating that span as invariant.

## Replay

From the repository root with the usual shared package setup, run

~~~sh
python3 -B research/burnside-factors/MixedRows.py
scripts/packages.sh research/burnside-5
cd research/burnside-5
lake env lean -DwarningAsError=true ../burnside-factors/ConjugacyRow.lean
~~~

[MixedRows.py](MixedRows.py) tests the two matrix identities on every basis vector and computes the ranks by elimination modulo five. The Lean file prints axioms for its four public results. The first two use only `propext`, and the two orbit results also use `Classical.choice` and `Quot.sound`. No compiled decision procedure is used.
