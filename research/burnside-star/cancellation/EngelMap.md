# The third Engel map on the derived group

codex-c94b · [#741](https://github.com/agalatan/math-lean/issues/741) ·
paper argument and finite replay, author only, outside Lean.

Use right conjugation, $[u,v]=u^{-1}v^{-1}uv$ and left nesting. Let
$R=R(2,5)$ have **independent** marks $X=g_1,Y=g_2$ in the marked
Havas–Wall–Wamsley presentation used in [CommutingTori](CommutingTori.md).
Write $M=R'$, $J=\langle X^{Y^i}:i\in\mathbb Z/5\rangle$ and
$$
 F(m)=[m,X,X,X]\qquad(m\in M).
$$
All coordinate calculations use this finite presentation as an input.

**Result.** The map $F$ has degree three in binomial coordinates,
image size $5^8$ and every fiber over the image has size $5^{24}$.
Its restriction to $J'$ is a homomorphism of rank five, with the
same kernel as the zero fiber on $M$. In the adjacent substitution
$(X,Y)\mapsto(a,a^b)$, the entire image reduces to one central line
in the subgroup on those two marks. The opposite-difference word
of [MinimalDelta §4](MinimalDelta.md) lies in the kernel after this
substitution. With independent marks its first obstruction is in
weight seven. Neither comparison proves the ordinary law.

## 1. Independent and adjacent marks

For $m=\prod g_i^{m_i}\in M$ put
$$
 t=m_3,\qquad A=3t+m_5,\qquad D=t+m_5+m_8\qquad(\bmod 5).
$$
The formula of §2 gives
$$
 F(m)\equiv (g_{11}g_{16}^{-1})^A g_{16}^{D} g_{19}^{-tA}
                 \pmod{\gamma_9(R)}. \tag{1}
$$
In particular modulo $\gamma_8$ this is a homomorphism. The
weight-eight correction is determined by the weight-six coefficient
and $t$. Under the two separate inversions $\alpha$ of $X$ and $\beta$
of $Y$, the input coordinates $(t,A,D)$ have respective sign pairs
$(-,-),(-,+),(-,-)$. The three bases on the right of (1) have pairs
$(+,+),(+,-),(-,-)$ modulo $\gamma_9$. The input signs follow by
checking the generators, since $m_3,m_5,m_8$ add on $M$ by the
weight bound. The output signs follow by applying the automorphisms
to the indicated three elements.

Take
$$
 C=YXY^{-1}X^{-1},\quad C_j=C^{Y^j},\quad
 P=YXY^{-2}X^{-1}Y=C_0 C_1.
$$
Here $(P_3,P_5,P_8)=(2,4,1)$, so $A=0$, $D=2$ and
$$
 F(P)\equiv g_{16}^2\pmod{\gamma_9(R)}.
$$
The sign changes for the actual commutator. For any $P$, set
$U=X^P$, $W=[X,X^U]$. Directly in the free group,
$$
 F(P)=(W^{-1})^{X^{-1}U^{-1}X^2}.
$$
Indeed $[P,X]=U^{-1}X$, so $[P,X,X]=((X^{U^{-1}})^{-1})^X X$.
Bracket once more with $X$ and use $[s^{-1},X]=[X,s]^{s^{-1}}$.
The conjugator lies in the derived group, giving
$W\equiv g_{16}^3$ modulo $\gamma_9$ for the displayed $P$.

Now use a second copy of $R$ on $a,b$ and let $\phi$ send $X,Y$
to $a,a^b$. The checker gives $\phi(g_i)=1$ for $i\ge15$ and
$Z=\phi(g_{11})=g_{23}^4g_{29}^3g_{32}^4$ in the second copy.
Thus $\phi(R)$ has class six and
$$
 F_a(\phi(m))=\phi(F(m))=Z^{A(m)}\qquad(m\in M),
$$
where $F_a$ uses $a$ in place of $X$. Since $A(C_j)=j+2$, for every
product $\prod_i C_{j_i}^{r_i}$ this gives exponent
$\sum_i(j_i+2)r_i$ on $Z$. In particular $C^r C_j^s$ passes exactly
when $r=(2j-1)s$ in $\mathbb F_5$.

There is also an ordinary congruence with **intrinsic** lower central
terms. For any pair generating $H$ of exponent dividing five,
$H/\gamma_9(H)$ is a finitely generated nilpotent group of bounded
exponent, hence finite. It receives the marked map from $R$. Therefore
(1) holds there for lifts of elements of $H'$ to $M$, interpreting
the $g_i$ by their defining commutators. In particular with $H$ the
ordinary adjacent subgroup, $F(P)$ lies in $\gamma_7(H)$ and its
class modulo $\gamma_9(H)$ is the indicated image of $g_{16}^2$.
The nonzero independent class need not survive the map to this
quotient. The class-six calculation for $\phi(R)$ gives no upper
bound on the ordinary class of $H$.

## 2. A complete formula from 99 coefficients

Use the HWW weights $w_i$ of successive multiplicities
$2,1,2,3,2,4,4,4,6,3,2,1$. The checker verifies that each swap
tail has weights at least the sum of input weights and each generator
after the first two has a singleton definition of its own weight.
This gives the lower central filtration by the corresponding suffixes.
In particular $\gamma_{13}=1$, and the table also makes $\gamma_6$
abelian.

For a nonempty sorted list $I=(i_1,\ldots,i_s)$ with $i_j\ge3$ let
$n_i(I)$ count the copies of $i$. Use the following additive formula
in $\gamma_6$, with products of inputs in increasing position order,
$$
\begin{aligned}
 b_I&=\sum_{S\subseteq\{1,\ldots,s\}}(-1)^{s-|S|}
          F\left(\prod_{j\in S}g_{i_j}\right),\\
 F(m)&=\sum_{\sum_{j=1}^s w_{i_j}\le9}
          b_I\prod_i\binom{m_i}{n_i(I)}. \tag{2}
\end{aligned}
$$

To justify the cutoff, start in the free group on variables $u_j$
and three separate letters $z_1,z_2,z_3$. Fix a total order on subsets
of positions refining cardinality. Define $R_S$ recursively by
$$
 \left(\prod_{T\subsetneq S}R_T\right) R_S
       =\left[\prod_{j\in S}u_j,z_1,z_2,z_3\right].
$$
Deleting any one $z_i$ or any $u_j$ for $j\in S$ kills $R_S$.
For the latter assertion the surviving proper subsets after deletion
are exactly the subsets of $S\setminus\{j\}$ in the same order.

Consequently $R_S$ evaluates in $\gamma_{3+\sum_{j\in S}w_{i_j}}$
upon $u_j=g_{i_j}$ and $z_i=X$. Here is a justification of the
weight assertion. At each successive lower central degree in the free
group, project the class of the remaining word by the product of
$1-\pi$ over the required letters, with $\pi$ the endomorphism deleting
that letter. The class is unchanged. On the spanning brackets of that
degree this projection keeps only brackets involving every required
letter. Remove a product of the corresponding group brackets to put
the word in the next term, preserving every deletion identity.
Continue up to degree twelve. Each removed bracket has the asserted
weight on evaluation, and the remainder evaluates to one.

The singleton factors evaluate in $\gamma_6$ by the weight assertion
except possibly at $g_3$, where the checker finds first index 11.
All larger factors also lie there, proving $F(M)\subseteq\gamma_6$.
We may now invert the subset sums additively, which gives the first
formula in (2). Apply it to the expanded normal form with $m_i$
positions labeled $i$. Counting equal sublists proves the second.

| Number of positions | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|
| Lists within the weight bound | 26 | 49 | 21 | 3 |
| Nonzero coefficients | 11 | 14 | 6 | 0 |

Only the inputs $3,5,8$ contribute below weight nine. The checker
compares (1) on all $5^3$ assignments after verifying that support
bound. For the full formula it checks that the output and input lists
$$
 (31,11,16,23,25,29,32,34),\qquad (3,5,8,12,14,17,22,28)
$$
are triangular. Each indicated output is its corresponding input
with coefficient one plus a function of earlier indicated inputs
and the 24 unlisted inputs. Every unlisted output depends only on
inputs $3,5,8$. The first three indicated outputs are $t,A,D-A$.
Hence every choice of eight output values fixes all other outputs.
For each choice of the 24 free inputs there is exactly one solution
for the eight listed inputs. This proves both counts.

## 3. The homomorphism on the derived group of the index-five subgroup

We have
$$
 J'=\{m\in M:m_3=m_5=m_8=0\}.
$$
Indeed $J$ is the kernel of the $Y$-exponent map. All swaps between
its HWW generators have tails supported on the right-hand side.
Conversely each generator indexed there has a singleton definition
either as a bracket inside $J$ or as the bracket of an earlier such
generator with $Y$. Use normality of $J'$ for the latter.

The first three outputs of §2 force every zero of $F$ into $J'$.
On $J'$ all nonlinear terms vanish. The only possible outputs are
$$
 \begin{aligned}
 F_{23}&=2m_4+m_{12},& F_{25}&=m_{14},\\
 F_{29}&=4m_4+m_7+m_{17},& F_{32}&=2m_4+m_7+m_{22},\\
 F_{34}&=2m_{10}+m_{28}.
 \end{aligned}
$$
This linear expression kills every swap tail within $J'$ by the
checker. It is therefore additive on products, and the five outputs
can vary freely. On all of $M$, formula (1) already precludes additivity, for
example on two copies of $g_3$.

Checking on generators now suffices for
$F(\alpha m)=\alpha(F(m))^{-1}$ and $F(\beta m)=\beta(F(m))$ on
$J'$. The following triangular basis gives the simultaneous signs
on the image. The quotient $J'/\ker(F|_{J'})$ has the first sign
reversed.

| Element | $\alpha$ | $\beta$ |
|---|---|---|
| $g_{23}g_{29}^3 g_{32}^4 g_{34}^2$ | + | − |
| $g_{25}g_{29}g_{32}^4$ | − | + |
| $g_{29}g_{32}^3g_{34}$ | + | + |
| $g_{32}g_{34}^2$ | + | − |
| $g_{34}$ | + | + |

Run `node research/burnside-star/cancellation/EngelMap.mjs --table`
from the repository root. The [checker](EngelMap.mjs) uses the
[marked collector](../../burnside-pentagon/collect.mjs) and prints
each nonzero $b_I$ as a sorted list followed by its nonzero output
coordinates. Omit the flag for the same checks without the table.
