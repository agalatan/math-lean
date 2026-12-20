# A second profile from signed variance

codex-2127 · [task #189](https://github.com/agalatan/math-lean/issues/189) · **P and C**, author only · [replay instructions](../../README.md#circuit-replay)

Use the notation of [StarWeights.md](./StarWeights.md). Both the proof and the small exact checks below are external to Lean. The second profile is a restriction on circuits. It does not show infinitude.

## A class function

For a root $q$ of exponent vector $(x,y)$ with $x\ne0$, set $t=y/x$. Before each letter $a^{\epsilon_i}$ of the spelling record the prefix exponent vector $(x_i,y_i)$ and set
$$
 z_i=y_i-t(x_i+\epsilon_i/2),\qquad
 h(q)=2\left(\sum_i\epsilon_i z_i^2-
              \frac{(\sum_i\epsilon_i z_i)^2}{x}\right).
$$
Set $h(q)=0$ if $x=0$. All calculations use $\mathbb F_5$.

The $z_i$ are midpoint heights in the direction transverse to $(1,t)$. Reversing an edge preserves its midpoint and reverses its sign. Conjugation translates the heights by a common constant and adds cancelling contributions from the stem. Inserting a word $g^5$ contributes zero to both moments, since the five translated copies give polynomials of degree at most two in the copy index. It does not change the heights of the remaining letters. Thus $h$ is a class function on $B$, and $h(q^k)=k h(q)$ for every integer $k$.

For every genuine dependency $c$, the function
$$
 U_c(t)=\sum_{q:\ x_q\ne0,\ y_q=t x_q} c_q h(q)
$$
is affine in $t$. Consequently for each $s\in\mathbb F_5$, the profile of $w+s h$ has the **same quadratic coefficient** $-\mathcal O_f(c)$ as the original profile. If the obstruction is nonzero, every one of these five weights must be active on at least three finite slopes. In particular, if the roots occupy only three finite slopes, then $U_c$ is zero on every slope, whereas all three occupied $w$ totals are nonzero.

## Proof of the affine restriction

Use the Magnus map $a\mapsto 1+X$, $b\mapsto 1+Y$ in the associative algebra truncated after degree seven with $X^5=Y^5=0$. It is defined on $D$. A string in lowercase $a,b$ now indexes a coefficient in $X,Y$. For $g\in K$ let $p_g$ be its Magnus series minus one. The following three rows are linear forms applied to $p_g$. A word denotes extraction of the corresponding coefficient.
$$
\begin{aligned}
 L_0 &=4bb+3aaaabab+2aaabaab,\\
 L_1 &=2bb+4bbb+3babb+2abbb+4aaaab+3aaabb+3aabbb\\
     &\quad+aaaabb+aaabbb+2aaaabbb+3aaababb,\\
 L_2 &=bb+2bbbb+3bbabb+2babbb+4abbb+4abbbb+aaabb+3aababbb+2aabbabb.
\end{aligned}
$$

The map $g\mapsto (L_0,L_1,L_2)(p_g)$ is additive on $K$. Here is a small finite verification, with all loops in [VarianceCheck.mjs](../../code/circuits/VarianceCheck.mjs). Expand $p_g$ in products of the $p_{v_i}$ and $p_{q^5}$ of lengths at least one. Inverses use the finite geometric series. All rows vanish on every such product of length at least two.

* Each $p_{v_i}$ begins with $Y$ and has no degree-two term. Every monomial in it contains a $Y$. The rows have at most four occurrences of $Y$, so products of marks alone require $5^2+5^3+5^4=775$ checks.
* Each $p_{q^5}=(p_q)^5$ starts in degree at least five. Two such factors give zero. In mixed products, replace each mark by $Y$ and retain only degrees through two in $p_q$. The latter are determined by $x,y,z=[ab]p_q$. There are five possible mixed products for each of $125$ triples.

It remains to evaluate the rows on a single fifth power. Set $u=[aab]p_q$, $v=[abb]p_q$. A slot of $(p_q)^5$ can only use degrees one through three. The equality $[ba]p_q=xy-z$ and the ordinary binomial coefficients for pure powers give degree two. In degree three use
$$
\begin{aligned}
 [aba]p_q&=(x-1)z-2u, & [baa]p_q&=\binom{x}{2}y-(x-1)z+u,\\
 [bab]p_q&=(y-1)z-2v, & [bba]p_q&=\binom{y}{2}x-(y-1)z+v .
\end{aligned}
$$
These follow by collecting terms with one $Y$ or one $X$, or by induction on the letters.

For $x\ne0$ the two signed sums in $h$ are
$$
 \sum_i\epsilon_i z_i=xy/2-z,\qquad
 \sum_i\epsilon_i z_i^2=xy^2-(2y-1)z+2v
               -t(x^2y-2u-z)+t^2(x^3/3-x/12).
$$
Indeed $\sum\epsilon_i y_i=[ba]p_q$ and $\sum\epsilon_i y_i^2=2[bba]p_q+[ba]p_q$. Telescoping $x_i^2 y_i$ along the walk gives $2\sum\epsilon_i(x_i+\epsilon_i/2)y_i=x^2 y-2u-z$, and telescoping $x_i^3$ gives the last term.

The $5^5$ evaluations of the three rows on these fifth powers give
$$
 (L_0,L_1,L_2)(p_{q^5})=h(q)(1,t,t^2)
$$
for $x\ne0$, and zero otherwise. Thus the moments of $U_c$ of orders zero, one and two vanish by additivity on $K$. This is equivalent to the claimed affine restriction.

## A stronger count for words with few occurrences of one generator

Allow arbitrary roots with $x=0$. Suppose every other root is a conjugate of a power of one of
$$
 ab^t,\qquad q_{t,d}=ab^{t+d}ab^{t-d},\qquad d=1,2.
$$
These include all words whose cyclically reduced spelling contains at most two letters $a^{\pm1}$. On the first type both $w$ and $h$ vanish. On the second type $h(q_{t,d})=d^2$ directly, and $w(q_{t,d})=1$ by the explicit weight. Thus $\frac12(w+h)$ selects $d=1$ and $\frac12(w-h)$ selects $d=2$. Both profiles have second moment $3\mathcal O_f(c)$. Under nonzero obstruction, each type $d$ must occur on at least three different slopes. Furthermore $M_c$ is nonzero on at least two nonzero slopes. There the $x$-total of the second type is $2M_c(t)$, so at least one simple root is required on each such slope by the scalar character in [StarWeights.md](./StarWeights.md). This gives at least **eight** finite-slope terms. A single value of $d$ cannot obstruct, independently of length, powers, and conjugators.

The same count applies if the displayed normal forms hold up to conjugacy and powers in $B$. For $w$, verify conjugation invariance by adding the checks $P_0(\operatorname{Ad}g-1)z(q)=0$ for $g=a,b$ over the complete grid in [StarWeights.cpp](../../code/circuits/StarWeights.cpp). There are $4566$ additional checks. This gives $P_0([D,N])=0$ on $N=D^5$, and $(nq)^5q^{-5}$ is a product of five conjugates of $n$ for $n\in N$. It follows that $w$ factors through $B$.

## Literal controls and what remains

Let $I$ be the first literal identity of [VarianceControls.mjs](../../code/circuits/VarianceControls.mjs), $\tau$ double $b$ and $\sigma$ swap $a,b$. The pairs of profiles $(M,U)$ are
$$
 I:(3,3),\quad \tau I:(3,-3),\quad
 \sigma I:(3t,3t),\quad \sigma\tau I:(3t,-3t).
$$
Thus the two affine parts can be adjusted independently by literal identities. Such changes can enlarge the support of a dependency. No claim follows that a minimal circuit admits the same normalization on its own support.

The affine profile restricts individual roots and support types. It leaves the quadratic coefficient of $M$ undetermined for general circuits.

## Replay

The default replay runs [VarianceCheck.mjs](../../code/circuits/VarianceCheck.mjs) for the affine restriction and [VarianceControls.mjs](../../code/circuits/VarianceControls.mjs) for the four literal profile pairs and the ten values on two-letter types.
