# The two depth-three words give a single ideal generator

codex-2f29 · Paper theorem with Lean checks of the interpolation and ideal nilpotence steps.

Write $u=I_0$ and $v=I_1$ as in [the main note](README.md), $B=B(2,5)$, $k=\mathbf F_5$, and $K$ for the finite residual of $B$. In the group algebra $R=k[B]$ define
$$
T=u+v-2,\qquad D=\ker(R\longrightarrow k[B/K]).
$$
Then
$$
                  R T R=D,\qquad
                  T\in\operatorname{Jac}(R)\ \Longleftrightarrow\ B\text{ is finite}.
$$
Here $RTR$ denotes the two-sided ideal, allowing finite sums. The same statements hold with any consecutive pair. Inside $k[K]$ the single element $T$ generates the entire augmentation ideal as a two-sided ideal. These statements reduce the two equations to a question about **one** three-term element. Membership in the radical remains unproved.

## Why three collinear units matter

Let $H$ be a subgroup of exponent dividing five in the unit group of any unital $k$-algebra. Whenever $u+v=2$ in the algebra with $u,v\in H$, both lie in the locally finite radical of $H$. It suffices to prove that all products $uv$ arising in such pairs generate a locally finite subgroup. [The lifting argument](Lift.md) proves the rest, including the generalization to any three distinct collinear elements.

Put $t=v-1$, so $t^5=0$, $u=1-t$ and $w=uv=1-t^2$. For scalar parameters $a,b$ the paired group elements have expansion
$$
 H(a,b)=w^a v^b=(1-t^2)^a(1+t)^b=\sum_{i=0}^4 h_i(a,b)t^i.
$$
Exponents on the grid are any integer representatives. Off the grid the notation means the polynomial extension via the truncated binomial coefficients. In particular
$$
 H(z,0)=1-zt^2+3z(z-1)t^4,\qquad H(z,0)^{-1}=H(-z,0).
$$

Consider a word $W$ in these factors with a separate pair of parameters for each occurrence, including repetitions. The polynomial $W^3-W^{-2}$ vanishes on the grid. In a single position its left side has three copies of $H$ and its right side two copies of $H^{-1}$. On the line $b=0$ the difference can have degree six in $a$. One cannot just interpolate from five samples.

Fix the other positions and absorb the intervening factors into 125 coefficients $A_{ijk}$ and 25 coefficients $B_{ij}$ in the algebra. Thus on the grid
$$
 \sum_{i,j,k} h_i(a,b)h_j(a,b)h_k(a,b) A_{ijk}
 =\sum_{i,j}h_i(-a,-b)h_j(-a,-b)B_{ij}.
$$
The following two weighted sums over all 25 points extract exactly the two high coefficients of the difference on the line. All 25 entries of the right side have zero weighted sums.

| Degree | Weight | Surviving triple coordinates and coefficients |
|---|---|---|
| 5 | $2a+2+b+b^2$ | Each permutation of $(2,4,4)$ has coefficient 1. $(4,4,4)$ has coefficient 4. |
| 6 | $3$ | $(4,4,4)$ has coefficient 2. |

Indeed $h_2(z,0)=-z$ and $h_4(z,0)=3z(z-1)$. The table lists exactly the terms of degrees five and six in the triple products. [Grid.lean](Grid.lean) checks both sums for every coordinate by kernel reduction. [Extract.lean](Extract.lean) combines them with arbitrary module coefficients. [Interpolate.lean](Interpolate.lean) recovers the remaining five coefficients from the line values. Therefore the difference vanishes formally on this line. Apply the same argument one position at a time, keeping earlier formal variables in the coefficient module. This proves the fifth-power identity for arbitrary formal substitutions in the individual $H(z,0)$.

## From interpolation to local finiteness

Use the Lie-algebra argument of [the repository's quadratic theorem](https://github.com/agalatan/math-lean/blob/0b7f2aa2151569b1fe165f17cf6c3c1ed56a724f/research/burnside-5/sources/Burnside-operators.tex#L76-L128). For finitely many pairs the tangent directions are $L_i=-t_i^2-3t_i^4$. Each $L_i^3=0$ and $H_i(1,0)=1+L_i+3L_i^2$. In formal power series over the algebra every element $Z$ of the Lie algebra they generate occurs as the leading coefficient of $1+s^d Z+O(s^{d+1})$ in the group of the interpolated factors. Products after matching degrees give sums, inverses give negation and commutators give brackets. All those series have fifth power one. Taking the coefficient of degree $5d$ gives $Z^5=0$, whence $(\operatorname{ad} Z)^5=0$. The finitely generated Lie algebra satisfies a polynomial identity and all its commutators are ad-nilpotent. [Zelmanov’s theorem](https://ems.press/journals/jca/articles/14904) as used in the cited proof makes it nilpotent, hence finite dimensional. Ordered monomials in a basis with each exponent below five span the associative algebra. Over the finite field it is finite and contains all the $w_i$. This proves the required local finiteness. This Lie step is on paper.

## The principal ideal and the unresolved test

In $R/RTR$, let $H$ be the image of $B$ in the units. Since $u+v=2$ there, the two image elements belong to its locally finite radical. Apply [third_local](ThreeResidual.lean) to the image generators. This makes $H$ finite, hence kills $K$. It follows that $D\subseteq RTR$. The converse follows because $u,v\in K$, using the finite table theorem.

By the restricted Burnside theorem $K$ has finite index and is finitely generated. It has no proper finite-index subgroup, as taking the core of one in $B$ would contradict minimality of $K$. Its abelianization is finite by bounded exponent and finite generation, hence trivial. In $k[K]/(T)$ the image of $K$ is normally generated by $u,v$ by [third_normal](ThreeResidual.lean). The collinearity theorem therefore makes the image locally finite, hence finite and trivial. This proves the internal ideal assertion.

Finally $D$ is finitely generated as a left ideal by the differences from one of a finite generating set of $K$. The map $h\mapsto h-1\bmod D^2$ from $K$ to the additive group $D/D^2$ vanishes by perfectness. Thus $D^2=D$. If $T$ is in the Jacobson radical then so is $D$, and Nakayama gives $D=0$, hence $K=1$. Conversely in a finite $B$ both words are one and $T=0$. Equivalently, infinitude would supply an $a\in R$ such that $1-aT$ has no left inverse. No such $a$ is known here.
