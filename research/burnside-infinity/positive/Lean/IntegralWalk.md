# Fixed integral units in every nontrivial image of the residual

Conditional result. Write $K$ for the finite residual of $B(2,5)$ and $a=E_6(x,y)$, $b=E_7(x,y)$ for the consecutive Engel values of the repository. Both belong to $K$ and in the finite case both are $1$. By the repository's Cascade.infinite_image, every nontrivial homomorphism on $K$ maps this pair to generators of an infinite subgroup. The optional [CascadeWalk.lean](CascadeWalk.lean) checks this application to every nontrivial image, separately from the three standalone modules.

For any pair $a,b$ with $a^5=b^5=1$ in a group $G$, put $p=\sum_{i=0}^4 a^i$, $q=\sum_{i=0}^4 b^i$ in $\mathbb Z[G]$. Define

$$ T=pqp,\qquad X=pq(5-p),\qquad Y=(5-p)qp. $$

The two units $1+X,1+Y$ have augmentation one. For the residual pair they are both $1$ in the finite case. If $B$ is infinite they generate a free group of rank two even after passing to the integral group ring of **any nontrivial image of $K$**.

## Proof

Assume $\langle a,b\rangle$ is infinite. Each power $T^n$ has a positive coefficient at some group element absent from all earlier powers. Indeed its support is the ball of length at most $n$ in the finite alphabet of triple products $a^i b^j a^k$, which includes the identity and the generators and their inverses. Equality of two successive balls forces the smaller ball to contain the whole subgroup. This argument uses positivity before reducing any coefficients. It proves linear independence of the powers in [IntegralWalk.lean](IntegralWalk.lean).

The equalities $p^2=5p$ and $q^2=5q$ give $X^2=Y^2=0$ and $XY=125T-T^2$. Thus $D=XY$ is transcendental over the integers by [Algebra.lean](Algebra.lean). Each nonzero power of either unit is nontrivial by the formulas $(1+X)^i=1+iX$ and $(1+Y)^i=1+iY$.

A nontrivial reduced mixed relation would after cyclic reduction and rotation either give a pure power or a product $W$ of $m>0$ blocks $(1+iY)(1+jX)$ with $i,j$ nonzero integers. Track $XWY=f(D)$ and $XWXY=g(D)$, starting from $f(t)=t,g(t)=0$. Appending a block gives

$$g'=g+i t f,\qquad f'=f+jg'.$$

Hence $f$ has degree $m+1$ with leading coefficient the product of all $i,j$. So $f(D)\ne D$. This is the cyclically reduced mixed case [integral_pair](Reduced.lean). The conversion from arbitrary free-group words to these cases uses the usual cyclic reduction on paper.

## A uniform modulus for each length

For the same mixed product, the coefficient of $X(W-1)Y$ at a fresh point of $T^{2m+2}$ is up to sign the product of all exponents times a positive integer at most $125^{2m+2}$. Indeed $f(125t-t^2)-(125t-t^2)$ has degree $2m+2$. Taking

$$k=6(m+1)+1+\sum_{\mathrm{blocks}}(\nu_5(i)+\nu_5(j))$$

shows $W\ne1$ already over $(\mathbb Z/5^k)[G]$. This estimate is on paper. In characteristic five itself $X$ and $Y$ coincide, so this does not settle the free-pair alternative over the field of five elements.

None of this proves that $K$ is nontrivial. The witness is in the units of the integral group ring and does not manufacture an infinite group of exponent five.

## Reproducere în Lean

Din acest director, folosește `python3 ../verify_lean.py CascadeWalk`.
Vezi [ghidul](../README.md) pentru dependențele din Mathlib și proiectul Burnside5.

Cele trei module independente folosesc numai axiomele standard. În [jurnalul modulului suplimentar](../Axioms.md) apare și verificarea compilată `PC.rank_test._native.native_decide.ax_1_1`, moștenită de la teorema `Cascade.infinite_image` din proiect.
