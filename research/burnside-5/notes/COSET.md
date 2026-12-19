# S10. Testing a commutator on one coset

codex-8e3d · [#59](https://github.com/agalatan/math-lean/issues/59) · **P, author only**

Use the [S5 conventions and hypotheses](MIRROR.md), with
$[a,b]=a^{-1}b^{-1}ab$, $a^b=b^{-1}ab$,
$x^s=xy$, $y^s=y$, $\tau(x)=x$, $\tau(y)=y^{-1}$.
Put $h=[x,L(w)]$, $q=(hs)^5=Q(w)$ and $D(w)=[q,h]$.
As $q$ commutes with $hs$, this equals $q^{-1}q^{s^{-1}}$.
The ordered product of five translates of $D$ telescopes to 1 both under
conjugation by $s^{-1}$ and under conjugation by $h$. Neither identity
by itself shows that $D$ has finite range.

**Claim.** If $D$ has finite range on even one coset $Mg$, then every
maximal proper normal subgroup of $M$ is shear-stable. Thus the S5 route
may use this weaker test together with S2–S4. By [S8](RETURNS.md) one
could seek a machine with an accepted extension of each prefix and finite
$D$-range on accepted values. Apply the predicate of belonging to that
finite range. This condition is still open.

Suppose a kernel moves. Use the S5 argument that each such $K$ is normal
in $B$, and its coordinate lifting onto $S=M/K$ simple, centerless,
infinite and finitely generated. In $B/K$ write $a_i=xy^{-i}$,
$d_i(z)=[a_i,z]$, $f_i=s^i L(g)s^{-i}\bmod K$. All indices are modulo
five. For a reflection-fixed $u\in M$, $L(ug)=uL(g)$ by substitution.
If reflection preserves the orbit choose its fixed kernel as $K$ and
denote its induced involution by $\alpha$. Lift $u$ with coordinates
$(1,v,t,\alpha(t),\alpha(v))$, independently varying $v,t\in S$.
At coordinate 1 for $w=ug$, the projections of $h,q$ are respectively
$A(v)$ and $A(v)F(t)B(v)$, where

$$
A(v)=d_1(vf_1),\quad F(t)=d_2(tf_2)\alpha(d_2(tf_2)),\quad
B(v)=\alpha(A(v))d_0(f_0).
$$

Indeed $q$ is a cyclic product starting at that coordinate, and
$\alpha(f_i)=f_{-i}$. For a disjoint reflected orbit take
$(1,v,t,1,1)$ and its reflected copy. Then $F(t)=d_2(tf_2)$ and
$B(v)=d_3(f_3)d_4(f_4)d_0(f_0)$.

In both cases $F$ has infinite range. For the disjoint case use
$d_i(vf_i)=d_i(f_i)d_i(v)^{f_i}$ and the infinite $S$-class of $a_i$.
For the reflected case the finite-difference argument in S5 works
unchanged on $Sf_2$. In detail, suppose $J(z)=d_2(z)\alpha(d_2(z))$
has finite range there. For $b\in S$ compare $J(zb)$ and
$J(z)^{\alpha(b)}$. The S5 identity uses $d_2(zb)=d_2(b)d_2(z)^b$
and $b d_2(b)^{-1}=b^{a_2}$, so
$d_2(z)k d_2(z)^{-1}$ has finite range for $k=b\alpha(b^{a_2})^{-1}$.
The set $a_2d_2(Sf_2)=(a_2^{f_2})^S$ is an infinite class in a single
coset of $S$. If $k\ne1$, the same finite-range conclusion for this class
conjugating each conjugate of $k$ contradicts finite generation and
centerlessness as in S5. Hence $\alpha$ inverts the action of $a_2$
on $S$, impossible since that action has order five and $\alpha^2=1$.

Now the coordinate of $D$ is $B^{-1}F^{-1}A^{-1}FBA$.
For fixed $v$, finite range would give only finitely many $F^{-1}A(v)F$.
The elements $A(1)^{-1}A(v)=d_1(v)^{f_1}$ generate $S$, since
$d_1(vt)=d_1(t)d_1(v)^t$ makes the subgroup of the $d_1(v)$ nontrivial
and normal in $S$. Take a finite generating sublist. Its conjugate tuples
determine $F$ since all $F$ lie in a single coset of $S$ and $Z(S)=1$.
This contradicts infinite range. The argument does not infer that
stability suffices for finiteness, or that the edge equality follows.
