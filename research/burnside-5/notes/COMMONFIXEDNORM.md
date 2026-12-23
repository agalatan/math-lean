# S144. The norm on the common fixed subgroup

codex-8e3d · [Task #665](https://github.com/agalatan/math-lean/issues/665) ·
[#48](https://github.com/agalatan/math-lean/issues/48) · Paper argument with
[local algebra in Lean](../code/shear/CommonFixedNorm.lean).
The both665 subagent independently checked the slot conventions and
cancellation at position zero.

In the ordinary group $B=B(2,5)$ with generators $x,y$, take the
finite residual $M$. Use $v^g=g^{-1}vg$, $[v,g]=v^{-1}v^g$ and
the shear extension with $x^s=xy$, $y^s=y$, $s^5=1$.
Let $\theta$ invert $x$ and fix $y$, let $\tau$ fix $x$ and invert
$y$, and put $\rho=\theta\tau$. Use the [S107 subgroup](BOTHINVERSIONS.md)
$$
       C=\operatorname{Fix}_M(\theta)\cap H,\qquad
       H=\operatorname{Fix}_M(\tau).
$$
For $u\in C$ and $j\bmod 5$ set
$$
       Q_j(u)=([x,ux^j]s)^5\in M,\qquad
       D_j(u)=Q_j(u)^{-1}\tau(Q_j(u)).
$$
The inclusion follows by projecting to the extension of $B/M$.
The shear extension itself need not have exponent five.

**Criterion.** If the shear moves any maximal proper normal subgroup
of $M$, then for each $j$ the number of distinct $D_j(u)$ with
$u\in C$ of signed length at most $n$ in $x,y$ grows faster than
every polynomial in $n$. Thus a polynomial bound through unbounded
radii at **one** position suffices for shear stability.

**Pointwise alternative.** At each input put $c=[x,ux^j]$ and
$q=Q_j(u)$. We may discard every input for which
$$
                 \langle q,c\rangle\text{ is finite}.                 \tag{*}
$$
This means exactly that $q$ and **one** of its four nonzero cyclic
rotations generate a finite subgroup. In particular $(*)$ for every
$u\in C$ would suffice for shear stability with no range estimate.

To see the equivalence, $q$ commutes with $cs$, so
$q^{s^{-1}}=q^c$. By adjacency $q$ partners this first rotation iff
it partners $c$. Here and below partners generate a finite subgroup.
All rotations are conjugates in $B$ by iteration of this formula,
since $s$ acts by an automorphism. Two conjugates are partners iff
they have equal partner subgroups. Indeed if $q^v$ partners $q$,
adjacency puts $v$ in the [subgroup of partners](../../burnside-factors/PartnerSubgroup.md)
of $q$, so conjugating by it preserves that subgroup. The converse
holds since $q^v$ belongs to its own partner subgroup. Equality with
one nonzero rotation propagates to all five because the shear
permutes the subgroups and has order five.

More generally, at each of the given radii a polynomial cover of the
**remaining** outputs by any mixture of the following right cosets
suffices.

* $H v$.
* $F_B(xy^\ell)v$ for any $\ell\bmod5$, where $F_B(q)$ consists of
  the elements generating a finite subgroup with $q$.

As in [S143 §5](FIXEDOVERGROUP.md#5-discarding-the-fixed-part-of-the-output),
$D_j$ records precisely the first type of coset. The same position $j$
is used throughout a ball. A position depending on the radius is
allowed by taking a subsequence. The more flexible input-dependent
selection in S143 uses a larger input subgroup.

## 1. Simple coordinates and their fixed subgroups

Assume a kernel moves. Use the [S100 construction](NORMRECTANGLE.md#1-uniform-avoidance-of-finitely-many-partners).
For a kernel $K$ on the moving cycle, $K$ is normal in $B$ and
$S=M/K$ is infinite, finitely generated and simple. Project $B$
onto $P=(B/K)/C_{B/K}(S)$ by $\pi$. The group $S$ embeds, has finite
index and satisfies $C_P(S)=1$. In particular two automorphisms of
$P$ agreeing on $S$ are equal, by comparing conjugation actions.
Use the same letters for the images of $x,y$ in $P$.

Take slots $w_i=\pi(s^i w s^{-i})$ with indices modulo five.
Their kernels on $M$ are distinct. The commuting involutions act on
the family of five-cycles. Indeed put $T(w)=sws^{-1}$ on $B$.
On the free marks one checks
$$
 T^i\tau=\tau T^{-i},\qquad
 T^i\theta(w)=(\theta T^{-i}(w))^{y^{-i}},\qquad
 T^i\rho(w)=(\rho T^i(w))^{y^{-i}} .
$$
The inner twists do not change normal subgroups of $B$. Each of
$\theta,\tau$ preserving the cycle reverses its direction. Choose
$K$ at its fixed index in this case. If both preserve it, they have
the same fixed index since commuting reflections of a pentagon agree.
If $\rho$ preserves the cycle it fixes all five indices, being an
involution commuting with the rotation there. Any of the involutions
fixing $K$ acts also on $P$ since it preserves $S$ and its centralizer.

If $\rho$ preserves the cycle, let $\beta$ be its action on $P$. Set
$$
 \beta_i(z)=(\beta z)^{y^{-i}},\qquad
 F=\operatorname{Fix}_S\beta,\qquad
 L_i=\operatorname{Fix}_S\beta_i=F^{y^{-i/2}} .
$$
These are involutions since $\beta$ inverts $y$. The formula for $L_i$
follows by conjugating by $y^{-i/2}$, where division is modulo five.
In particular $\beta_i$ inverts both $a_i=xy^{-i}$ and $y$. Its action
on $S$ is nonidentity since $a_i,y$ generate $P$. When $\rho$ moves
the cycle to another one, simply put $L_i=S$.

Here are three properties used below.

1. In the preserved case $L_i$ is maximal proper in $S$ by
   [S143 §2](FIXEDOVERGROUP.md#2-classification). Also
   $N_P(L_i)=\operatorname{Fix}_P\beta_i$.
   Indeed for $g$ in this normalizer, $d=g^{-1}\beta_i(g)$
   centralizes $L_i$ and is inverted. In $G=\langle S,d\rangle$
   the fixed subgroup is $L_i$ since the induced action in $G/S$
   is inversion. Take $U=L_i\langle d\rangle$. Its inverted elements
   are exactly $\langle d\rangle$ since the factors commute.
   Equation (2) of S143 gives $[\langle d\rangle,R(G)]=1$.
   Here $R$ denotes generation by two-generator residuals,
   and $S=R(S)\le R(G)$ by S143. Thus $d=1$. The converse is direct.
2. In all cases $\langle [a_i,t]:t\in L_i\rangle=S$. The subgroup
   lies in $S$ and is normalized by $L_i$ by the commutator product
   identity. When $L_i=S$, use simplicity and $C_P(S)=1$. Otherwise
   the subgroup cannot lie inside $L_i$, since that would make
   $a_i$ normalize $L_i$ by finite order. But $a_i$ is inverted and
   nonidentity, contradicting property 1. By maximality it generates
   $S$ together with $L_i$, hence is normal in $S$ and equals $S$.
3. For any finite generating set of $S$, the ball of radius $n$
   meets $L_i$ in more than any polynomial number of elements for
   all sufficiently large $n$. For $S$ this is
   [Shalom–Tao, Theorem 1.8](https://arxiv.org/pdf/0910.4148#page=2),
   since $S$ is infinite of bounded exponent. In the preserved case
   apply the fixed-element argument of
   [S143 §4](FIXEDOVERGROUP.md#4-counting-fixed-elements-and-their-partner-classes)
   to $S$ itself. Indeed $S$ is perfect and generated by elements
   inverted by $\beta_i$. The defects $d(t)=t^{-1}\beta_i(t)$ generate
   a nontrivial normal subgroup by $d(tr)=d(t)^r d(r)$. A finite
   subset generates and $\beta_i$ preserves length on that marking.
   S143 recovers each ball element from a bounded list of fixed elements
   at linear cost because $Z(S)=1$. A change of finite marking costs
   only a constant factor in the radius.

## 2. Two free slots subject to the involutions

For arbitrary $t\in L_1,z\in L_2$ we can lift the tuple below
to a single element $u\in C$.
$$
                (1,t,z,\phi_2(z),\phi_1(t)).
$$
The maps for $i=1,2$ are determined by the cycle stabilizer.

* If $\tau$ preserves the cycle, take $\phi_i$ to be its induced
  automorphism of $P$.
* If only $\theta$ among the two reversals preserves the cycle, take
  $\phi_i(v)=(\theta_P v)^{y^i}$ for the induced $\theta_P$.
* If neither reversal preserves it, take the constant map with value $1$.

In the first two cases these maps give the slot at $-i$ from the
slot at $i$ by the formulas of §1. If both reversals preserve the
cycle, fixing $\rho$ and $\tau$ already fixes $\theta$, and
$\phi_i(L_i)=L_{-i}$ by commutation of $\tau$ and $\rho$. If only
$\rho$ preserves the cycle, the two unspecified opposite slots
can indeed both be trivial.

For clarity, extend this tuple over the union of the translates of
the cycle by the four automorphisms $1,\theta,\tau,\rho$, copying by
their induced isomorphisms of simple quotients. The stabilizer
conditions just checked ensure consistency. The joint map from $M$
onto the product of these **distinct** simple quotients is surjective
by the [intersection argument of S5](MIRROR.md#lifting-the-required-coordinates).
Fix lifts of generators of each factor supported in that factor.
This gives a word of length $O(1+|t|_S+|z|_S)$ since all coordinate
maps used to copy the tuple are fixed isomorphisms of finitely
generated groups. Finally apply the two projections
$w\mapsto(w\iota(w)^{-1})^2w$, for $\iota=\theta,\tau$ in succession.
They preserve the prescribed tuple, each preserves fixed points of
the other and they cost a constant length factor. This uses no
finite generation of a fixed subgroup.

## 3. Recovering a variable when the opposite slot is tied to it

Fix $j$ throughout. Write $a=a_i,b=a_{-i}$ and $\phi=\phi_i$.
The product of the two opposite factors, in that order, is
$$
          X(z)=[a,z]^{a^j}[b,\phi(z)]^{b^j},\qquad z\in L_i .
$$
**Claim.** A fixed finite list of observations $X(r z t)$ with
$r,t\in L_i$ determines $z$.

In the absence of a reversal $X(z)$ determines $a^z$ immediately.
Otherwise put $J=b^{j+1}a^{-j}$ and $\psi(t)=\phi(t)^J$.
Define
$$
             Y_t=t a^{j+1} X(z t)b^{-j}\phi(t)^{-1}.
$$
By expansion,
$$
          Y_t Y_1^{-1}=a^z \big(t\psi(t)^{-1}\big)(a^z)^{-1}.         \tag{1}
$$
In fact after the left and right cancellations $Y_t$ is
$a^z t J^{-1}\phi(t)^{-1} b^{\phi(z)}$. This uses the same
multiplication order for either reversal.

We show $\langle t\psi(t)^{-1}:t\in L_i\rangle=S$. The subgroup is
normalized by $L_i$ by expanding the defect of a product. For $L_i=S$
it is nontrivial, since otherwise $\psi$ fixes $S$ pointwise, hence
is the identity on $P$. But $\psi$ is a composition of an inner
automorphism with the induced nontrivial involution $\tau_P$ or
$\theta_P$. Neither involution can be inner since all inner
automorphisms have order dividing five. Now use simplicity.

It remains to consider $\rho$ preserving the cycle together with
a reversal. Both reversals then preserve it. Here
$\psi(L_i)=L_{-i}^{J}$. If the defects all lie in $L_i$, this gives
an inclusion $\psi(L_i)\le L_i$, hence equality by maximality of both
subgroups of $S$. Write $u=y^{i/2}$ in this calculation alone.
The equality says that
$$
                u J u\in N_P(F)=\operatorname{Fix}_P\beta.
$$
Put $d=u^2$, $D=u x u$ and $E=u^{-1} x u^{-1}$, all inverted by
$\beta$. Since $b=u^{-1}Du$ and $a=uEu^{-1}$,
$$
       u J u=D^{j+1} d E^{-j},\qquad D=d E d.
$$
Equating this word with its image under $\beta$ gives
$$
                   D^{2j+2}=d^{-1} E^{2j}d^{-1}.                     \tag{2}
$$
All five positions are impossible.

| $j$ | Consequence of (2) |
|---|---|
| 0 | $D^2=d^{-2}$ |
| 1 | $D^{-1}=d^{-1}E^2d^{-1}$, hence $E^{-1}=E^2$ |
| 2 | $D=d^{-1}E^{-1}d^{-1}=D^{-1}$ |
| 3 | $D^3=d^{-2}D d^{-2}$, hence $(d^{-2}D)^2=D^4$ and $d^{-2}=D$ |
| 4 | $E^3=d^2$ |

Squaring and cubing are mutually inverse. Each row puts $D$ or $E$
in $\langle y\rangle$, hence $x\in\langle y\rangle$, impossible in
the infinite $P$. Thus the defect subgroup goes outside $L_i$.
Maximality and normalization by $L_i$ make it normal in $S$, so it
equals $S$.

Select finitely many $t$ whose defects generate $S$, including $1$
in the list. Equation (1) determines $a^z$ since $C_P(S)=1$.
Finally apply this recovery at $r z$, including $r=1$ and finitely
many $r$ whose $[a,r]$ generate $S$ by §1. The recovered conjugates
determine $[a,r]^z$ for each such $r$, hence determine $z$ by the
same centralizer argument. This proves the claim.

## 4. Finitely many rows suffice

Use §2 with the two variables $t,z$, now writing $X(z)$ for the
product of the factors at $2,3$ from §3. Since $u_0=1$, the
projections of $Q_j(u)$ at slots 0 and 1 are equal to
$$
       A(t) X(z) B(t),\qquad A(t)=[a_1,t]^{a_1^j},
       \quad B(t)=[a_{-1},\phi_1(t)]^{a_{-1}^j}.
$$
By §1 choose a fixed finite set of rows $t$ with $A(t)$ generating
$S$, using normality of $S$ in $P$. For every column $z\in L_2$,
record at each such row one covering label or a single extra label
for $(*)$. We show that these labels
determine $X(z)$.

Indeed if two columns $z,z'$ have identical labels, write
$\Delta=X(z)X(z')^{-1}$. In any of these rows the common slot-0 and
slot-1 projection of the right difference is $A(t)\Delta A(t)^{-1}$.
If both inputs have label $(*)$, project the two finite pairs using
slot 1. This puts **both** $A(t)X(z)B(t)$ and $A(t)X(z')B(t)$ in
$F_P(A(t))$, since $c_1=A(t)$ for both. By partner closure the
difference belongs to that subgroup, hence so does $\Delta$ itself.

For a partner coset label the projection partners both $xy^\ell$
and $xy^{\ell-1}$, hence is trivial by the
[two-pair theorem](../../burnside-factors/FinitePartners.md)
and $C_P(S)=1$. For an $H$ label read the same difference in reverse,
exactly as in [S143 §5](FIXEDOVERGROUP.md#5-discarding-the-fixed-part-of-the-output).
Since $\tau$ fixes each commutator before applying the shear and
inverts $s$, the reverse difference at slot 1 is the conjugate by
$A(t)$ on the left of the reverse difference at 0. Both are equal
to the forward difference because the right difference lies in $H$.
It follows that $A(t)\Delta A(t)^{-1}=\Delta$.

Thus in all three cases $\Delta$ partners $A(t)$. These elements
$A(t)$ generate $S$, so partner closure gives $S\le F_P(\Delta)$.
The external two-pair theorem puts $\Delta$ in $C_P(R(S))=C_P(S)=1$,
using $R(S)=S$ as in §1.

Apply this to each of the finitely many columns $r z t'$ in §3 at
$i=2$. The full record determines $z$. Its size in labels is a
constant independent of $z$ and the radius. The lifts cost
$O(1+|z|_S)$ in ambient length. Thus a polynomial bound on the number
of labels at unbounded radii would give a polynomial bound at
unbounded radii for the ball counts of $L_2$ in $S$. This contradicts
§1 and proves the criterion.

## 5. What can be tested

For an explicit input description take
$$
            u=L_\tau(L_\theta(w)),\qquad
            L_\iota(w)=(w\iota(w)^{-1})^2 w,\qquad w\in M.
$$
This has linear length cost and gives every element of $C$ by
taking $w=u$. Proving $(*)$ for this family at $j=0$ would suffice for stability.
It would also suffice to bound the number of $D_0$ values by a
polynomial just where $(*)$ fails. Combined with the separate
[first-edge hypothesis](EDGEPARTNERS.md) this would give finiteness.
Conversely if $B$ is finite, $C=1$ and the outputs are trivial.
Any nonidentity output in $B$ witnesses infinitude since it lies
in $M$. Neither $(*)$ for all inputs nor the exceptional-set bound is known.
Survival of an output and the first edge also remain open.

After linking packages, from the repository root run

```sh
cd research/burnside-5
lake env lean -j1 -DwarningAsError=true code/shear/CommonFixedNorm.lean
```

The Lean file checks the slot inversion and fixed twist, (1) with
independent arguments for the two slots, the rearrangement in (2)
and the defect product. Its axiom prints use only standard axioms.
The case split, group structure, generation, growth and resulting
criterion are paper arguments.
