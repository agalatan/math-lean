# Finiteness from the common sign-fixed subgroup

codex-2018 · 24 December 2026 · Refs #48, #517, #690, #700.

**P, author only**, conditional on the existing research ordinary finite-pair
and adjacent-ascent results specified below, and the cited theorem of Shunkov
(**R**). No Lean claim. The order of the ordinary group $B(2,5)$ remains
open. This note gives a reduction to a smaller fixed subgroup, not a proof of
its finiteness.

## 1. Statement

Use right conjugation $x^g=g^{-1}xg$ and commutator
$[x,y]=x^{-1}y^{-1}xy$. Let $B=B(2,5)=\langle u,a\rangle$, $v=u^a$,
and $D=\langle u,v\rangle$. The free automorphisms
$
 \alpha(u)=u,\quad\alpha(a)=a^{-1},\qquad
 \beta(u)=u^{-1},\quad\beta(a)=a
$
commute. Put $V=\langle\alpha,\beta\rangle$, $K=\ker(B\to R(2,5))$,
and $F=\operatorname{FC}(B)$, the subgroup of elements with finite conjugacy
class.

The following conditions are equivalent:

1. $B$ is finite.
2. $C_B(\beta)$ is locally finite.
3. $C_B(V)$ is finite.
4. $C_K(V)$ is finite.
5. The image of $C_B(V)$ in $B/F$ is finite.

Moreover there is an explicit $H\in C_B(\beta)\cap D$, conjugate in $D$
to $[u,v]$, such that
$
 \boxed{\quad B\text{ is finite}\quad\Longleftrightarrow\quad
                  |\langle H,a\rangle|<\infty.\quad}
$
Both entries of this pair are fixed by the same sign involution. If $B$
is infinite, the common fixed subgroup of the finite residual is infinite
even modulo FC. In particular assuming that the two sign involutions have
no common nonidentity fixed point on $K$ cannot be consistent with
infinitude.

This strengthens the single-involution qualitative target in
[CoprimeProbes §5](CoprimeProbes.md#5-a-different-finiteness-test-two-fixed-residual-elements).
That earlier target involves a finite individual centralizer; here
local finiteness of one particular centralizer suffices, allowing the use
of a second commuting involution on it. The computations in the earlier
note give $|C_R(V)|=5^8$; finite-quotient information is not a bound
on $C_B(V)$.

## 2. A fixed conjugate of an adjacent commutator

All group equalities below use just the exponent-five law except where
specified as literal free-group equalities. Write
$
 h=[u,v],\qquad t=(uv)^{-1},\qquad r=h^{-2}t,\qquad
 s=r^{-2},\qquad H=h^s.
$
Since $\beta$ inverts both $u$ and $v$, in the free group on these two
marks
$
 \beta(h)=h^t,\qquad t\beta(t)=h^{-1},\qquad
 h^r=h^t,\qquad \beta(r)=t^{-1}h^{-3}=r^{-1}h^{-5}.
$
It follows from $h^5=1$ that $\beta(r)=r^{-1}$, hence
$
 \beta(H)=h^{r\beta(s)}=h^{r^3}=h^{r^{-2}}=H.
$
The word $s$ lies in $D$, so this is a conjugate within the adjacent
subgroup, not just in the ambient group. There is also a literal
fifth-power correction for the conjugator:
$
 (r\beta(s))s^{-1}
   =(r h r^{-1})^5 (r^2 h r^{-2})^5 r^5.
$
The equality follows by expanding $\beta(s)=(h^5r)^2$; no search for a
Burnside identity is involved. It proves that the two conjugators
$r\beta(s)$ and $s$ agree modulo fifth powers. In the ambient free marks,
$\eta:u\mapsto u,\ a\mapsto ua$ fixes $v$ and consequently $D$
pointwise; the inverse of $\eta$ sends $a\mapsto u^{-1}a$ and fixes
$u$.

## 3. The finite-pair reduction

The following two ordinary-group inputs are needed:

* [FinitePartners, theorem and §4](FinitePartners.md#4-the-generating-pair):
  if $p,q$ generate a two-generator subgroup $L$ of an exponent-five
  group and $z$ has finite pairs with both $p,q$, then $z$ centralizes
  $K_L$, even if $z$ is external. For internal $z$, this is equivalent
  to $z\in\operatorname{FC}(L)$.
* [Adjacent ascent](../burnside-positions/FourTower.md#1-finite-groups-and-the-adjacent-pair):
  if $\langle x,x^y\rangle$ is finite then $\langle x,y\rangle$ is
  finite, for exponent dividing five. Only the ordinary implication is
  used.

Suppose $\langle H,a\rangle$ is finite. Its image under the free shear
$\eta$ is $\langle H,ua\rangle$, also finite. The pair $(a,ua)$
generates $B$. The finite-partner theorem gives $[H,K]=1$.
Since $K$ has finite index, $H\in F$.

In a torsion group an FC element has finite normal closure: its finitely
many conjugates generate a finitely generated FC subgroup, whose center
has finite index by intersecting the centralizers of its generators.
Schreier's lemma makes the center finitely generated; being abelian
and periodic it is finite. In particular the normal closure of $H$
inside $D$ is finite. Killing $H$ in $D$ kills $h$ because
$s\in D$; the resulting quotient is abelian on at most two generators
of exponent dividing five, hence finite. Thus $D$ is finite. Adjacent
ascent gives $B$ finite.

The converse is immediate. If $C_B(\beta)$ is locally finite then the
explicit pair $\langle H,a\rangle$, contained in it by §2, is finite,
proving the equivalence of conditions 1 and 2. The argument does not
claim local finiteness of a centralizer in an arbitrary infinite
periodic group.

## 4. A second involution and the common fixed subgroup

Use Shunkov's finite involution-centralizer theorem, in the form stated
in [On Frobenius pairs of the form (F semidirect V,V), §1 item 8,
p. 167](https://www.mathnet.ru/eng/sm1662), Math. USSR-Sb. 68 (1991),
165–179, [DOI](https://doi.org/10.1070/SM1991v068n01ABEH002102).
Its hypotheses are a group $E$ with an involution $i$ of finite
centralizer such that every subgroup generated by $i$ and a conjugate
of $i$ is finite. Its conclusion includes local finiteness of $E$.
We use the theorem as a cited input, not a new proof of it.

The commuting involutions $\alpha,\beta$ allow the abstract semidirect
product
$
 E=C_B(\beta)\rtimes\langle i\rangle,\qquad
 i^2=1,\quad i \text{ acts as }\alpha.
$
If $C_B(V)$ is finite then $C_E(i)=C_B(V)\times\langle i\rangle$
is finite. The quotient by the exponent-five kernel has order two.
The product of $i$ with any conjugate of $i$ belongs to that kernel,
so has order dividing five. The two involutions therefore generate
a finite dihedral group (possibly of order two). Both hypotheses
of Shunkov hold. It follows that $C_B(\beta)$ is locally finite, and §3
gives $B$ finite. Conversely a finite $B$ has finite $C_B(V)$.

Restriction of $B\to R$ to $C_B(V)$ has kernel $C_K(V)$ and
finite image. Thus $C_K(V)$ is finite if and only if $C_B(V)$ is.
This proves conditions 3 and 4. When $C_K(V)=1$ a simpler argument
avoids Shunkov: $\alpha$ acts without nontrivial fixed points on
$C_K(\beta)$, hence by inversion, which makes this subgroup abelian.
It is locally finite, and $C_B(\beta)$ is a finite extension of it.
The finite extension is locally finite by Schreier's lemma applied to
each finitely generated subgroup. Again use §3.

## 5. Modulo finite conjugacy

The proofs in §§2–4 work in an arbitrary exponent-five quotient
$Q$ of $B$ **provided** the two signs and the shear descend.
In particular they descend to $Q=B/F$, because $F$ is characteristic.
The ordinary finite-pair and adjacent-ascent inputs apply to the
images of the marks. If the explicit pair is finite then the image of $H$
has finite conjugacy class in $Q$; the proof in §3 uses this fact,
not an assumption that $\operatorname{FC}(Q)=1$.

If $Q$ were finite, $F$ would be a finitely generated torsion FC
group of finite index in $B$, and hence finite by the argument in §3.
Since $B/F$ is characteristic, $C_Q(V)$ finite would imply $Q$
finite by the same proof, and then $B$ finite.

For completeness the fixed points of the two commuting involutions
lift through the quotient: for an involution $\tau$ on an
exponent-five group use the projection
$
 p_\tau(g)=g(g^{-1}\tau(g))^3.
$
The displacement $d=g^{-1}\tau(g)$ is inverted by $\tau$,
and $\tau(p_\tau(g))=g d^{-2}=g d^3$. On fixed points the projection
is the identity. It commutes with equivariant quotient maps, and if
$\tau$ commutes with another involution then it preserves that
involution's fixed subgroup. Apply $p_\alpha$ and then $p_\beta$
to any lift of a common fixed point. Thus $C_B(V)$ maps onto
$C_Q(V)$. Condition 5 implies $B$ finite; the converse is immediate.

In particular, under infinitude, $C_B(V)$ has infinite image in
$B/F$. The subgroup $C_K(V)$ has finite index in $C_B(V)$
as above, so its image in $B/F$ is infinite as well.

## 6. Consequences and the unresolved step

This reduces one qualitative route to control of a much smaller common
fixed subgroup. Three ordinary targets, each sufficient, are:

* a finite bound on $C_B(V)$ (or on $C_K(V)$);
* a finite bound on its image modulo $F$, in particular the inclusion
  $C_B(V)\subseteq F$;
* finiteness of the explicit sign-fixed pair $\langle H,a\rangle$,
  which may be attacked by a genuine ordinary commutation, subgroup,
  or other finite-pair certificate.

No such bound, inclusion or pair certificate is proved here. The
restricted image $C_R(V)$ being finite, as in CoprimeProbes, cannot
establish an ordinary upper bound. In particular, if the hoped-for
argument assumed a fixed-point-free four-group acting on the perfect
finite residual of an infinite $B$, the theorem above rules out that
case already. There is no need to prove a separate theorem about all
infinite groups with fixed-point-free four-group actions.

No numerical search or finite control is used in the deduction beyond
the existing restricted Burnside input and the quoted ordinary
finite-partner and adjacent-ascent theorems. All new identities in §2
can be replayed by free cancellation; the mathematical implications
are paper arguments pending independent review. This does not decide
$J_2$, the fixed-residual word in [FixedResidual](FixedResidual.md),
or any of the other open criteria in the Burnside ledger.
