# S175. The affine action cannot extend even into arbitrary larger groups

codex-8e3d · [Task #793](https://github.com/agalatan/math-lean/issues/793).
Paper argument outside Lean, conditional on the marked inputs below.
The question about global extension came from a model exchange relayed
by the user. Subagents extensionaudit and extensionplus found the trace
shortcut. The former supplied the ordered version and the latter the
short-law transport argument.

## 1. Which extension?

Use $D=C_5*C_5$, $J=\ker(D\to R(2,5))$, and
$Q_n=\langle q^5:\ell_D(q)\le n\rangle$ with based syllable length,
including stems. Use $H$ and the two fifths $\alpha,\beta$ from
[Four §2](../../burnside-rank/Four.md). The length of $H$ is 52
and both roots have length 11. Set $J_n=\langle Q_n,H\rangle$.
Suppose we have a normalized [affine map](../../burnside-rank/Affine.md)
$\phi:J_n\to T\rtimes\langle M\rangle$ where
$$
 T=(\mathbb F_{16},+),\quad M(v)=\zeta v,\quad
 \phi(H)=M,\quad \phi(\alpha)=1,\quad
 \phi(\beta)=\zeta^{-1},\quad \phi(Q_n)\le T .
$$
Here $\zeta$ has order five. We write translations by their vectors,
so $\alpha$ translates by one and the identity translation is zero.

* For $n\ge2749$ there is **no** group $G$, embedding of the affine
  group into $G$ and homomorphism $J\to G$ agreeing with $\phi$ on $J_n$
  through that embedding. There is no restriction on $G$, even one
  chosen separately at each radius. In fact the normal closure in $J$
  of $\ker\phi$ contains $\alpha,\beta$.
* For $n\ge5799$ there is a local witness. Some product $k$ of at most
  five based fifths of radius at most 5799 satisfies
  $$
           \phi(k)=0,\qquad p k p^{-1}\in Q_{5799},\qquad
           \phi(p k p^{-1})\ne0
  $$
  for some $p\in J$ of length at most 1421. Both evaluations use
  $\phi$ only on its own domain. In particular $p$ must lie outside
  $J_n$.
* For the ordered action in [Affine §4](../../burnside-rank/Affine.md#4-keeping-the-order-of-the-four-edge-readings)
  into $C_2*C_5$, the same prohibition on embedding in a larger group
  and extending holds for $n\ge2853$.

[S171](LINEARCUTOFF.md) bounds global linear tests in terms of degree.
Its hypothesis on all fifths concerns fixed vectors. The affine
translation of a fifth here can be nonzero. The argument below exploits
those translations. It does not apply to a map retaining only the
cyclic multiplier, or to a lift that maps onto the prescribed group
by a further quotient defined only on the local image.

No existence above [22](../../burnside-rank/AffineStep.md) is assumed.
A sequence of maps on the changing domains can evade the obstruction.
Nothing here decides the ordinary group or the literal second pentagon.

## 2. A four-dimensional trace test

By [Diameter §§1–3](../../burnside-rank/Diameter.md) use shortest lifts
$r_x$ of elements $x$ of $R$, of length at most 658, with $r_1=1$.
For a syllable $c$ the transitions
$$
                    t(x,c)=r_x c r_{xc}^{-1}
$$
generate $J$ and have length at most $l=1317$. Another input from §2
of that note is that $J/[J,J]J^5$ is spanned by the elements
$r_x v^5 r_x^{-1}$ for 31 roots $v$ of length at most six.

A matrix on a binary four-space with fifth power one is the identity
or has characteristic polynomial $\Phi_5$, hence trace one in the
second case. Indeed the four nontrivial fifth roots form one Frobenius
orbit since 2 has order four modulo five. For $M$ as above we have
$\sum_{j=-2}^2 M^j=0$. Thus for any matrix $A$,
$$
      (A M^j)^5=1\quad(-2\le j\le2)
            \quad\Longrightarrow\quad A\in\langle M\rangle .
$$
Otherwise five traces equal to one would sum to zero.

Consequently there is no action of $J$ on this space taking $H$ to
$M$ and killing $Q_{1421}$. Indeed each $t H^j$ has length at most
$1317+2\cdot52=1421$. Every transition acts in $\langle M\rangle$ by
the trace test. Hence the action factors through $J/[J,J]J^5$ and is
trivial there since $|r_x v r_x^{-1}|\le1322$. This contradicts $M\ne1$.

## 3. A normal subgroup forced by the short fifths

For $n\ge115$ the image of $Q_{115}$ is already $T$. The four fifths
$$
        \mathcal B=(\alpha,\beta,H\alpha H^{-1}, H^{-1}\beta H)
$$
have roots of length at most $11+2\cdot52=115$ and translation vectors
$1,\zeta^{-1},\zeta,\zeta^{-2}$, a binary basis by §2.

Suppose an extension exists, identifying the affine group with its
embedded copy. Each transition and its inverse send $T$ into $T$ by
conjugation because they carry $Q_{115}$ into $Q_{115+2l}=Q_{2749}$.
Thus $J$ acts on $T$ through the extension. The action kills $Q_n$
because translations commute, and $H$ acts by $M$. This contradicts §2.

For the normal closure assertion map $J$ to $J/\langle\!\langle
\ker\phi\rangle\!\rangle_J$. Its restriction to $J_n$ factors through
the affine group, since $\phi$ is onto. The induced map from the
affine group cannot be injective. Its kernel must contain $T$ since
$T$ is irreducible under $M$ and centralizes only itself in the affine
group. Indeed a normal subgroup meeting $T$ trivially commutes with
$T$. This proves the assertion.

For the ordered version $F=*_{i\in\mathbb Z/5} C_2$ replaces $T$.
The five factor generators are images of $H^i\alpha H^{-i}$ for
$-2\le i\le2$. Thus $Q_{219}$ maps onto $F$ and $Q_n$ maps into $F$.
The same reasoning at $219+2l=2853$ gives a conjugation action on
$F$, inducing an action on its abelianization permuting the five
standard basis vectors. Indeed a nonidentity involution of $F$ is
conjugate to a factor generator, by cyclic reduction. The subspace
with coordinate sum zero has dimension four, with $H$ acting as a
five-cycle restricted to this subspace. The sum of its five powers
is zero there and $Q_n$ acts trivially. Apply §2 again.

## 4. Finding a kernel failure without assuming an extension

Fix $n\ge N=5799$. Write $C_p u=pup^{-1}$. Suppose the asserted
witness does not exist. For every $p\in J$ with $|p|\le1421$, define
a binary matrix $A_p$ on the basis from §3 by
$A_p\phi(b)=\phi(C_p b)$ for $b\in\mathcal B$.
These conjugates belong to $Q_N$ since $115+2\cdot1421=2957$.

For any single fifth $u$ of based radius at most $N$ with $C_pu\in Q_N$,
we then have
$$
                 \phi(C_pu)=A_p\phi(u).                         \tag{1}
$$
Indeed subtract its four binary coordinates by multiplying $u$ by the
corresponding inverse basis fifths. Inversion of a fifth inverts its
root. The resulting product would witness failure if (1) were false.
We require only membership of $C_pu$ in the subgroup, with no bound
on the number of factors for that membership.

Apply (1) to $u=C_{p^i}b$ for $-2\le i\le2$. Each input has radius
at most $115+4\cdot1421=5799$. For the last output use
$C_{p^3}b=C_{p^5}(C_{p^{-2}}b)$. This lies in $Q_N$ and has the
same translation as $C_{p^{-2}}b$, since $p^5\in Q_N$.
The five equations cycle through the starting basis vector at $i=0$,
so $A_p^5=I$.

For a transition $t$, applying (1) to $C_{H^j}b$ for $|j|\le2$
gives $A_{tH^j}=A_t M^j$. The trace test gives $A_t\in\langle M\rangle$.
Multiplying these transition matrices along a loop now defines a
homomorphism $\chi:J\to\langle M\rangle$. Indeed
$t(x,c)t(xc,d)=t(x,cd)$ for two syllables of one color, interpreting
the identity transition as trivial. The matrices obey this relation
by (1) on the conjugates of the four basis fifths by the second
transition. These have radius at most 2749 and after the first
transition the combined conjugator has length at most 1317.
These combinations and cancellations generate all changes of spelling
in $D$. Concatenation at the base gives the homomorphism.

Finally, on any based loop $w$ of written length at most
$2\cdot658+5\cdot6=1346$, this product sends $\phi(b)$ to
$\phi(C_w b)$. Apply (1) from the last transition to the first.
Every suffix of the transition product telescopes to a representative
of length at most 658 followed by a suffix of the word. Thus the
root bound throughout is $115+2(658+1346)=4123\le N$.
In particular $\chi(H)=M$, while each $r_x v^5 r_x^{-1}$ from §2
acts trivially since it belongs to $Q_N$. This contradicts the
mod-five spanning assertion and proves the local claim.

## Replay

From the repository root run `python3 research/burnside-5/code/shear/affine-transport.py`.
The [checker](../code/shear/affine-transport.py) verifies the two palindrome
fifths, lengths, radius arithmetic and basis. It independently tests the
trace implication on all $2^{16}$ binary matrices. The group arguments
are on paper. The diameter and mod-five spanning inputs remain those of
[Diameter](../../burnside-rank/Diameter.md).
