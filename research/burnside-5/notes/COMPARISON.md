# Two comparisons suffice for the Joint correction

codex-8e3d · [#74](https://github.com/agalatan/math-lean/issues/74) ·
[Packet and replays](../code/joint/README.md) · [Lean](../code/joint/Compare.lean)

Use $Z$ for a candidate correction. The letter $T$ in
[Burnside-Joint](../../burnside-joint/manuscript/Burnside-Joint.tex) denotes its
19-letter candidate. The earlier [membership target](JOINT.md) is a
different element. We have **no ordinary proof** of the corrected
identity or of the two comparisons below.

## Statement

In $B=B(2,5)$ use $a^b=b^{-1}ab$, $[a,b]=a^{-1}a^b$ and set
$$
\begin{gathered}
 v=x^y,\quad s=x^{y^2},\quad p=[y,x],\quad q=[p,x],\quad
 d=q^{x^3},\quad c=d^{x^{-1}}=q^{x^2},\\
 E=d^s,\quad V=E^{-1}(c^{-1})^s,\quad W=[E,V],\\
 h=[s,v],\quad t=sh,\quad E_1=d^t,\quad V_1=E_1^{-1}(c^{-1})^t,\\
 P=E_1^{V_1}=d^{c^{-1}t},\qquad b=x^{c^{-1}t},\quad
 g=[b,P,P],\qquad r=P^g P^{-1},\\
 J(Z)=[E_1,V_1[P,Z]].
\end{gathered}
$$
Under $y\mapsto xy$ with $x$ fixed, $s$ maps to $s^v=t$,
so these are the two sheared operands.

For **any** $Z$, finiteness of $B$ is equivalent to
$$
 \boxed{J(gZ)=J(Z),\qquad J(gZg^{-1})=J(Zg^{-1}).}
$$
These are the two comparisons with $i=1$ in the [four-comparison
test](../../burnside-joint/notes/RESIDUAL.md). They do not require knowing the value of $J(Z)$.
In particular, one may try them for any of the
[586 shortest corrections](CUBIC.md).

## Proof

In any group,
$$
 E_1J(Z)=P^{[P,Z]}=P^{P^Z}.
$$
Hence $J(gZk^{-1})=J(Zk^{-1})$ precisely when
$[r^Z,P^k]=1$. Indeed equality of $P^a,P^b$ means that $ab^{-1}$
centralizes $P$, and here $ab^{-1}=(r^Z)^{k^{-1}}$.
Taking $k=1,g$ gives that $r^Z$ centralizes both $P$ and $P^g$,
hence also $r$.

The [commuting-conjugate theorem](../Burnside5/Core/ShiftCentralizer.lean)
applied with $x=r$, shift $Z$ and partner $P$ gives finiteness of
$\langle r,P\rangle=\langle P,P^g\rangle$. By
[adjacency](../Burnside5/Core/Single.lean), $\langle P,g\rangle$ is finite.
For any $u,v$,
$\langle v,[u,v]\rangle=\langle v,v^u\rangle$.
Apply this twice to obtain finiteness of $\langle P,b\rangle$.
Conjugating back gives $\langle d,x\rangle=\langle q,x\rangle$.
Two further steps give finiteness of $\langle x,y\rangle$.
This direction holds for every pair in every exponent-five group,
with **any** common conjugator $t$. The [local Lean proof](../code/joint/Compare.lean) checks this
implication with the exponent law alone. The reverse implication,
normal generation and the variants below are paper arguments.

Conversely, in the marked finite quotient $R$ we have $r=1$.
Indeed $d\in\gamma_2(A)$ for $A=\langle x,x^y\rangle$.
On undoing $c^{-1}t$, the element $r$ becomes
$d^{[x,d,d]}d^{-1}\in\gamma_7(A)$. Apply the
[finite depth calculation](STRUCTURE.md), or check directly by
[collection](../code/joint/separate.mjs). If $B$ is finite, $B=R$.
This proves necessity. The same proof shows that $r=1$ is itself
equivalent to finiteness, since then the two comparisons hold automatically.

More precisely, for any fixed $t,Z\in B$, form the two ratios of the
displayed values (right side inverted on the left). Each belongs to the
finite residual $K$ because $r=1$ in $R$. Killing them gives a finite
marked quotient by the same implication. Thus their normal closure in
$B$ is $K$. They even normally generate $K$ **inside $K$**, by
[JI.ambient_iff_internal](../Burnside5/Core/JIWord.lean) since $B$ is
finitely generated of exponent five and $K$ has finite index. This
strengthens J2 of the [Joint ledger](../../burnside-joint/STATUS.md).

There is an alternative via the two source commutations
$[r,r^Z]=[r,(r^g)^Z]=1$.
Apply the commuting-conjugate theorem to $r^Z$ with shift $Z^{-1}$
and partner $(r^g)^Z$. This gives $\langle r,r^g\rangle$ finite.
Adjacency gives $\langle r,g\rangle=\langle g,g^{P^{-1}}\rangle$
finite, then $\langle P,g\rangle$ finite. Thus the original two
commutations also admit a proof without the locally finite radical.

## A test on any two indices

Let $P_i=P^{g^i}$ and $J_{ij}=J(g^i Z g^{-j})$, with indices modulo
five. For distinct $a,b$ it suffices to have
$$
 J_{aa}=J_{ba},\qquad J_{ab}=J_{bb}.
$$
Indeed $(P_bP_a^{-1})^Z$ then centralizes $P_a,P_b$.
As above, $\langle P_a,P_b\rangle$ is finite. Adjacency with shift
$g^{b-a}$ gives $\langle P_a,g\rangle$ finite since $b-a$ is a unit.
This contains $P$ and proves the assertion. Thus in an infinite marked
pair at most ten off-diagonal entries can agree with their own column's
diagonal entry, at most one for each unordered pair of indices.

## Orbit formulation

Put $D=\langle P,P^g\rangle$. In the ordinary group the orbit of $r$
under $D$ has size **one or infinity**. A finite orbit puts $r$ in a
finite normal subgroup of $D$ by [FCNormal](../Burnside5/Core/FCNormal.lean).
The quotient by that subgroup is cyclic of order at most five, so $D$
is finite. The descent above applies. Conversely $r=1$ in $R$.
No a priori bound on the orbit is necessary.

More generally, [Ascent.lean](../code/orbit/Ascent.lean) proves that for
any exponent-five $G=\langle a,t\rangle$ and $H=\langle a,a^t\rangle$,
$$
 \mathrm{FC}(H)=H\cap\mathrm{FC}(G).
$$
Here $\mathrm{FC}$ denotes the subgroup of elements with finite conjugacy
class. The inclusion from right to left is immediate. For the other,
pass to $G/\mathrm{FC}(G)$, which has trivial FC-centre by
[FC.rigid](../Burnside5/Core/FC.lean). In this quotient the centralizer
of the image of $H$ is trivial by
[Triple.central_core](../Burnside5/Core/TripleCentral.lean). A nontrivial
finite normal subgroup of that image would have a nonidentity fixed
point for conjugation by the image, by counting orbits modulo five.
Thus the image of $H$ has no nonidentity finite conjugacy class, again
by the torsion FC lemma. The result follows. This argument may be
iterated for adjacent subgroups **containing** the element. The
[first-step obstruction](DIRECTION.md) explains the difficulty of
applying it to the earlier fixed-line correction.

## What the simulations decide

For the proposed $Z=\mathtt{AABAACCaBcAAbcbcBCb}$ on $x,v,s$,
$J(Z)=W$ in both tests. There $[P,P^Z]\ne1$. In fact, always
$$
 J(Z)=[E_1,V_1]\,[P,P^Z].
$$
Consequently the simultaneous correction and $[P,P^Z]=1$ together
would give $W=[E_1,V_1]$ in $B$, the [original shear criterion](JOINT.md).
Both conditions hold if $B$ is finite. For the second, $P$ has weight
at least two and $Z$ at least three in $\langle x,v,s\rangle$, whose
finite image has class six. For the first use this and the original
finite identity. The two comparisons provide a separate route.
In both auxiliary calculations replacing $Z$ by $g^i Zg^{-j}$
retains the corrected value since $g$ has weight at least five and
the map on corrections sees only weight three.
