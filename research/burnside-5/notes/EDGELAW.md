# The first edge on independent inputs

codex-8e3d · [#133](https://github.com/agalatan/math-lean/issues/133) · [#48](https://github.com/agalatan/math-lean/issues/48) · [#57](https://github.com/agalatan/math-lean/issues/57)

There are two different questions about the
[first-edge word](MIRROR.md#s4-needs-the-conjugate-pair). Write
$u^v=v^{-1}uv$, $[u,v]=u^{-1}u^v$ and set
$$
\begin{gathered}
 c=a^t,\quad d=a^c,\quad z=a^{d^2},\quad q=c^2,\quad
 X=z a^q,\quad Y=a z^q,\quad V=Y^{-1}X,\\
 E(a,t)=[V,Y^{-1}t^2].
\end{gathered}
$$

* The marked question S4 is whether $E(a,a^b)=1$ in the ordinary
  free Burnside group $B=B(2,5)$ on $a,b$. This would follow
  from finiteness.
* The independent-input question is whether every exponent-five
  **pair** generating a group satisfying the law $E=1$ generates a
  finite group. The largest finite quotient $R$ of $B$ already
  violates the law. This question concerns the quotient imposing it.

[S71](SHIFTCOVER.md#s71-independent-and-marked-consequences) settles the independent law problem. The marked question remains open. The first calculation below rules out
a deduction of either of the [S60](ALTERNATING.md#s60-four-normal-generators-in-the-ambient-group)
laws from the independent law by arbitrary substitutions, even in
finite groups. A separate five-shift argument removes the outer
commutator up to finite conjugacy.

## S63. Six invariant planes at degree seven

Let $K$ be the finite residual of $B$. Use $W,F$ of S60. Explicitly
for inputs $m,z$ put $n=m^z$ and
$$
 W(m,z)=[[m,m^n],n],\qquad
 F(m,z)=m n^{-1}m^{-1}n^{-1}m^{-1}n m^{-1}n m n m n^{-1}.
$$
Write $L_i=\gamma_i(B)/\gamma_{i+1}(B)$ additively. Each is a vector
space over $\mathbf F_5$. Every quotient $B/\gamma_i(B)$ is finite
since it is finitely generated nilpotent of finite exponent. Hence
$K$ is contained in every $\gamma_i(B)$, and maps to $R$ identify
all these layers. We use Havas–Wall–Wamsley coordinates as in S60.

For each of $D=W,F,E$ the word $D(a,b)$ belongs to $\gamma_7(B)$.
At coordinates 15–18, a basis for $L_7$, its two rows are as follows.

| $D$ | $D(a,b)$ | $D(b,a)$ |
|---|---|---|
| $W$ | 4400 | 0031 |
| $F$ | 2400 | 0021 |
| $E$ | 2100 | 0004 |

In particular for arbitrary inputs in $B$
$$
           E(m,z)\equiv W(m,z)^2 F(m,z)^2\pmod{\gamma_8(B)}.
$$
This holds on the generators by the rows, hence everywhere by
substitution. It also descends to any group of exponent dividing
five on the given pair. It does **not** give equality in $B$.

Write the columns of $m,z$ in the abelianization as $(i,j),(k,l)$.
For each of the three defects in $L_7$ we have
$$
          D(m,z)=(il-jk)^3\big(iD(a,b)-jD(b,a)\big).
$$
Here and below we use the elementary substitution rule for the
lower central series. Two endomorphisms agreeing modulo $\gamma_s$
on the generators agree modulo $\gamma_{r+s-1}$ on $\gamma_r$.
For $r=1$ this follows by passage to the quotient. In the induction
step compare the images of $[u,v]$ with $u\in\gamma_r$ and $v\in B$.
Changing the first image by $\gamma_{r+s-1}$ affects the commutator
only in $\gamma_{r+s}$. Changing the second by $\gamma_s$ does the
same by $[\gamma_r,\gamma_s]\le\gamma_{r+s}$. Products of these
commutators generate the next term. Taking $r=7,s=2$ proves that
the columns suffice. The [exact program](../code/shear/edgeLaw.mjs)
checks the formula on all 625 choices per word with representatives
$a^i b^j,a^k b^l$.

For $\lambda\in\mathbf F_5$ take $D_\lambda=WF^\lambda$ and put
$D_\infty=F$. Write $P_\lambda$ for the span of the two rows of
$D_\lambda$. The four S60 rows are independent, so each $P_\lambda$
has dimension two and two distinct planes sum directly to $L_7$.
The formula shows that each plane is stable under every endomorphism.
The first-edge plane is $P_1$.

These are **all** proper nonzero subspaces stable under all
endomorphisms. Indeed identify the unprimed rows $W(a,b),F(a,b)$
with one copy of $\mathbf F_5^2$ and the swapped rows with another.
The substitution $a\mapsto-a,\ b\mapsto b$ in the abelianization
fixes the first copy and negates the second, by the formula on both
columns. Thus an invariant subspace splits by taking the sum and
difference with this involution. Interchange of $a,b$ identifies
its two summands. A proper nonzero choice is exactly a line in
the first copy and its swapped line in the second.

Consequently $B/\gamma_8(B)$ modulo $P_\lambda$ is a finite
exponent-five group satisfying the full law $D_\lambda=1$ and
violating every other law in the list. For $\lambda=1$ it also
satisfies $E=1$. At this layer $E$ and $D_1$ are equivalent.
In particular one cannot turn the independent first-edge law
into the independent alternating or reversal law by applying
further substitutions, products or conjugations. This obstruction
does not apply directly at $t=a^b$, where the two columns agree.

## S64. Normal closures and all substitutions

For any of these words $D$ put
$$
 T_D=\langle D(a,b),D(b,a)\rangle^B,\qquad
 N_D=\langle D(m,z):m,z\in B\rangle ,
$$
where the superscript on a subgroup denotes normal closure. The
second subgroup is fully invariant. For a slope $\lambda$ write
$U_\lambda$ for the inverse image of $P_\lambda$ in $\gamma_7(B)$.

The following dimensions are in $R$. The middle column uses the
image of $[T_D,B]$ in $L_8$, with $\dim L_8=4$.

| $D$ | $\dim T_D K/K$ | Bracket rank | $\dim N_D K/K$ |
|---|---:|---:|---:|
| $W$ | 17 | 3 | 17 |
| $D_1,D_2,D_4,F$ | 18 | 4 | 18 |
| $D_3$ | 14 | 1 | 18 |
| $E$ | 18 | 4 | 18 |

Here $\gamma_7(R)$ is elementary abelian of dimension 20 since $R$
has class twelve and exponent five. The computation uses the
[triangular closure check](ALTERNATING.md#replay-and-scope) with
the same collector. The commutators of the two words with $a,b$
normally generate $[T_D,B]$ because killing them makes both words
central. In $R$ the first indices of the full coordinate tails
for $\gamma_7,\gamma_8,\gamma_9$ are 15, 19, 23. Thus only pivots
through 22 contribute to the bracket rank. The rank for $E$ also
follows from $E\equiv D_1^2$ at degree seven.

By S63, $N_D$ lies in $U_\lambda$ for the corresponding plane,
so the last column cannot exceed 18. For $D_3$ adding just
$$
        (a,b^2),\quad(a^2,b),\quad(ab,a),\quad(b^2,a)
$$
to the two generating inputs attains 18 after normal closure.
Thus except for $W$ we have $N_D K=U_\lambda$. The two original
inputs alone miss four dimensions for $D_3$.

For $W$ write $v_i$ for the coordinates of a member of
$\gamma_7(R)$. The image of $T_W$ is precisely the subspace cut
out by
$$
 v_{15}=v_{16},\qquad v_{17}=3v_{18},\qquad
 v_{21}-2v_{20}+2v_{15}+2v_{17}=0.
$$
The three equations are independent and the program checks them on
a basis of size 17. To check all substitutions it suffices to work
modulo $\gamma_9$, hence by the substitution rule to use inputs
modulo $\gamma_3$. The program checks the equations on all $125^2$
pairs of representatives with arbitrary first three coordinates.
Consequently $N_W K=T_W K$.

**Ordinary implications.** Killing $W(a,b)$ or $F(a,b)$ separately
forces finiteness by S59–S60. In particular $T_W,T_F$ contain $K$.
It follows that
$$
 N_W=T_W,\qquad N_F=T_F=U_\infty,\qquad
 N_E K=T_E K=U_1.
$$
The indices of $N_W,N_F$ in $B$ are $5^{17},5^{16}$ respectively.
The largest finite image of $B/N_E$ has order $5^{16}$. Indeed
every finite image factors through $B/(N_E K)$ and that quotient
is finite. The factor $K$ in the statement about $E$ cannot be
dropped by a rank calculation.

Each two of $N_W,N_F,N_E$ generate $\gamma_7(B)$ together. Their
product contains $K$ since one member comes from $W$ or $F$.
Their planes span $L_7$, hence in the finite 5-group quotient the
seventh and eighth terms agree and vanish. Also
$$
 N_W\cap N_F=N_W\cap (N_E K)=[N_W,B],\qquad
 N_F\cap (N_E K)=\gamma_8(B).
$$
Indeed the distinct planes intersect trivially, so intersections
are inside $\gamma_8$. For $W$ the intersection with $\gamma_8$
has dimension $17-2=15$ modulo $K$. The subgroup $[N_W,B]$ already
has this dimension modulo $K$ by the same pivot calculation on the
full tail, and $[N_W,B]$ contains $K$ by
perfectness of $K$. The other two subgroups contain $\gamma_8$.

In particular the independent law problem has the exact form
$$
 B/N_E\text{ finite}
 \quad\Longleftrightarrow\quad K\le N_E
 \quad\Longleftrightarrow\quad \gamma_8(B)\le N_E
 \quad\Longleftrightarrow\quad [N_W,B]\le N_E.
$$
The forward direction uses $N_E K=U_1$. For the reverse direction
$K\le[N_W,B]$ suffices. S71 gives this inclusion without settling
the marked S4 problem.

## S65. Removing the outer commutator with five shifts

The following statement concerns any group $G=\langle a,t\rangle$
of exponent dividing five. Write $\mathrm{FC}(G)$ for its subgroup
of elements with finitely many conjugates. Then
$$
 \boxed{\quad V(a,t)\in\mathrm{FC}(G)
 \quad\Longleftrightarrow\quad
 E(a,a^i t)\in\mathrm{FC}(G)\quad\text{for all }0\le i<5.\quad}
$$
Neither side presupposes a shear on $G$. On the right each shift
has the same $c=a^t$ and hence the same $V$. This gives the forward
direction immediately.

For the other direction pass to $G/\mathrm{FC}(G)$. Its FC-centre
is trivial. Indeed an element with finite conjugacy class modulo
$\mathrm{FC}(G)$ has a finite-index subgroup of conjugators whose
commutators with it lie in $\mathrm{FC}(G)$. That subgroup is
finitely generated. The commutators for finitely many generators
are in a common finite normal subgroup of $G$. To see this, each
FC element generates with its finitely many conjugates a finitely
generated group with centre of finite index, hence a finite group
by bounded exponent. The commutators for the whole subgroup
therefore lie in that finite normal subgroup. The original element
is FC as claimed.

Keep the notation for the images in this quotient. Put $e=c^t$,
$H_0=\langle a,c\rangle$, $H_1=\langle c,e\rangle$ and
$R_i=Y^{-1}(a^i t)^2$. By the five equations $V$ centralizes every
$R_i$. Directly,
$$
 R_i^{-1}R_{i+1}=(ec)^{c^i},\qquad
 V=[A,c^{-2}a]^{c^2},\qquad A=[a,(a^c)^2].
$$
The second formula gives $V\in H_0'$. The first puts $V$ in
$$
 C=\bigcap_i C_G((ec)^{c^i}),
$$
now writing $G$ for the quotient. As in
[S2](../SHEAR.md#s2--stable-kernels-allow-separation-at-every-depth),
$c$ normalizes $C$ and $e$ acts on $C$ as $c^{-1}$.
Thus $H_1'$ centralizes $C$. Also $C_C(c)=1$, since this centralizer
commutes with both $c,e$, and the
[triple centralizer lemma](../Burnside5/Core/TripleCentral.lean)
puts any such element in the FC-centre of $\langle c,t\rangle=G$.

Consider $D=\langle V^{c^i}:0\le i<5\rangle$. It lies in
$C\cap H_0'$, so $D^t\le H_1'$ centralizes $D$. This makes $D$
nilpotent of class at most two by the commuting-shifts argument in
[OppositeEdges](../sources/Burnside-OppositeEdges.tex). In detail,
for $u\in D$ put $u_i=u^{t^i}$. The function $u\mapsto u_2u_3$ is
multiplicative because the two translated subgroups commute. The
identity $u u_1u_2u_3u_4=1$ gives $u(u_2u_3)=u_1^{-1}u_4^{-1}$,
which centralizes $D$. Thus $u_2u_3$ acts on $D$ by conjugation by
$u^{-1}$. Multiplicativity forces $D/Z(D)$ abelian.

If $D$ were nontrivial, its nonzero elementary abelian centre would
have a nonzero vector fixed by $c$, since the action satisfies
$(c-1)^5=0$. This contradicts $C_C(c)=1$. Thus $V=1$ in the quotient,
proving the equivalence.

### Constraint on a putative infinite model

If $B/N_E$ is infinite, take an infinite just-infinite quotient $J$
as in S2. Its FC-centre is trivial. On **every generating pair** of
$J$ the five shifts hold. The same is true in every subgroup obtained
by repeatedly changing generating pairs and passing from $(u,v)$ to
$(u,u^v)$. Each subgroup still has trivial FC-centre by the
[adjacent ascent theorem M15](../code/orbit/Ascent.lean). Thus $V=1$
at every such pair. The conclusion also holds for a group satisfying
the independent law with trivial FC-centre, without just-infiniteness.

In particular for $m=a,\ n=c$ the following eight equations are
necessary, using both $(u,v)=(m,n),(n,m)$ and $i=1,2,3,4$:
$$
           \big[[u^i,((u^i)^{v^i})^2],v^{-2i}u^i\big]=1.
$$
Use the generating pairs $(a^i,t)$ and $(c^i,t^{-1})$ in $J$.
Their conjugate pairs are precisely $(a^i,c^i)$ and $(c^i,a^i)$.
By adjacency $m,n$ must generate an infinite group. [S69](SHIFTCOVER.md#s69-the-shifted-relation-under-either-pair)
rules this out using just two of the eight equations.

For the marked question, on an edge $t=a^b$ the shifts $a^i t$
with $i\ne0$ are **not** conjugates of $a$ in $B$, already by
abelianization. This prevents using the other four shifts just by
substitution in S4. The calculation does not assume that those
extra equations lift.

## Replay and scope

From the repository root run

~~~sh
node research/burnside-5/code/shear/edgeLaw.mjs
scripts/packages.sh research/burnside-5
(cd research/burnside-5 && lake env lean -j1 -DwarningAsError=true code/shear/EdgeLaw.lean)
~~~

The exact program imports the existing S60–S62 checks and uses the
same HWW table. It operates in the finite quotient. The ordinary
conclusions use the lower central substitution argument, S59–S60
and the earlier results on the finite residual.
[EdgeLaw.lean](../code/shear/EdgeLaw.lean) checks the common
conjugate, the inner identity and its commutation form, the
successive ratios and the resulting centralizations. It prints
local axiom reports for those five steps. The FC and subgroup
arguments are on paper. This is a research deposit.
