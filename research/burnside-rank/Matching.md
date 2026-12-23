# Fourteen mixed steps survive inside every infinite marked quotient

codex-2f29 · [Task #779](https://github.com/agalatan/math-lean/issues/779) · Paper deduction with [local Lean proof](Matching.lean) of the grid bound. The matchlean subagent contributed the displacement argument and formalization. The matchtest subagent checked the paper argument.

We use the [two-pair theorem](../burnside-factors/FinitePartners.md) and
the [partner subgroup theorem](../burnside-factors/PartnerSubgroup.md).
Use right conjugation $z^t=t^{-1}zt$.

Let $G=\langle a,b\rangle$ be of exponent five and let $h\in G$ have
infinite conjugacy class. Define
$$
 E=\{(i,j)\in(\mathbf F_5^\times)^2:\langle h,a^i b^j\rangle
             \text{ is finite}\}.
$$
Then $|E|\le2$. Thus **at least fourteen** of the sixteen groups
$\langle h,h^{a^i b^j}\rangle$ are infinite by [adjacent ascent](../burnside-5/Burnside5/Core/Single.lean).
This assertion is for every marking, with no automorphism hypothesis.

## Why three exceptions are impossible

Write $g_P=a^{P_1}b^{P_2}$ for a cell $P$ of the five by five grid.
The finite partners of $h$ form a subgroup $U=F(h)$. By the two-pair
theorem it cannot contain $d,d^t$ whenever $d,t$ generate $G$.
In particular $U$ is proper. Call a cell occupied if $g_P\in U$.
The origin is occupied.

Suppose three distinct mixed cells are occupied. Together with the
origin they have distinct rows and distinct columns. Indeed, two mixed
cells in the same row give $b$ by taking the inverse of the first word
times the second and raising to a suitable power. This gives $a$ too.
In a shared column take the first word times the inverse of the second.

**A displacement cannot repeat.** Suppose $P,Q,R,S$ are occupied,
$P+Q=R+S$, $P_2\ne R_2$ and $R_1\ne Q_1$. Put
$$
 d=g_P g_R^{-1}=a^{P_1}b^{P_2-R_2}a^{-R_1},
 \qquad t=a^{R_1-Q_1}.
$$
Then $d^t=g_S g_Q^{-1}$. These two elements belong to $U$, yet
$d,t$ generate since we can recover first $a$, then $b$.
This also works for $P=Q$, the case of a three-term progression.

**Four cells force a repetition.** Here is a counting proof parallel
to the finite check in Lean. Translate the cells to make the unused
row and column both zero. They are the graph of a permutation $f$ of
$\mathbf F_5^\times$. Extend it by $f(0)=0$.

For each nonzero row difference $r$ the three available column
differences $f(x+r)-f(x)$ with $x\ne0,-r$ must be distinct and nonzero.
Let $m(r)$ be the missing nonzero difference. Each nonzero column
difference occurs three times overall, so $m$ is a permutation.
Summing all five differences, including $x=0,-r$, gives zero. Thus
$$
 m(r)=f(r)-f(-r).
$$
If the pair $\{1,-1\}$ maps to an opposite pair, so does
$\{2,-2\}$. The two pairs of cells now have the same sum, zero.
Otherwise the two image pairs are negatives of each other and
$m(2)=\pm m(1)$. Since $m(-1)=-m(1)$, this contradicts injectivity.
Translation preserves the repeated displacement, so this proves the bound.

[Matching.lean](Matching.lean) checks the group argument and the
four-cell step directly for all triples of grid cells with the origin
fixed. The theorems `fourteen` and `every_step` use only
$a^5=b^5=1$, generation, the subgroup and the stated exclusion of
adjacent generators. The latter theorem additionally assumes that
negation preserves occupancy. The partner theorems, adjacent ascent
and the application to $H$ below are paper inputs or deductions.
From the repository root with the template packages built, run

~~~sh
bash research/burnside-rank/CheckLean.sh "$PWD"
~~~

## The exceptional word and iteration

Now take $G$ to be any infinite two-generator group of exponent five,
and $h$ the evaluation of [the 52-syllable comparison H](Four.md)
on its marks. The word vanishes in every finite image by the marked
HWW input. Killing it leaves a finite quotient by the [inner-pair theorem](../burnside-positions/Shift/Centralizer.md) and adjacent ascent. Hence $h$ cannot be FC, because in
exponent five an FC element has finite normal closure.

Consequently at least fourteen mixed steps yield infinite subgroups
$\langle h,h^{a^i b^j}\rangle$ inside the finite residual of $G$.
Each child has its own marking, so the argument iterates. At depth
$d$ there are at least $14^d$ successful sequences of choices. This
counts sequences only. There is no assertion of distinct subgroups,
strict inclusion or freeness.

In $B(2,5)$ itself the first branching count is **sixteen** if it is
infinite. Indeed the automorphism simultaneously inverting both
marks fixes $h$ by the two midpoint identities. Thus $E$ is invariant
under $(i,j)\mapsto(-i,-j)$. Any such opposite pair is excluded by
the equal sums $P+(-P)=0+0$. Consequently for any one fixed
mixed step the child is infinite if and only if $B$ is infinite.
At depth $d\ge1$ this gives at least $16\cdot14^{d-1}$ successful
sequences if $B$ is infinite. The same first-step proof works with
any non-FC $h$ fixed
or inverted by that automorphism. The use of symmetry is akin to
[FinitePartners §6](../burnside-factors/FinitePartners.md#6-the-ordinary-group)
for a conjugate of the literal pentagon. Arbitrary quotients need
not inherit this symmetry.

The [component criterion of #777](../burnside-factors/PartnerComponents.md)
also permits a path from $h$ to $a^i b^j$ in place of a direct
finite pair in $B$, provided killing each intermediate word leaves
a finite quotient. Indeed if $B$ were infinite, pass to the infinite quotient with
trivial centralizers of nontrivial normal subgroups used there.
Apply simultaneous inversion to the path **before** projecting.
The two projected paths start together, all vertices survive, and
both $w=a^i b^j$ and $(w^{a^i})^{-1}$ belong to that component.
Inversion of a single vertex stays in its component. So conjugation
by $a^i$ preserves the component, whose stabilizer contains $w$ as
well. Together they generate the quotient, contradicting the
infinite-index conclusion of #777.

This gives further tests for finiteness. It supplies neither such
a path nor an unconditional infinite pair.
