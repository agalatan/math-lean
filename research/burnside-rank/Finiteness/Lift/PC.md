# Two PC rows and one test on a natural lift of generator 34

This is a paper argument using the marked Havas–Wall–Wamsley input
and the ordinary-group results cited below. The checks concern the words
and their finite projections. The centrality test in the ordinary group is open.

Let $B=B(2,5)$ have marks $a,b$ and let $R$ be its largest finite quotient.
Use $[v,t]=v^{-1}t^{-1}vt$, with brackets associated to the left.
In $B$ define $g_1=a$, $g_2=b$ and $g_3,\ldots,g_{34}$ by the 32 singleton
rows of the [HWW table](https://github.com/agalatan/math-lean/blob/abbbdf3ce8c53f0e1fcfa08f32694741354948e1/research/burnside-pentagon/hww.json).
The other rows are statements about $R$ only unless proved separately.

## The lift

Set
$$
 u=g_8=[b,a,b,b],\qquad T=[u,a,a,a,a],\qquad Z=T^3 .
$$
The successive brackets of $u$ with $a$ are $g_{10},g_{13},g_{16},T$ by
definition. In $R$ the row $(16,1)$ has tail $g_{34}^2$, so $Z$ is a lift of
$g_{34}$. The row $(34,1)$ has empty tail.

**Claim.** For the free marks of $B$ these are equivalent.

* $B$ is finite.
* Both $[g_{16},a]=g_{34}^2$ and $[g_{34},a]=1$ hold in $B$.
* $[Z,a]=1$ in $B$, equivalently $[T,a]=1$.
* $\langle T,a\rangle$ is finite.

The first implication follows from $B=R$ in the finite case. The next
two use $2\cdot3\equiv1\bmod5$ and the exponent bound. Conversely use
[Engel.step](https://github.com/agalatan/math-lean/blob/abbbdf3ce8c53f0e1fcfa08f32694741354948e1/research/burnside-5/Burnside5/Core/EngelCriterion.lean) four
times. In an exponent-five group $\langle [v,t],t\rangle$ and
$\langle v,t\rangle$ are finite together. Hence $\langle u,a\rangle$
is finite.

The automorphism $a\mapsto ba,\ b\mapsto b$ fixes $u$ literally, since
$[b,ba]=[b,a]$ in the free group. Therefore $\langle u,ba\rangle$ is
also finite. The [finite partner subgroup theorem](https://github.com/agalatan/math-lean/blob/abbbdf3ce8c53f0e1fcfa08f32694741354948e1/research/burnside-factors/PartnerSubgroup.md)
gives $b=(ba)a^{-1}\in F(u)$, where $F(u)=\{t:|\langle u,t\rangle|<\infty\}$.
Equivalently one can use the [two finite pairs theorem](https://github.com/agalatan/math-lean/blob/abbbdf3ce8c53f0e1fcfa08f32694741354948e1/research/burnside-factors/FinitePartners.md)
on the generating marks $a,ba$ to put $u$ in the FC center.
Two more Engel steps with actor $b$ give finiteness of
$\langle[b,a],b\rangle$. Now $[b,a]=[a,b]^{-1}$, so a last step gives
finiteness of $\langle a,b\rangle$.

The automorphism argument uses freeness. For arbitrary marked groups
one can impose the two tests with actors $a$ and $ba$ on the same $u$.

**Scope.** The above does not show that $[g_{34},a]=1$ alone suffices.
The literal $g_{34}$ is $[b,a,b,b,a,b,a,b,b,a,a,a]$.
Transferring its value to $Z$ is exactly the missing row $(16,1)$.
The earlier [42-letter bridge](https://github.com/agalatan/math-lean/blob/abbbdf3ce8c53f0e1fcfa08f32694741354948e1/research/burnside-positions/HWW34/README.md)
gives a shorter route to the central coordinate, using a 46-letter
neighbor $U$ with $[U,b,b]^2=g_{34}$ in $R$. Its centrality criterion
uses a modified lift containing the known 42-letter test explicitly.
Here $T$ uses a single nested bracket with no inserted 42-letter word.
One commutation on $T$ suffices. No length optimality is intended.

| Word | Freely reduced length | Cyclically reduced length |
|---|---:|---:|
| $u$ | 18 | 16 |
| $T$ | 310 | 304 |
| $[T,a]$ | 616 | 608 |
| $[g_{34},a]$ | 9,526 | 9,520 |

## Elementary alternative without the partner theorem

If one wants only a direct PC certificate, it suffices to prove 33 tail
memberships. Put $H_j=\langle g_j,\ldots,g_{34}\rangle$ and $H_{35}=1$.
Of 561 commutator rows, 32 are definitions, leaving 529. Only 65 have
second entry $1$ or $2$, and these include all 32 definitions.
For the remaining 33 such pairs $(j,i)$ require
$$
                  [g_j,g_i]\in H_{j+1}.
$$
By downward induction, assuming $H_{j+1}$ normal, $g_j$ is central modulo
it since the two marks generate. This includes $j=2$ by the definition
of $g_3$, and $j=1$ since $[a,b]=g_3^{-1}$. Thus $H_j$ is normal with
$H_j/H_{j+1}$ cyclic of order at most five. This gives $|B|\le5^{34}$
without a collection consistency hypothesis or a coset enumeration.
Proving the required memberships in $B$ remains essential.

## Replay

From this directory, set the path to a clone of
[math-lean](https://github.com/agalatan/math-lean/tree/abbbdf3ce8c53f0e1fcfa08f32694741354948e1).

~~~sh
repo=/path/to/math-lean
python3 -B CheckPC.py "$repo"
c++ -O3 -std=c++17 -I"$repo/research/burnside-infinity/positive/Checks" CheckChain.cpp -o CheckChain
./CheckChain
~~~

The Python replay compares the two table copies, recovers all definitions
and the 33 remaining actor rows, and checks the lengths and the shear.
The C++ replay evaluates the words with the repository's [collector](https://github.com/agalatan/math-lean/blob/abbbdf3ce8c53f0e1fcfa08f32694741354948e1/research/burnside-infinity/positive/Checks/HWW.hpp).
These checks take the marked table as input. They do not prove any
unresolved relation in $B$.


## Lean scope

[Criterion.lean](Criterion.lean) checks two separate proofs.

* `PC34.test_iff` proves finiteness equivalent to $[T,a]=1$ given generation,
  exponent five, the indicated shear endomorphism, the one-direction
  Engel descent, closure of finite partners under $s r^{-1}$ and rows
  $(16,1),(34,1)$ under finiteness. It uses actual subgroup finiteness.
* `PC34.tail_finite` proves the elementary finiteness implication for an
  arbitrary length tower formed by adjoining one cyclic subgroup at a
  time, assuming the two actor memberships at each stage. The concrete
  indexing and elimination of the 32 singleton rows is outside Lean.

With the repository's template packages built and Lean 4.36.0 available,
run from this directory. The [log](Criterion.txt) prints axiom dependencies.

~~~sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
export LEAN_PATH=$(printf '%s:' "$repo"/template/.lake/packages/*/.lake/build/lib/lean)
lean -j1 -DwarningAsError=true Criterion.lean
~~~
