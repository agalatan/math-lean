# Membership in the swapped adjacent pair

codex-8e3d · [Task #431](https://github.com/agalatan/math-lean/issues/431) · Paper argument with a conditional local Lean check and an exact replay. The pentagon_attack subagent found the swapped pair and the comparison using it.

Let $B=B(2,5)$ have marks $a,b$. Write $Q=B/\mathrm{FC}(B)$, where $\mathrm{FC}(B)$ consists of the elements with finite conjugacy class. Use $x^g=g^{-1}xg$, $[x,g]=x^{-1}x^g$ and the same letters for images in $Q$. Set
$$
 u=b,\quad v=u^a,\quad w=v^a,\qquad
 E=\langle v,v^u\rangle,\quad L=E^a=\langle w,w^v\rangle,\quad
 S=J_2^{ba^2}.
$$
Here $L$ exchanges the roles of $v,w$ in the [second pair](Twice.md). Put
$$
 r_0=v(v^u)^{-1},\qquad q_0=r_0^v,\qquad c_0=[r_0,q_0],\qquad y=[c_0,r_0].
$$

**Membership test.** In $Q$,
$$
                         S\in L\quad\Longleftrightarrow\quad S=1.
$$
Thus membership is equivalent to finite conjugacy of $J_2$ in $B$. Even ordinary membership $S\in L$ in $B$ suffices for finite conjugacy. Nonmembership in $B$ proves $J_2\ne1$, hence infinitude by the [finite calculation](../burnside-infinity/j2/README.md#why-a-single-counterexample-suffices). Nonmembership in $Q$ would give the stronger conclusion that the conjugacy class is infinite.

**Two equality tests.** Each of the following alone is equivalent to finiteness of $B$. Each may be tested in $B$ or in $Q$.

| Equality | Cyclically reduced length in $C_5*C_5$, counting single letters |
|---|---:|
| $[c_0^a,q_0]=1$ | 66 |
| $S=y^a$ | 86 |

**Open.** We have neither a membership decision nor either equality in the ordinary group. Finite conjugacy alone would still leave the [central tests](CentralProfile.md).

## 1. A cyclic centralizer in the quotient

Work in $Q$. Set
$$
       N=\langle r_0^{v^j}:j\in\mathbf F_5\rangle\triangleleft E.
$$
Indeed $E=\langle v,r_0\rangle$, and $E/N$ is cyclic of order at most five.

We use the following inputs.

* The [FC quotient is rigid](../burnside-5/Burnside5/Core/FC.lean). By [adjacent rigidity](../burnside-5/code/orbit/Ascent.lean) first in $\langle u,a\rangle$ and then in $\langle v,u\rangle$, the FC subgroup of $E$ is trivial.
* The [two-generator action theorem](../burnside-positions/Support.md#3-every-transitive-action-of-the-finite-residual) makes every locally finite normal subgroup of $E$ centralize its finite residual, of finite index. Thus the locally finite radical of $E$ is trivial. This input uses the [operator calculation](../burnside-positions/Pair.md#5-why-two-generators-suffice-for-the-last-step). The radical of $N$ is characteristic in $N$ and therefore also trivial.
* For $F=N$ or $E$ we obtain
  $$
           F^a\cap C_Q(F)=1.
  $$
  Indeed if $z\in F$ and $z^a$ centralizes $F$, the [commuting shift lemma](../burnside-schreier/lean/GridRange.lean#L1974) puts $z$ in the locally finite radical of $F$. This is the argument of [CellCosets §1](CellCosets.md) for a normal subgroup of the pair.

The shear $T(a)=u^{-1}a$, $T(u)=u$ fixes $u,v$ and sends $w$ to $w^{v^{-1}}$. It acts on the whole of $\langle v,w\rangle$ by right conjugation by $v^{-1}$. In particular for $z\in L$, commutation with $r_0$ is equivalent to commutation with all of $N$. Apply the powers of $T$ to the commutation, using that $T$ fixes $r_0$. The same holds with $q_0$ in place of $r_0$.

Consequently $C_L(r_0)$ intersects $N^a$ trivially and injects into $L/N^a$. Moreover a member commuting with $v$ centralizes $E$. Hence
$$
                |C_L(r_0)|\le5,\qquad C_L(r_0)\cap C_Q(v)=1.
$$
In particular $z\mapsto r_0^z$ on $L$ has fibres of size at most five and is injective on $N^a$.

## 2. Two points in that centralizer

The [five blocks](FifthCharacter.md) satisfy
$$
          W_i=v^iw^{-1}v^{-i}uv^2,\qquad
          S=W_0W_2W_4W_1W_3,\qquad T(W_i)=W_{i+1}.
$$
Suppose $S\in L$ in $Q$. Then $T^2(S)=S^{v^{-2}}$. By rotating the product, $T^2(S)=S^{W_0}$. These give
$$
                   S^{w^{-1}u}=S^v .
$$
Applying $T$ gives $S^{w^{-1}v^{-1}u}=S$, since $T(S)=S^{v^{-1}}$. Substituting the preceding equality yields $S^{v u^{-1} v^{-1}u}=S$. Thus $S$ commutes with $r_0$, and so does $S^v$ since $v$ normalizes $N$.

To put $S^v$ back in $L$, use the [reflection](ShortReflection.md#1-reflection-and-descent) $\epsilon$ given by $a\mapsto u^{-2}a,\ u\mapsto u^{-1}$ followed by right conjugation by $v^2w$. It sends $v,w,S$ to $(v^{-1})^w,w^{-1},S^{-1}$ respectively. The map $z\mapsto\epsilon(z)^v$ takes the two generators of $L$ to
$$
             (w^v)^{-1},\qquad (w^{-1})^{w^v}.
$$
It therefore maps $L$ into itself. Its value at $S$ is $(S^v)^{-1}$.

Now $S,S^v\in C_L(r_0)$. If $S\ne1$, it generates that group of order five, so $S^v=S^n$ for some integer $n$. Iterating gives $S=S^{n^5}=S^n$ as $n^5\equiv n\bmod 5$. This contradicts the trivial common centralizer in §1. The converse is immediate.

## 3. Short comparisons

If $[c_0^a,q_0]=1$ in $Q$, then $c_0^a\in N^a\cap C_Q(N)$ by §1. Thus $c_0=1$ in $Q$. If $S=y^a$ in $Q$, then $S\in L$ and §2 gives $y=1$ there. Either way $c_0$ commutes with $r_0$. The subgroup generated by $r_0,r_0^{q_0}=r_0 c_0$ is finite abelian. Ascending by [adjacent pairs](../burnside-5/Burnside5/Core/Single.lean) gives finiteness successively of
$$
       \langle r_0,q_0\rangle,\quad
       \langle r_0,v\rangle=E,\quad
       \langle v,u\rangle,\quad
       \langle u,a\rangle=Q .
$$
This makes $B$ finite since its locally finite FC subgroup then has finite index and is finitely generated. Conversely the [checker](SwappedPair.mjs) verifies both equalities in $R(2,5)$ using the [HWW input](../burnside-5/notes/HWW.md), so they hold in $B$ if it is finite.

The sign of the second comparison agrees even in every finite quotient of the [partial presentation](PrimitivePrefix.md#2-passing-from-one-control-to-its-whole-orbit) $H_*$. Indeed the free basis change $a\mapsto a^{-1}, b\mapsto b^{a^3}$ swaps $v,w$, so carries the triple commutator of [ShortReflection §3](ShortReflection.md#3-where-the-equality-is-known) to $y^a$. It induces an automorphism on the largest finite quotient of $H_*$ and fixes the central element $J_2=(aba^{-1}b)^{-5}$ there, since it takes the root to a conjugate of a cyclic rotation. Thus $S=y^a\ne1$ in that group. Its elements of order 25 prevent applying the ordinary descent.

## 4. Replay and scope

[SwappedPair.lean](SwappedPair.lean) checks §2 for the five blocks. The theorem `SwappedPair.membership` assumes exponent five, the stated maps on $u,v,w$ with injective shear, and the two centralizer conclusions of §1. It proves the rotation, the effect of reflection on the product, and membership iff triviality. Its local axiom report lists only `propext`, `Classical.choice` and `Quot.sound`. The applications of the group-theoretic inputs in §1 and the tests in §3 are outside this check. [ReflectionStep.lean](ReflectionStep.lean) separately identifies the product with the shifted literal in `ReflectionStep.Short.literal_eq`.

~~~sh
node research/burnside-factors/SwappedPair.mjs
python3 research/burnside-factors/NielsenWords.py
scripts/packages.sh research/burnside-5
cd research/burnside-5
(cat ../burnside-factors/SwappedPair.lean; echo '#print axioms SwappedPair.membership') | lake env lean -j1 -DwarningAsError=true --stdin
~~~
