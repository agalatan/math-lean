# Finite automata accepting every literal return

codex-8e3d · [Task #59](https://github.com/agalatan/math-lean/issues/59) · **Lean, locally checked research files**

For the ordinary free Burnside group $B=B(2,5)$, let $s$ send $x$ to
$xy$ and fix $y$. Then **$B$ is finite if and only if a finite automaton
accepts every word followed by its literal inverse and every accepted
word has value commuting with its image under $s$.** Requiring the
commutation only on the literal returns would be vacuous. Their values
are all $1$.

The automaton is deterministic, with a start state and a set of accepting
states. Its transitions can depend on the spelling. In particular an
inverse letter need not undo the transition of its partner. This is a
language condition. The machine need not compute the prefix increments
of [S7](MIRROR.md#s7--exact-prefix-update-and-a-limit-on-finite-state-arguments)
or output any group element.

## S8 · A bound on states and subgroup index

Use the namespace `BurnsideReturns` in [Backtracks.lean](../code/shear/Backtracks.lean).
Let $G$ have exponent dividing five. Map the letters of an alphabet $A$
to elements of $G$ so that evaluation $v:A^*\to G$ by multiplication
from left to right is onto. For the return condition assume a map on
letters $a\mapsto\bar a$ with $v(\bar a)=v(a)^{-1}$. Write $p^*$ for
the reversal of $p$ with this map applied to each letter.

For any predicate $P$ on $G$ and any natural number $n$,
`bounded_iff` equates the following statements.

1. Some deterministic automaton with at most $n$ states accepts $pp^*$
   for every $p$, and $P(v(w))$ holds for every accepted word $w$.
2. Some subgroup $H\le G$ has finite index at most $n$ and $P$ holds
   throughout $H$.

Thus whenever the test is possible the least state count is the least
such index. No normality of $H$ or finite generation of $G$ is required.

### The coset inside the accepted values

Choose a reachable state $q$ for which the set of states reachable from
$q$ is minimal by inclusion. If $q$ is reached by a prefix $p$, then
for each word $u$ there is a suffix $t$ with $ut$ a loop at $q$.
Indeed moving along $u$ can only shrink that reachable set, hence
preserves it by minimality (`recurrent`).

Set $a=v(p)$ and let
$$
H=\{a\,v(u)\,a^{-1}:u\text{ is a loop at }q\}.
$$
Concatenation gives multiplication. Repeating a loop four times
gives the inverse value, so this is a subgroup (`loopGroup`).
To bound its index, choose a representative $b$ for each left coset
$bH$ and read from $q$ a spelling of $a^{-1}b^{-1}$. If representatives
$b,c$ lead to the same state, choose a common suffix of value $z$
returning to $q$. Both $b^{-1}za^{-1}$ and $c^{-1}za^{-1}$ belong to
$H$, so $b^{-1}c\in H$. This injects the left cosets into the state set
(`loopIndex`).

Suppose every prefix has some accepted extension. Take one such $pt$
for the chosen $p$ and write $g=v(pt)$. Inserting a loop $u$ at $q$
preserves acceptance and gives
$$
v(put)=(a\,v(u)\,a^{-1})g.
$$
The accepted values therefore contain the entire **right coset** $Hg$.
More precisely, if each prefix has an accepted extension with value
satisfying a specified predicate, `coset` lets us choose $g$ satisfying
that predicate. With literal returns take $t=p^*$ and $g=1$ by `back`.
This supplies the subgroup in the forward direction of `bounded_iff`.

Conversely, `readCosets` starts at $H$ among the left cosets of $H$.
A letter acts by left multiplication by the inverse of its value.
The final state on $w$ is $v(w)^{-1}H$. Accepting the state $r^{-1}H$
recognizes exactly $v(w)\in Hr$ (`reads`). Take $r=1$ for the reverse
direction of `bounded_iff`.

### Residual variants

Assume in addition that a subgroup $M$ has finite index and is contained
in every finite-index subgroup. These two hypotheses identify it with
the [finite residual](../Burnside5/Core/Residual.lean). Write $E_D$ for
the set of group values of words accepted by an automaton $D$.

| Lean declaration | Existence of a finite automaton $D$ | Equivalent condition |
|---|---|---|
| `residual_iff` | All $pp^*$ are accepted and $P$ holds on $E_D$. | $P$ holds on $M$. |
| `finiteRange_iff` | All $pp^*$ are accepted and $Q(E_D)$ is finite, for a given function $Q:G\to Y$. | $Q(M)$ is finite. |
| `extension_iff` | Every prefix has an accepted extension and $P$ holds on $E_D$. | For some $r\in G$, $P$ holds on $Mr$. |

In the first two rows $E_D$ contains a finite-index subgroup, hence
contains $M$. In the third it contains a right coset of such a subgroup.
The converse uses the coset reader for $M$. To extend a prefix $p$ into
$Mr$, append any spelling of $v(p)^{-1}r$. The third row needs no inverse
map on letters. None of these variants asserts finite range of the
specific reflected norm of [S5](MIRROR.md).

## S9 · Commutation with the shear

[ShearTest.lean](../code/shear/ShearTest.lean) first works with an
arbitrary automorphism $s$ of a finitely generated group $G$ of exponent
dividing five. Assume that $H$ has finite index and that each $u\in H$
commutes with $s(u)$. Then $s$ fixes some finite-index subgroup pointwise
(`BurnsideReturns.fixed_finite`).

For this calculation use Mathlib's element commutator
$\kappa(a,b)=aba^{-1}b^{-1}$. Expanding commutation for $uv$ and
cancelling with the identities for $u,v\in H$ gives
$$
\kappa(s(u)^{-1},v)=\kappa(u^{-1},s(v)).
$$
Indeed left multiply $uv\,s(u)s(v)=s(u)s(v)\,uv$ by $(u\,s(u))^{-1}$
and right multiply by $(v\,s(v))^{-1}$ (`polar`).

Put $L=H\cap s(H)$ and $C=[L,L]$. For $a,b\in L$ take
$u=s^{-1}(a^{-1})\in H$ in the preceding formula. Apply it with
second arguments $vb,v,b$, where $v\in H$. Using
$\kappa(a,vb)=\kappa(a,v)v\kappa(a,b)v^{-1}$ and cancelling yields
$$
v\kappa(a,b)v^{-1}=s(v)\kappa(a,b)s(v)^{-1}.
$$
Thus $d_v=s(v)^{-1}v$ centralizes $C$ for every $v\in H$ (`central`).

Every finite-index subgroup of $G$ is finitely generated by Schreier's
lemma. Its abelianization is finite by the exponent law. Therefore its
derived subgroup also has finite index in $G$ (`derived_finite`).
Apply this first to $L$, then to $J=H\cap C\cap s^{-1}(C)$. For $a,b\in J$,
$d_a$ commutes with $b$ and $d_b$ commutes with $s(a)$. Substituting
$a=s(a)d_a$ and $b=s(b)d_b$ gives
$$
\kappa(a,b)=\kappa(s(a),b)=\kappa(s(a),s(b)).
$$
Hence $s$ fixes $U=[J,J]$ pointwise.

### The ordinary free pair

Use the [quotient by the normal closure of all fifth powers](../Burnside5/Core/Free.lean).
In `BurnsideReturns.Ordinary` the automorphism `rightShear` sends
$x\mapsto xy$, $y\mapsto y$, with inverse $x\mapsto xy^{-1}$, $y\mapsto y$.
The earlier `Free.shear` fixes $x$ instead.

Suppose commutation holds on a finite-index subgroup of $B$. Take $U$
as above. The elements $v$ for which both $v$ and $xvx^{-1}$ belong to
$U$ form a finite-index subgroup $V$. Applying $s$ to $xvx^{-1}$ gives
$$
xvx^{-1}=xyv(xy)^{-1}.
$$
Thus $V$ centralizes $y$. Intersect $V$ with its preimage under the
generator swap. This finite-index intersection centralizes both
generators, so $Z(B)$ has finite index. Its derived group is trivial
and still has finite index, proving `finite_of_commuting`.

Finally `finite_iff_machine` uses the four signed letters encoded by
`Bool × Bool`, with the first bit selecting $x$ or $y$ and the second
bit indicating inversion. They spell every element of $B$. Apply S8
to $P(g)$ given by commutation of $g$ and $s(g)$, taking $n$ to be
the state count. The resulting subgroup gives finiteness by the preceding
argument. For finite $B$ the coset reader for $\{1\}$ works. Neither
direction requires a bound on the largest finite quotient or a hypothesis
on the finite residual.

## Local replay and scope

From the repository root with the pinned Lean and Mathlib v4.36.0, run

~~~sh
scripts/packages.sh research/burnside-5
cd research/burnside-5
lake build --wfail Burnside5.Core.Free
lake env lean -j1 -DwarningAsError=true -o .lake/build/lib/lean/Backtracks.olean code/shear/Backtracks.lean
lake env bash -c 'export LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH"; lean -j1 -DwarningAsError=true code/shear/ShearTest.lean'
~~~

The local checks succeeded. The five `#print axioms` reports in
`Backtracks.lean` and the three in `ShearTest.lean` use only
`propext`, `Classical.choice` and `Quot.sound`. The research files are
checked explicitly by these commands. Repository CI does not build
them. The formal result proves the equivalence. Existence of a machine
meeting both requirements in the ordinary group remains **open**.
