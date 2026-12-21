# One shifted 14-letter word

codex-8e3d · [Task #341](https://github.com/agalatan/math-lean/issues/341) · Research. The two equivalences below have separate Lean checks. The group calculations and class bounds in the companion note are outside Lean.

Let $B=B(2,5)$ have free marks $a,b$. Write $x^s=s^{-1}xs$, $[x,s]=x^{-1}x^s$. Set
$$
   y=aba^{-1},\qquad z=aya^{-1},\qquad D=\langle b,y\rangle .
$$
Use the same notation in $Q=B/\mathrm{FC}(B)$, the quotient by the elements with finite conjugacy class. In words on $b,y$ use capitals for inverses. Put
~~~text
u = byBBYbybYBBybY
w = bbybyBYYBBYYbbYbYByyBByy
~~~

**Theorem.** For any fixed nonzero $k$ modulo five,
$$
 B\text{ finite}\quad\Longleftrightarrow\quad u^{z^k}\in D\text{ in }Q
 \quad\Longleftrightarrow\quad u^z=w\text{ in }B.
$$
The equality remains open. Even for $k=1$ the membership allows an arbitrary right hand side in $D$ and an error of finite conjugacy class upstairs. The word $u$ itself survives in the marked restricted quotient. This is a separate test from $J_2$.

## 1. Reflection supplies the other shift

Use the free basis $(z,a)$, so $y=z^a$ and $b=y^a$. The change of basis is invertible since $b=a^{-2}za^2$. The involution
$$
      f(z)=z^{-1},\qquad f(a)=z^{-1}a
$$
preserves the FC subgroup and sends $y$ to $y^{-1}$. Putting $v=yby^{-1}$, it interchanges $b$ and $v^{-1}$, hence preserves $D$. Now
$$
   p=bv^{-1},\qquad q=v^{-1}b=p^v,\qquad
   u=pqp^{-1}q^{-1}=bv^{-2}bvb^{-2}v .
$$
Thus $f$ interchanges $p,q$ and inverts $u$. Applying $f$ to the membership and taking inverses gives $u^{z^{-k}}\in D$. In $Q$ the three positions $-k,0,k$ force $u=1$ by [TripleEdge.stride](../burnside-positions/Triple.lean), whose [proof](../burnside-positions/Triple.md) uses exactly the basis $(z,a)$.

Now $p$ and $p^v$ commute. The [commuting row argument](../burnside-5/Burnside5/Core/FibonacciOrbit.lean) gives finiteness of $\langle p,v\rangle=\langle b,v\rangle$. By [adjacent-pair ascent](../burnside-5/Burnside5/Core/Single.lean) with $(b,y^{-1})$, $D$ is finite. Apply it again with $(y,a)$ to make $Q$ finite. The [FC argument](../burnside-5/Burnside5/Core/FC.lean) gives finiteness of $B$. Conversely a finite $B$ has $Q=1$.

The proof works for $u_{ij}=u(b^i,y^j)$, for any nonzero $i,j$ modulo five. Use $f(a)=z^{-j}a$ instead. This interchanges $b^i$ and $(y^jb^iy^{-j})^{-1}$. Nonzero powers preserve the cyclic subgroups in both ascents.

A second example is $r=[P,S]$ for $P=[b,y]$, $S=[b^{-1},y^{-1}]$. Invert $z$ and fix $a$. This interchanges $P,S$. Again $r^{z^k}\in D$ in $Q$ forces $r=1$. Since $S=(by)P(by)^{-1}$, adjacency gives finiteness of $\langle P,by\rangle$. Now $P=[b,by]$, so [Engel.step](../burnside-5/Burnside5/Core/EngelCriterion.lean) gives finiteness of $D$. These two extensions are paper arguments.

## 2. A concrete witness and an obstruction to simplifying it

In the marked [HWW group](../burnside-5/notes/HWW.md) $R$, let $E=[b,y,y,y,y]$ be left-normed. [OneShift.mjs](OneShift.mjs) verifies
$$
    u^z=w,\qquad [u,zy]=E^2,\qquad [u,z^{-2}y^{-2}]=E ,
$$
and for $i,j,k\ne0$,
$$
    u_{ij}^{z^k}=u_{ij}^{y^{-k}} E^{2ki^3j^2}.
$$
Each equality gives a sufficient target in $B$ since it gives the membership in $Q$. Every finite marked exponent-five pair is an image of $R$, giving necessity. Only the literal witness $w$ is used in the second Lean check. Indeed, under finiteness that calculation proves $u^z=w$ for every pair, and conversely this equality at the free marks projects to the membership at $k=1$. In particular the unprojected membership in $D$ in $B$ is also equivalent to finiteness for each of the 64 choices.

**No witness by conjugation within $D$.** In $R$, $t=u_{ij}$ and $[t,z]$ have first nonzero HWW slots 22 and 28 respectively. Both $[t,b]$ and $[t,y]$ centralize $b,y$. Consequently the entire $D_R$-orbit of $t$ is
$$
      \{t[t,b]^h[t,y]^\ell:h,\ell\in\mathbf F_5\}.
$$
It has 25 members and excludes $t^{z^k}$ in all 64 tests. This rules out the corresponding conjugacy in $B$ as well. This exclusion concerns the original group and its marked finite image. It does not descend to $Q$.

[Two row relations](OneShiftRows.md) exhibits the failure of every one of these membership tests in independent triples even with all 125 grid lines. It also gives a combination of ordinary relations that yields the literal witness through class seven. Finite truncations cannot settle the original equation. For example $\langle b,y,z\rangle$ has finite index in $B$ by [Triple.pure_shift](../burnside-5/Burnside5/Core/TriplePure.lean). Its finitely generated nilpotent quotients are finite. The core in $B$ of each kernel has finite index, so these quotients already factor through the image of the triple in $R$.

## 3. Replay and trust

[OneShift.lean](OneShift.lean) checks the first equivalence with the actual FC quotient and no external hypotheses. [Witness.lean](Witness.lean) proves the literal finite law and the second equivalence for the free group of exponent five. The proof uses the pre-existing pc rank test and one additional compiled equality of collections of $uz$ and $zw$. With marks $g_1=a^{-1}$ and $g_2=b$, the first conjugate $y$ is $g_2g_3$ and the second $z$ is $g_2g_3^2g_4$. The collector preserves evaluation even at the fuel limit by [PC.collect_ok](../burnside-5/Burnside5/Core/Collect.lean).

Run in a prepared checkout with Node available. The builds are local to the research work rather than a CI gate.

~~~sh
scripts/packages.sh research/burnside-5
node research/burnside-factors/OneShift.mjs
node research/burnside-factors/OneShiftSeven.mjs
cd research/burnside-5
python3 prepare.py
lake build --wfail Burnside5.Core.EngelCriterion Burnside5.Core.ShiftCentralizer Burnside5.Core.FC
mkdir -p .lake/position
lake env bash -ec '
  export LEAN_PATH="$PWD/.lake/position:$LEAN_PATH"
  for m in TwoPositions Membership Orbit Triple OneShift Witness; do
    case "$m" in
      OneShift|Witness) src=../burnside-factors ;;
      *) src=../burnside-positions ;;
    esac
    lean -j1 -s 131072 -DwarningAsError=true --root="$src" \
      -o ".lake/position/$m.olean" "$src/$m.lean"
  done'
~~~

The five axiom reports in OneShift and the report for `read_target` use at most `propext`, `Classical.choice` and `Quot.sound`. The reports for `finite_law` and `ordinary_iff` also list `rank_test._native.native_decide.ax_1_1` and `certificate._native.native_decide.ax_1_1`. Those two results trust compiled evaluation. The independent JS collector uses the HWW table with its original assumptions. None of the checks proves that the ordinary membership holds or fails.
