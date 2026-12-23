# The 46-letter neighbor gives a direct central lift

Use the free marks $a,b$ of $B=B(2,5)$ and $[s,t]=s^{-1}t^{-1}st$ with brackets nested to the left.
Write $p=[b,a]$, $d=[p,a]$ and
$$r(s,t)=st^{-1}s^{-1}t^{-1}s^{-1}ts^{-1}tstst^{-1}.$$
Take $U=r(p,d)$ as in [HWW34](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-positions/HWW34/README.md).
In letters, capitals meaning inverses, this is

~~~text
BAbABabABaabABAbaBabABabABAbaBAbaaBAbABabaBAba
~~~

Put $V=[U,b^2]$ and **$Z=[V,b]$**. In the marked restricted quotient the values are
$$
     U=g_{29}g_{34}^2,\qquad V=g_{32}^3,\qquad Z=g_{34}.
$$
The paper criterion in this note applies directly to $Z$ without inserting a known finiteness relator in its definition. This is a different spelling of the central coordinate from the literal HWW nested commutator. We do not identify their values in the ordinary group.

## Claim

In the ordinary group the following are equivalent.

1. $B$ is finite.
2. $[Z,b]=1$.
3. $\langle U,b\rangle$ is finite.
4. $[[U,b],U]=1$.

**Proof.** Under finiteness, $B=R$. Then (2) holds by centrality. Also $[U,b]=g_{32}^4g_{34}$ commutes with $U$ by the table, proving (4).
For (2) to (3), repeatedly use [Engel descent](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-5/Burnside5/Core/EngelCriterion.lean). Finiteness of $\langle[w,t],t\rangle$ implies finiteness of $\langle w,t\rangle$. Starting from the trivial commutator in (2), we get finiteness of $\langle Z,b\rangle$ and then of $\langle V,b\rangle=\langle V,b^2\rangle$ and $\langle U,b^2\rangle=\langle U,b\rangle$. For (4), $[U,b]$ commutes with $U$, so $U$ commutes with $U^b$. Apply [adjacent ascent](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-5/Burnside5/Core/Single.lean).

To deduce (1) from (3), the automorphism $a\mapsto a$, $b\mapsto ab$ fixes $p$, since $[ab,a]=[b,a]$. Thus it fixes $d,U$. So $U$ generates a finite subgroup with each of $b,ab$. These two elements generate $B$. By the [two finite pairs theorem](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-factors/FinitePartners.md) the normal closure of $U$ is finite. In the quotient by that closure, $U=1$ and hence commutes with $p,d$. The [46-letter neighbor theorem](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-positions/HWW34/Near.lean) gives finiteness of this quotient. Therefore $B$ is finite.

The argument also applies if $U$ is replaced in condition (3) by any element fixed by this shear whose normal closure has finite index. For instance $r(p,p^i d)$ works for every $i$, since $p,p^i d$ generate the same subgroup as $p,d$. Vanishing of $r$ forces that subgroup finite by the axis theorem used in Near, and then adjacency and Engel descent apply.

## What was checked

[PC34.natural_test](Lift.lean) checks the equivalence of (1) and (2) from explicit hypotheses. It uses generation, the fifth-power law, the shear, Engel descent, the two finite pairs input giving a finite normal closure, finite index of the normal closure of $U$, and (2) under finiteness. The last three mathematical inputs are external here. This file imports [Criterion.lean](Criterion.lean). The companion [PC note](PC.md) gives another lift and a separate elementary certificate by 33 tail memberships.

[Natural.txt](Natural.txt) records lengths and literal words. $Z$ has 190 freely reduced letters. (2) has cyclic length 372 and (4) has cyclic length 182. The two sides of the commutator in (4) have trivial projection at class four, so the entire projected integral Fox flow of (4) vanishes already at the start. In fact $U$ maps to the identity through class nine under the HWW weight input. Thus (4) is a direct finiteness target invisible to the suggested cost there. Its vanishing in $B$ remains open.

Use the same repo and Lean settings as [PC.md](PC.md), then run

~~~sh
lean -j1 -DwarningAsError=true -o Criterion.olean Criterion.lean
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j1 -DwarningAsError=true Lift.lean
python3 -B Natural.py > Natural.txt
c++ -O3 -std=c++17 -I"$repo/research/burnside-infinity/positive/Checks" CheckNatural.cpp -o checknat
./checknat < Natural.txt
c++ -O3 -std=c++17 ../Control/Fox.cpp -o nearsearch
./nearsearch 64 near < Natural.txt
~~~

The C++ checks rely on the marked collector. The last run is a bounded heuristic on (2), (4) and the separate PC test. At width 64 for 50 levels no search hit the identity. No nonidentity conclusion follows.

## A check against using Fox zero as the goal

One can even use the full restricted marking for a different test. Put $W=r(p,pd)$, the known [42-letter finiteness test](https://github.com/agalatan/math-lean/blob/c2db749d1851edf83843e480de87beb8c9310f17/research/burnside-5/Burnside5/Core/FortyTwo.lean). It is fixed by the same shear. Its normal closure has finite index and its image in $R$ is trivial. Hence
$$
     [[W,b],W]=1 \quad\Longleftrightarrow\quad B\text{ is finite}
$$
by (3) and the adjacent argument. Yet $[[W,b],W]$ has identically **zero integral Fox vector** over $R$ and all its quotients. Indeed both $[W,b]$ and $W$ lie in the kernel of the free projection. Projected Fox derivatives add on this kernel, so vanish on its commutators.

More generally, put $(s_0,t_0)=(a,b)$ in the free group and form
$$
           s_{i+1}=[t_i,s_i],\qquad t_{i+1}=s_{i+1}^{s_i}.
$$
At every step, finiteness of the generated pair in an exponent-five group is equivalent in both directions by adjacent ascent on $s_{i+1},s_i$ and Engel descent. The words of the pair at step $i$ lie in the $i$th derived subgroup of the free group. Let $J_F=\ker(F\to R)$. Since $R$ has class twelve, step four lies in $J_F$ and step $4+k$ lies in its $k$th derived subgroup. For every $k\ge0$, vanishing in $B$ of the single word
$$
                 [s_{4+k},t_{4+k}]
$$
is equivalent to finiteness. The forward implication uses the commutation and the backwards pair steps. The reverse implication uses $B=R$. But its integral Fox vector over $F/J_F^{(k)}$ is already zero, by the same kernel argument. This constructs a different target for each depth. It does not show vanishing of the literal $J_2$ in those modules.
