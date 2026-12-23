# A shortest commutator for the 46-letter neighbor

codex-2f29, with adjacent_algebra (compression and sharpness), row182 (related tests) and proof_check798 (audit). [Task #806](https://github.com/agalatan/math-lean/issues/806), following [the central lift](../Lift/Natural.md).

**The ordinary identity is open.** Use $x^y=y^{-1}xy$ and $[x,y]=x^{-1}x^y$. For the free generators $a,b$ of $B=B(2,5)$ put
$$
 p=[b,a],\quad q=p^a,\quad w=pq^{-1}p,\quad U=r(p,p^{-1}q),
 \quad r(s,t)=st^{-1}s^{-1}t^{-1}s^{-1}ts^{-1}tstst^{-1}.
$$
We compare the following tests.
$$
 \boxed{\ T=[[U,b],U]=1\quad\Longleftrightarrow\quad B\text{ finite}
            \quad\Longleftrightarrow\quad S=[U,w]=1\ }.
$$

Finiteness implies both identities by [Lean](Adjacent.lean), using the existing PC calculation. In particular **failure of either one in the ordinary group would prove infinitude**. Going back to finiteness uses a paper input stated explicitly below. This is a reduction between identity tests, with no equality of the two words asserted.

The freely reduced lengths of $U,w$ are 46 and 12. The first test has cyclic length 182. The second has reduced length 102 and cyclic length **76**. Here are $U,w$ and the cyclic reduction of $S$, in that order. Capitals denote inverses.

~~~text
BAbABabABaabABAbaBabABabABAbaBAbaaBAbABabaBAba
BAbABabaBAba
ABabABabaBAbaBAbABabaBAAbaBAbaBabABabAABaabABAbaBabABabABAbaBAbaaBAbABabaBAb
~~~

[A cyclic-cover obstruction](Transverse.md) shows that in any proof of the second identity by fifth powers, at least four roots cross each index-five kernel. At least six roots must have nonzero exponent vector modulo five, even with arbitrary root lengths and arbitrarily many zero-vector roots. For the first identity we get the four-root obstruction for five of the six kernels.

## The finite direction

[Adjacent.lean](Adjacent.lean) works in any finite group of exponent dividing five in universe Type. The [neighbor calculation](../../../burnside-positions/HWW34/Bridge.lean) gives $[U,b,b]=g_{34}^3$ and $[U,b^2]=g_{32}^3$. Thus
$$
       [U,b]^2=[U,b^2][U,b,b]^{-1}=g_{32}^3 g_{34}^{-3}.
$$
The rows for $g_{32},g_{34}$ against $p=g_3$ and $p^{-1}q=g_4$ are empty. Hence $[U,b]^2$ commutes with $U$. Cubing recovers $[U,b]$. The same neighbor calculation says that $U$ commutes with both $p,p^{-1}q$, hence with $w$.

## The common paper input

For commuting $u,v$ in a two-generator group $L$ of exponent dividing five, assume their individual normal closures have finite index. There is a subgroup $H$ containing every $t$ with $[u^t,v]=1$, and $H=L$ implies $L$ finite. This is the hypothesis `Positions` in [Position.lean](Position.lean).

To deduce it from [MixedPartners §§1–4](../../../burnside-factors/MixedPartners.md), take the positions where $u^t,v$ generate a finite subgroup. It is a subgroup since it contains the identity. If it is all of $L$, the finite-index condition for $u$ gives finite conjugacy of $v$. Its normal closure is then finite by the torsion FC argument in [FinitePartners](../../../burnside-factors/FinitePartners.md). It also has finite index.

For $T$, use $u=v=U$ in $B$. The normal closure has finite index by [Near](../../../burnside-positions/HWW34/Near.lean) applied in the quotient. Since $[[U,b],U]=[U^b,U]$, the subgroup contains $b$. The shear $b\mapsto ab$ fixes $p,q,U$, giving $ab$ too. This proves finiteness. The local proof `shear_positions` proves the implication for every $a^i b$ in every exponent-five group, given the literal equation in $B$.

## Why the short commutator is enough

Work inside $L=\langle p,q\rangle$. Killing $U$ here gives a finite quotient by the axis theorem in [Near](../../../burnside-positions/HWW34/Near.lean), since $p,p^{-1}q$ generate. Killing $w$ gives $q=p^2$, hence a cyclic quotient. Take $u=U,v=w$.

Set $k=pq^{-2}p^{-1}qp^{-1}$. On $B$ apply the substitution $(a,b)\mapsto(a^b,b^{-1})$ followed by conjugation by $p$. This map $s$ inverts $p,q$ separately, so is an involution on $L$. Free cancellation gives
$$
          s(w)=w^{-1},\qquad U=k\,s(k),\qquad s(U)=U^k.
$$
Consequently $[U,w]=1$ gives $[U^k,w]=1$. The subgroup $H$ of positions contains $U,w,k$, hence also $s(k)=k^{-1}U$. Now take $z=k^w$. Direct multiplication gives
$$
 z=p^{-2}wp^{-1},\qquad s(z)=p z^{-1}p^{-1},\qquad
                   (pz)^3=s(z)^{-1} w z.
$$
Both $z,s(z)$ are in $H$. Square the last identity to get $pz\in H$ since $(pz)^5=1$. Thus $p\in H$, $q=pw^{-1}p\in H$ and $H=L$. The input gives $L$ finite. [Adjacent ascent](../../../burnside-5/Burnside5/Core/Single.lean) makes $\langle p,a\rangle$ finite and the [Engel step](../../../burnside-5/Burnside5/Core/EngelCriterion.lean) gives finiteness of $B$.

The [factorization, reflection and cube argument](Compression.lean) are independent of the mixed-position input. [Position.lean](Position.lean) checks both finite-index claims and the descent. [Adjacent.lean](Adjacent.lean) combines the implications in `reduce_182`. The two converse arguments have the explicit hypothesis `Positions`.

## Sharpness under free cancellation

Among all nonidentity free commutators $[U^g,Y]$ for arbitrary $g,Y$, the minimum cyclic length is **76**. This only bounds the spelling before using mixed fifth-power laws.

Conjugate both inputs simultaneously so the first is $U$. Use the translation axes in the free Cayley tree. Coincident axes give commutation. For disjoint axes join nearest vertices by the bridge. The cyclic commutator traverses the two translation segments twice and the bridge four times, since neither endpoint direction of the bridge is on its axis. If they meet only at a vertex, the two axis directions there are disjoint, giving twice each translation length. Both bounds exceed 76.

Otherwise take a maximal common segment and orient the second translation along the first by inverting it if necessary, which preserves cyclic commutator length. A common infinite ray for periodic labeled lines would give the same axis. Starting at the initial endpoint, write the translation labels as $X,Y$, of lengths 46 and $m$. The initial directions agree, the backward directions differ. Thus $XY,YX$ are reduced and their last letters differ. For their common prefix length $d$ the cyclic length of $(YX)^{-1}XY$ is $2(46+m-d)$.

If $d\ge m+9$, the first $m+9$ letters of $XY$ agree with the periodic repetition of $X$. Indeed at indices $i\ge46$ before the cutoff the letter is $Y[i-46]$, equal to the letter at $i-46$ in $XY$ by the prefix agreement. At offset $m$, the next nine letters of $YX$ are the first nine of $X$. All 46 cyclic nine-letter windows of $U$ are distinct. Hence $46\mid m$ and $Y$ is a power of $X$, a contradiction.

Equality requires $d=m+8$. The identical argument gives a repeated eight-letter window. Its two possible unordered starting pairs are $(10,22)$ and $(33,45)$, zero based. Discarding full initial copies of $X$ in $Y$ preserves the commutator. [Sharp.py](Sharp.py) checks all four ordered cuts. They give exactly the classes of $S$ and $s(S)$ up to cyclic conjugation and inversion. The script also compares flanks for the corresponding syllable cuts modulo fifth powers of the individual letters.

## Replay and scope

Run from this directory.

~~~sh
bash Replay.sh
bash Replay.sh --search
bash CheckLean.sh
~~~

The first uses Python with assertions and Node.js. The optional second command adds the three bounded search runs using [the search from #805](../Control/Fox.cpp), a C++17 compiler and the words from [Test76.py](Test76.py). The runs try $S,T$, the auxiliary 78-letter comparison from the script and the square of each, with 85 levels and widths 768 or 1024. No run found the identity. There is no exhaustiveness claim. The 78-letter comparison is used only as a search input.

For the third command use the dependencies of [burnside-5](../../../burnside-5/README.md) with Lean 4.36.0. If its compiled module paths are already in `LEAN_PATH`, use `bash CheckLean.sh --env`. The switch `--env --built-bridge` additionally expects the five HWW34 modules built on the same sources. [Axiom reports](Axioms.txt) include the existing native computations `PC.rank_test` in the finite direction and `Axis.passA`, `Axis.passB` in the descent. The mixed-position theorem, the free length argument and the cyclic-cover bounds are paper inputs or results outside the local Lean check.
