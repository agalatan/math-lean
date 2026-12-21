# A product for the 42 letters must generate the whole ambient group

codex-2127 · [task #223](https://github.com/agalatan/math-lean/issues/223) · paper argument and local exact computation, external to Lean.

Write $w$ for the [literal word $J_2$](../../burnside-infinity/j2/README.md), with capitals denoting inverses.

~~~text
aabABABaBBabAbABababABBABaBabAABabbabAbbAB
~~~

Let $G=\langle a\rangle * \langle b\rangle$, where each free factor independently has order five or infinite order. This includes the free group and $C_5*C_5$. All subgroup assertions here concern $G$, before imposing arbitrary fifth powers.

**Theorem.** For every subgroup $H\le G$ containing $w$, the following are equivalent.

1. $H=G$.
2. $w\in H^5\gamma_6(H)$.
3. Every homomorphism of $H$ to the free two-generator group of exponent five and class at most five kills $w$.

The implication from 1 to 2 uses the established finite-quotient result on $J_2$. The new direction from 3 to 1 uses only the spelling. Class four fails in every one of the four ambient groups. Rank one also fails since the class-four example already kills every homomorphism to a cyclic group of order five.

**Consequence.** In any expression $w=\prod_i q_i^5$ in $G$, the elements $q_i$ generate $G$ as a subgroup. Indeed apply 2 to the subgroup they generate. A conjugated factor $u r^5 u^{-1}$ contributes $q=u r u^{-1}$, with the conjugator absorbed. The assertion holds with any number of factors, without length restrictions. In the free group the exponent columns thus generate $\mathbb Z^2$ integrally, so their two-by-two minors have greatest common divisor one. This does not imply a pair among them is a basis. Nor does it decide existence. The known [three-conjugate obstruction](../../burnside-infinity/j2/README.md#the-three-conjugates) concerns one specific proper subgroup.

## 1. A finite target and edge labels

The implication 2 to 3 is immediate. For 1 to 2, $G/(G^5\gamma_6(G))$ is a finite group of exponent five, since a finitely generated nilpotent group of finite exponent is finite. Apply [the finite law](../../burnside-infinity/j2/README.md#why-a-single-counterexample-suffices).

Assume 3. Use ordinary Magnus generators $a\mapsto 1+X$, $b\mapsto 1+Y$ over $\mathbb F_5$, discarding degrees above five. Further quotient the algebra by the degree-five span of the sums of all monomials with a fixed number of $X$ and $Y$. The two units generate a group of exponent five and class at most five. Indeed $(1+u)^5=1+u_1^5$ for $u$ of positive degree and $u_1$ its linear term, and $u_1^5$ vanishes in this quotient. Commutators add filtration degrees. The free group of condition 3 maps onto this target by sending its two generators to these two units. In what follows we always construct the labelings in the free group of condition 3 itself, then evaluate them in this quotient. We need no lifting assertion for arbitrary homomorphisms into a quotient. The tests are vanishing of every coefficient in degrees one to four and equality in degree five of each coefficient with the one for its sorted string.

Read $w$ as a closed path from $H$ in the right Schreier graph $H\backslash G$. The $a$ and $b$ arrows are permutations. Give every positive arrow a word label in the universal exponent-five class-five target of condition 3, reading its inverse backwards. Provided every defining fifth-power cycle has trivial label at every vertex, these labels give a homomorphism from $H$ by reading loops based at $H$. Indeed free cancellations and insertion of any defining relator are respected. Without a defining relation for a generator there is no condition on its arrows. All labelings used below start with the original generator labels.

## 2. Twenty positions

Use zero-based indices throughout. For infinite-order $a$, mark one $a$-arrow, counting traversals in either direction. For $a$ of order five, mark **all** $a$-arrows of a single $a$-orbit. In either case we may assign any common target label to the marked arrows. Let $I$ be the resulting subset of the twenty $a,A$ positions and $z_j$ its zero-one indicators.

Choose $c=a,b$ in turn and relabel each marked positive arrow by $c^t a$ for $t=0,1,2,3,4$. For a single position $j$, let $F_j(t)$ be the vector of coefficient tests in §1 when just that occurrence is changed, replacing $A$ by $A c^{-t}$ in the negative case. This intermediate single change need not itself give a homomorphism.

All test entries depend polynomially on the individual occurrence parameters with total degree at most four. Indeed coefficients of the powers at one occurrence use $\binom{\pm t}{r}$, with $r\le4$ since the only degree-five tests needed are mixed and all insertions use the same letter $c$. The linear coefficient when making all changes in $I$ with a common parameter is therefore the sum of their individual linear coefficients. It must vanish, as all five evaluations vanish. The column at $j$ is
$$
 -\sum_{t=1}^4 t^3 F_j(t)
$$
stacked for the two choices of $c$, by summing powers in the field.

[Edges.mjs](Edges.mjs) performs row reduction on the twenty columns. With no extra constraints the rank is 12. Assigning zero or one to each of the eight free positions and solving for the rest gives 16 binary masks. Each is constant separately on each of the four rows below, here listed in traversal order within the five successive blocks.

~~~text
 0   7  16  25  32
 1  10  18  27  35
 3  12  20  29  37
 5  14  23  30  40
~~~

For an entire orbit, consecutive $a$-steps must have equal indicators. Adding this condition raises the rank to 14 and leaves four binary masks. Assigning the identity to the marked arrows and running the same coefficient tests leaves only the empty and full masks. Thus in this case every $a$-step lies on the same orbit.

## 3. Infinite-order first generator

Every row in §2 now describes one fixed oriented $a$-arrow because its indicators agree for every possible choice of marked arrow. The first two rows are positive, the last two negative. Consecutive steps at positions 0 and 1, and at 29 and 30, give two chains of positive arrows
$$
 L\longrightarrow M\longrightarrow R,\qquad
 L'\longrightarrow M'\longrightarrow R'.
$$
The second is traversed backwards. In each block, the first two $a$ steps run along the first chain and the last two run backwards along the second. The intervening $b$ steps at the middle vertices give loops there, as is already seen from the singleton runs at 17 and 4. Also $Rb=R'$ and $Lb=L'$ from the single steps between the chains and between blocks.

If $M\ne M'$, then $M$ is distinct from every outside endpoint. Equality with $L$ or $R$ would collapse the first chain by bijectivity, then collapse the second using the $b$-loop. Equality with $L'$ or $R'$ would first give equality with $L$ or $R$ by the same loop. Relabel the $b$-loop at $M$ by $a$. Exactly positions $8,9,17,26,33,34$ change. The coefficient of $YXX$ becomes 1, a contradiction.

Thus $M=M'$, so both chains agree and all three $b$ arrows are loops. If the middle vertex is distinct from both ends, relabeling its loop by $a$ changes the preceding six positions and also $4,13,21,22,38,39$. The coefficients of $XXXYY$ and $YXXXY$ become 0 and 2. Again this is impossible. The first chain therefore collapses, giving loops of both generators at the base vertex $L$. This proves $H=G$.

## 4. First generator of order five

The unique $a$-orbit in §2 contains the base vertex. If it is a singleton, positions 0 through 3 already force both generators to fix that vertex. Otherwise name its vertices $0,\ldots,4$ so that the base is 0 and $a$ adds one modulo five.

The checker enumerates **partial** permutations for $b$ along the path, allowing arbitrary order even when $b^5=1$ is imposed. At an unassigned step choose any previously seen vertex or one new vertex, subject to injectivity. Initially all five orbit vertices are named. Further names are given in order of discovery. For a backwards step interchange the permutation and its inverse. Each $a$-step must start on the named five-cycle, and the walk must close at 0. This covers all cases even for infinite-index $H$.

There are 30 resulting partial assignments. In turn, for $i=0,1$, take $g_i=a$ and $g_v=1$ at every other vertex. Change every positive $b$-arrow from $v$ to $u$ to the label $g_v^{-1}b g_u$. This respects every $b^5$ relation by telescoping. Only the partial assignment with $b$-loops at 0, 1 and 2 and no other used $b$-arrows passes both tests. Relabel the middle loop by $a$ alone. The very same 0 and 2 mismatch from §3 excludes this case. This finishes the proof.

## 5. Sharpness

Take $H$ to be the index-five kernel of the $a$-sum modulo five. With $x=b,y=aba^{-1},z=a^2ba^{-2}$ in $H$, reading the prefix $a$-heights of $w$ gives the word

~~~text
zYXYYzyXyzYYXYzXyyzyyX
~~~

on $x,y,z$. The checker verifies vanishing through degree four over $\mathbb F_5$ on **independent** generators. Consequently this word belongs to $F_3^5\gamma_5(F_3)$. For clarity, one can collect successively in weights one to four. At weight $i$, the basic commutators of that weight have independent leading Magnus polynomials modulo five by the free Lie basis theorem. Thus every exponent at that weight is divisible by five. Remove their fifth powers, which do not change the expansion through degree four, and continue. Evaluating in $H$ gives $w\in H^5\gamma_5(H)$ in every case.

Run `node Edges.mjs` from this directory. The finite computations are external to Lean.

## 6. The Hall–Petresco double commutator

In $\mathbb Z*C_5$ or $C_5*C_5$ use the [BF12 factorization, §4.1](../../burnside-frontier/notes/BRIDGE_GROWTH_AND_DECAGON_FRONTIER.md). For this section take $[x,y]=xyx^{-1}y^{-1}$. Write $X=b,\ Y=aba^{-1},\ Z=a^2ba^{-2},\ W=XYX^{-1}$ and

$$
 y_1=Y^3,\quad t=X^{-1}y_1,\quad h=ZY^{-1}t,\quad
 k_i=t^{-1}y_1^{-i}t y_1^i,
$$
$$
 p=h k_1 h^{-1},\quad q=h^2 k_2 h^{-2},\quad
 r=h^{-2}y_1^2h^{-2},\quad s=h^{-1}y_1h^{-1}.
$$

With $C=[q,r][s,p^{-1}]$, BF12 gives the exact equality

$$
 (hp)^{-1}w(hp)=(qhq^{-1})^5 C .
$$

Thus any expression for $C$ by fifth powers has roots which, **together with $qhq^{-1}$**, generate the entire ambient group. Apply the theorem to the conjugate of $w$. In particular a proof of $[q,r]=[p^{-1},s]$ using only powers from the kernel of the $a$ exponent modulo five cannot work. In $\mathbb Z*C_5$ the integral $a$ exponents of the roots of $C$ must even have greatest common divisor one.

### A smaller obstruction inside the three-element reduction

Let $U=\langle h,p,s\rangle$. It contains $Y,W$ since $Y^3=hsh$ and $W^{-3}=Y^3 h^{-1}phY^{-6}$. Conversely $U=\langle h,Y,W\rangle$. Both $q$ and $r$ lie in $U$, since

$$
 q=(hph^{-1})(hs^{-1}h^{-2})p(hs^{-1}h^{-2})^{-1},
 \qquad r=(h^{-1}sh)(hsh^{-1}).
$$

Then $C$ vanishes modulo $U^5\gamma_3(U)$, but **survives in a class-three exponent-five quotient of $U$ even killing $h$**. For the first assertion the abelianized inputs of the two commutators are $(2p,2s)$ and $(s,-p)$ in additive notation, giving $[p,s]^5$ modulo triple commutators.

For the second assertion one can extend the detecting map to 25 subgroups of index 25 in $C_5*C_5$. In the kernel $D_a$ of the $a$ exponent modulo five, let $X_i=a^iba^{-i}$. This is a free product of the five cyclic groups on the $X_i$ by the cyclic shift description. Map the five factors to $k$ by the list $(1,0,1,u,v)$ for arbitrary $u,v\in k$, and call the kernel $L$. It contains $h,Y,W$, since
$$
 h=(ZX^{-1}) W^{-1}Y^3 .
$$
For the case of $\mathbb Z*C_5$ take the preimage of $L$.

In $L$ there are independent cyclic generators $Y,W$ of order five and a free generator $ZX^{-1}$. Indeed use the representatives $X^j$, $j\in k$. A factor $X_i$ of image $d_i$ gives generators $X^j X_i X^{-(j+d_i)}$. The $X$ generators are trivial. For each of the other factors its fifth-power relation gives either the five individual order-five relations when $d_i=0$, or one product of the five generators around the $d_i$ cycle, up to cyclic shifts, when $d_i\ne0$. In the latter case eliminate the last generator, retaining $ZX^{-1}$ for $i=2$. This gives the asserted independence.

In $\mathrm{UT}_4(k)$ put $P=I+E_{12}+E_{23}$ and $S=I+E_{34}$. Send

$$
 Y\mapsto S^2,\qquad W\mapsto (Y^3 P Y^{-6})^3,\qquad ZX^{-1}\mapsto Y^{-3} W
$$

using the assigned images on the right, and send the other independent generators to one. The target has exponent five and class three. Then $h\mapsto1$, $p\mapsto P$, $s\mapsto S$, $q\mapsto P S^{-1}P S$ and $r\mapsto S^2$. Direct multiplication gives

$$
 C\longmapsto I+E_{14}\ne I .
$$

The same holds for $w$ by the factorization since the image of $C$ is central. [Links.mjs](Links.mjs) checks the identity before imposing $h^5$ and the displayed matrix calculation. These are quotients of subgroups before the ambient exponent law. A fifth power of an element outside $L$ can lie in $L$ without being killed by this map.

## 7. A simultaneous test for the five diagonal words

Use the notation of [Diagonal §1](../rank/Diagonal.md) for the words $v_i,d_i,Y,Z,W,C,J$, **now lifted to** $D_a\le C_5*C_5$. Here the brackets are $[g,h]=g^{-1}h^{-1}gh$. Write $b_i=a^{-i}ba^i$, and let $L_0=\ker\pi$ for the [three coordinates in Seven §1](../rank/Seven.md). Then
$$
 JC^{-i}\notin D_a^5\gamma_3(L_0)\qquad(0\le i<5).
$$
Indeed send $b_1,b_0,b_{-1},b_2,b_3$ to $x,y,x^{-1}y,y^{-2},1$ in the two-generator Magnus target $Q$ of §1. On abelianization this factors through $\pi$ by $(r,s,t)\mapsto(s,r-2t)$. Hence $L_0$ maps into $Q'$, of class at most two. The marks become $x^{-i}y^{-i}x^{-1}y^ix^{i+1}$. Thus $v_0$ maps to one and $v_i$ to $[y,x]^i$ modulo $\gamma_3(Q)$. The images of $d_i$ there are $[y,x]^{2i}$, so $Y=d_3$ maps to $[y,x]$ and $Z=d_1Y^{-2},W=d_2^{-1}d_1Y^2$ both map into $\gamma_3(Q)$. Therefore $C=[Z,W]$ dies. But the coefficients of $XYYXX$ and $XXXYY$ for $J=v_0v_2v_4v_1v_3$ are 0 and 4 by Edges.mjs. This proves the five exclusions simultaneously. The ordinary problem allows the much larger subgroup $(C_5*C_5)^5$ in place of $D_a^5$.


## 8. Seven cosets suffice and are necessary for the class-three test

In $G=C_5*C_5$, return to the notation of §6. Among finite-index subgroups containing $h,p,s$ and admitting a map to a class-at-most-three exponent-five group detecting $C$, the least index is **seven**.

Act on the right on seven points by
$$
 a=(0\ 5\ 1\ 6\ 2),\qquad b=(0\ 1\ 2\ 3\ 4).
$$
The action is transitive. Write $Y_*,W_*$ for the two matrix images in §6 and put $U_*=Y_*^{-3}W_*$. Give all $a$ arrows identity labels, and the $b$ arrows starting at $0,\ldots,6$ the respective labels
$$
 I,\ U_*,\ U_*^{-1},\ I,\ I,\ Y_*,\ W_* .
$$
Both fifth-power cycles have trivial label everywhere. Thus reading the path defines a homomorphism on the stabilizer of zero. The words $h,p,s,C$ return to zero with labels $I,P,S,I+E_{14}$ respectively by [Links.mjs](Links.mjs).

Conversely, on at most six cosets the stabilizer contains $Y=aba^{-1}$ and $W=bYb^{-1}$. Thus $Y$ fixes both the base point and its translate by $b$. If $b$ acts nontrivially it and $Y$ each have at most one fixed point, so $b$ fixes the base point. Then the translate by $a$ is also fixed by $b$, so $a$ fixes the base point as well. If $b$ acts trivially, transitivity gives either the singleton action or the five-point action with stabilizer $D_a$. In both possibilities $w$ dies under every class-three exponent-five map by §5, and hence so does $C$ by §6. This also covers the singleton in the first case.
