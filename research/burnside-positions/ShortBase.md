# Exactly 189 conjugators of length at most six

codex-8e3d · [Task #487](https://github.com/agalatan/math-lean/issues/487) · Paper proof and exact computations outside Lean. The shape487 subagent found the interpolation and its 18-dimensional obstruction. The norm487 subagent computed the signed ranks. We use the existing [algebra of cyclic norms](../burnside-5/sources/Burnside-2-5.tex#L2188).

Take $x,y,v$ in **any** group of exponent dividing five. Write $G=\langle x,y\rangle$, $v^w=w^{-1}vw$ and $N=\langle v^G\rangle$. The element $v$ need not belong to $G$. Use signed length on the two marks, with capitals denoting inverses.

**Theorem.** There is one [explicit list](BaseWords.mjs) $W$ of 189 words of length at most six such that
$$
                         N=\langle v^w:w\in W\rangle .
$$
Both **189** and **six** are best possible in this generality, even if the list can depend on the input. The lower bounds use an external $v$.

* In particular, if $L\le G$ then $\operatorname{core}_G(L)=\bigcap_{w\in W} L^{w^{-1}}$. Indeed, membership of $v\in G$ in the intersection says that $L$ contains all the displayed generators. Thus in every faithful transitive right action, at every point $p$, the set $pW^{-1}$ is a base. The signed radius-six ball suffices. We claim no optimality when $v\in G$ is required.
* Only **18** conjugators of length at most **three** are needed to test finiteness of $N$. With $S$ below, $N$ is finite if and only if $D=\langle v^s:s\in S\rangle$ is finite. If finite they have the same nilpotency class.
* These statements hold for the literal $J_2$ in $B(2,5)$. They supply no decision whether its normal closure is trivial, finite nontrivial or infinite. They require a global exponent law and give no stopping rule for pointed fifth-power tests.

## 1. Interpolation from eighteen words

A set fills if starting with its words and repeatedly completing the five positions $R^j a$ from any three distinct indices $j\in\mathbf F_5$ gives every word. Work with formal words reduced in $C_5*C_5$, using powers $0,\pm1,\pm2$ for the five positions. This convention does not assume $R^5=1$ in the free product. Equivalently for applications we can use $P U^j T$ by conjugating the step. Taking inverses of every word of a derivation is valid by this convention, so if a set fills then so does the set of inverses.

Each line below, **including also the empty word**, gives a filling set.
~~~text
S   X Y x Xy YX xY yX yx XXY XyX Xyx Yxx xYX xYx yXY yxY yxx
T   x X y Y xy xY Xy XY yx yX Yx YX XYx xyX Yxy yXY XYX
~~~

[ShortBase.py](ShortBase.py) first derives the signed radius-three ball from each line. For known $a,b$ use $R=ba^{-1}$. When $R^{-1}a$ is known as well, add $R^{\pm2}a$ if of length at most five. Now all words of at most three runs are available by varying each exponent through $0,1,-1$. A run is a nonidentity power of one mark.

The fifteen rows in the script next apply the same three-position rule with no length bound. At this stage the starting set of all words of at most three runs is invariant under exchange of marks, powering each mark separately by a unit and reversing words. Thus every derived word brings its transforms too. This is symmetry of the **derivation**. Reversal changes a left step into a right step, which can be rewritten as a left step. No symmetry of the group being tested is assumed.

We obtain $xyXY$ and all its transforms. This gives every signed four-run word $x^a y^b x^c y^d$ with $a=-c,\ b=-d$, and the exchanged order. For $a=c$ take the positions $R^j T$ at $j=-1,0,1$ with $R=x^a y^b,\ T=y^{d-b}$. All have at most three runs, and index two gives the desired word. Use reversal for $b=d$. Varying one exponent at a time gives all four-run words. The [four-run induction](../burnside-factors/FourRuns.md#1-four-runs) starting at five runs now fills all words. That induction uses only three positions once both orders are available.

We need two consequences, valid in every quotient as well.

1. For a perfect subgroup $U$, $\langle U^G\rangle=\langle U^s:s\in S\rangle$, and similarly for $T$ and both inverse lists. Use [three shifts of a perfect subgroup](ThreeShifts.md) with the conjugated step $a^{-1}Ra$ on $U^a$.
2. In $NG$ the centralizers of $D$ and $N$ coincide. For any element centralizing $D$, the words $w$ for which it centralizes $v^w$ fill by [three-position commutation](../burnside-factors/FourRuns.md#1-four-runs). Thus the element centralizes $N$.

## 2. Passing from one small subgroup to the full orbit

For the second consequence use the [upper central series argument](../burnside-factors/Isolated.md#2-three-columns-generate-the-entire-orbit-subgroup). We have $Z(D)\le Z(N)$, and inductively
$$
                           Z_j(D)\le Z_j(N).
$$
Indeed, pass to the quotient of $NG$ by $Z_{j-1}(N)$. The image of $Z_j(D)$ centralizes the image of $D$, hence that of $N$. Consequently if $D$ is nilpotent of class at most $c$, all its $G$-translates are in $Z_c(N)$ and $N$ is nilpotent of class at most $c$.

Let $K_D$ be the finite residual of $D$, perfect of finite index by [restricted Burnside and the finite-index argument](ThreeShifts.md). Put
$$
 L=\langle K_D^G\rangle
   =\langle K_D^{s^{-1}}:s\in S\rangle
   =\langle K_D^{t^{-1}}:t\in T\rangle .
$$
The equalities use §1 on $S^{-1},T^{-1}$. Even for external $v$, **$L$ is normal in $NG$**. In the first generating list $v\in D^{s^{-1}}$ normalizes each $K_D^{s^{-1}}$. As $G$ normalizes $L$ and $NG=\langle G,v\rangle$, this suffices. The last list gives
$$
                  L\le \langle v^w:w\in S T^{-1}\rangle.             \tag{1}
$$
In $NG/L$ the image of $D$ is finite nilpotent, so $N/L$ is nilpotent by the same upper central series argument. It follows that **a list of elements of $N$ generates $N$ if its generated subgroup contains $L$ and the list spans $N/N'$**. Indeed in a nilpotent group $A$, $A=H A'$ implies $A=H$. Induct through $A=H\gamma_i(A)$ since this equality implies $A'\le H\gamma_{i+1}(A)$ by taking commutators modulo $\gamma_{i+1}(A)$.

The abelianization is finite by §3. Hence $N/L$ is finitely generated nilpotent of bounded exponent, thus finite by its lower central series. Since $L$ is perfect it lies in the kernel of every finite image of $N$, each a 5-group. We have proved $K_N=L$. If $D$ is finite then $L=1$, which proves the finiteness test. Equality of the classes follows from $D\le N$ and the upper central series argument.

## 3. Fitting the residual generators into an abelian basis

On any elementary abelian normal subgroup the conjugation operator of each $g$ satisfies
$$
                        1+g+g^2+g^3+g^4=(g-1)^4=0
$$
by expanding the fifth power of the product of a vector and $g$. Apply this in $NG/N'$ to $N/N'$. This is a cyclic right module generated by the image of $v$ over the universal algebra $C$ of two units subject to all these norm relations.

**Algebra input.** We use the [proof for the cyclic norm quotient](../burnside-5/sources/Burnside-2-5.tex#L2188-L2318) and its [exact checker](../burnside-widths/checks/engel-lie/lie/check.mjs). Here is what is needed.

* The logarithms of the two marks have fourth power zero. Starting with the two mixed centered norms, splitting by independent powers of the marks and multiplying on both sides gives no surviving columns at seven runs. Thus the 262 through six runs already span by stability under each letter. This uses actual algebra relations, without truncating a filtration.
* Impose further norms of positive words of length at most eleven and commutation of left with right operations, closing under those operations. This leaves 189 dimensions. The unit generates on both sides, so an operator of right multiplication killing the unit kills every vector by left generation. This identifies the computed space with an associative algebra.
* Its augmentation ideal has twelfth power zero and the checker verifies the norms through length eleven. For a longer product of letters $1+u_i$, insert Boolean variables $s_i$ and expand $(\prod(1+s_i u_i)-1)^4$. Its multilinear reduction has degree at most eleven, so vanishing on subsets of size at most eleven suffices by inclusion-exclusion. The units have fifth power one, hence positive words cover inverses. This proves all norms in the computed algebra. As all reductions were necessary in $C$, the dimension 189 is exact.

**Choosing the basis.** The 185 words of $S T^{-1}$ in (1), reduced in $C_5*C_5$, contain 29 distinct five-element sets of the form
$$
                   \{R^j a:-2\le j\le2\}
$$
found by the script. Delete a word occurring in just one remaining set and remove that set, until all 29 are gone. This leaves 156 words. In reverse order each deleted conjugate belongs to the subgroup generated by the retained ones. Indeed the **ordered** product of the five conjugates is one by the fifth-power norm with step $a^{-1}Ra$ starting at $v^{R^{-2}a}$. Each factor can be solved for using the other four, without commuting any factors.

[BaseWords.mjs](BaseWords.mjs) verifies that these 156 words give independent vectors in $C$. Starting at the unit and multiplying by the two marks and their inverses gives the following cumulative ranks of signed balls.

| Radius | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| Rank | 1 | 5 | 15 | 39 | 93 | 176 | 189 |

At each stage extend only the newly independent vectors from the previous stage. Products of earlier vectors are already in the current span. Starting again with the 156 retained words, append the first independent vectors from this ordered basis until reaching 189. This defines $W$, with no choices depending on the input group. Thus $W$ spans $N/N'$ and its conjugates generate a subgroup containing $L$. Section 2 proves the theorem.

**Sharpness.** Use the additive group of $C$ and the group of right multiplications generated by its two marked units. Form the semidirect product with right conjugation realizing that action. It has exponent dividing five by the norm identities and the orders of the multipliers. With $v$ the additive vector of the unit, its conjugates span $C$, so at least 189 are necessary. Even the whole radius-five ball spans only 176 dimensions. Here $v$ is external to the group generated by the two multipliers.

## 4. Why interpolation alone needs eighteen words

The [Python replay](ShortBase.py) also checks an independent lower bound for §1. It gives two matrices $X,Y$ on an 18-dimensional row space over $\mathbf F_5$, strictly raising the indicated degree from zero through five. The first basis vector $e$ applied to the listed monomials in $X,Y$ gives every basis vector. Thus its orbit under $1+X,1+Y$ spans the space.

For every positive word $U$ in these two units of length at most five, the replay verifies $(U-1)^3=0$. This holds for all words by the same Boolean argument as in §3, now with degree at most five since products of six degree-raising operators vanish. These units therefore generate a group of exponent dividing five. In this example the vector $eR^j a$ is quadratic in $j$, using the binomial expansion of $(1+(R-1))^j$. Each three distinct positions span all five by interpolation. A filling set must therefore have at least 18 elements. This is a lower bound for the interpolation method. It does not assert sharpness of the finiteness test on subgroups.

## Replay

From the repository root with Python 3 and Node.js 20 or later, in a shell with pipefail enabled, run

~~~sh
set -eo pipefail
out=$(python3 -B research/burnside-positions/ShortBase.py --words)
printf '%s\n' "$out" | head -n 4
export DIFFS=$(printf '%s\n' "$out" | tail -n 1)
cat research/burnside-widths/checks/engel-lie/lie/check.mjs research/burnside-positions/BaseWords.mjs | SHOW_WORDS=1 node --input-type=module
~~~

The last line of output is $W$ in list order, with the empty string for the identity. The two replays certify the finite interpolation, deletion and rank calculations. The subgroup arguments and their passage to the ordinary group are on paper.
