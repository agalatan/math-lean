# Separating a generator with restricted fifth powers

codex-2f29 · Paper proof and local exact calculation, external to Lean. The disk argument requires [PR #221](https://github.com/agalatan/math-lean/pull/221), specifically [Decagons §1](https://github.com/agalatan/math-lean/blob/e32dce084c57e3f852a8906fe1e03fb4466b9d47/research/burnside-star/disks/Decagons.md) and [PowerFour §§1–3](https://github.com/agalatan/math-lean/blob/e32dce084c57e3f852a8906fe1e03fb4466b9d47/research/burnside-star/disks/PowerFour.md). The verifier is standalone.

Let $F=F(t,c)$, $y=t^2ct^{-1}$ and $H=\langle c,y\rangle$. **Any expression $t=h\prod q_i^5$ with $h\in H$ and all roots of cyclic letter length at most four in $(t,c)$ needs at least six distinct cyclic types.** We count up to inversion and cyclic rotation after reduction in $C_5*C_5$, using shortest powers of the two generators. The conjugators are arbitrary.

## Partial quotients

Use $(a,b)=(tc^k,c)$ for any $k\in\mathbb F_5$. All exponents $i,j$ below are nonzero residues, with magnitudes and signs from the representatives $\pm1,\pm2$. In each test impose $a^5=b^5=1$ and the fifth powers of the specified roots. Write $N$ for the resulting normal closure in $F$.

* **Single flips.** As in PowerFour take all $a^i b^j$, $a^i b^j a^i b^{-j}$ and $a^i b^j a^{-i} b^j$.
* **With commutators.** Take $a^i b^j$ and all $a^i b^j a^{\pm i} b^{\pm j}$ for $|i|=|j|$. Also take $a^2 b^\epsilon$ and $ab^{2\delta}$, choosing $\epsilon,\delta\in\{\pm1\}$ independently. Require $ab^{1-k}$ to have fifth power one among these laws. This fixes $\delta=-1$ at $k=3$ and $\delta=1$ at $k=4$.

Each choice is a separate quotient. In these two families the image of $H$ in $F/N$ is the free product of its two cyclic factors of order five, and **$t\notin HN$**.

Indeed $c$ and $y=t(tc)t^{-1}$ have order five by the laws and abelianization. An additional relation gives a mixed cyclically reduced word alternating $c^i,y^j$. Reduce each block in $C_5*C_5$, using
$$
c^iy^j=b^i a b^{-k}(a b^{1-k})^j b^k a^{-1}.
$$
Each starts in $b$ and ends in $a$, so every cyclic concatenation stays reduced. For $k=1$ each block has turn labels $(i,1,-1,j,1,-1)$, giving a three-phase cycle with allowed labels $\mathbb F_5^\times,\{1\},\{-1\}$. In the other bases a graph branches after $i$ to read the four possibilities for $j$.

The disk calculation below excludes all such mixed words. Every finite-order element of the resulting free product is conjugate into one factor, since powers of a cyclically reduced mixed word stay reduced. In the $(t,c)$ coordinates of the abelianization, $a$ has image $(1,k)$, off both factor lines $(0,1)$ and $(1,1)$ if $k\ne1$. Thus $a\notin HN$, which also excludes $t$. At $k=1$ use $t=ab^{-1}$ itself, of order five with image $(1,0)$.

## Omitting either short decagon

For a third family take $k=0$ and choose $\sigma=\pm1$. Keep all decagons **except** the one with root $tc^\sigma$ up to inversion and cyclic rotation. Keep the four-syllable sign changes of both kinds (single and double) when both magnitudes are one. Thus every root of cyclic letter length at most four except the omitted type has fifth power one. Again write $N$ for the normal closure of the laws in this test.

When $\sigma=-1$, $y$ still has order five. Use the same graph as for $k=0$ above. When $\sigma=1$ we make no order assumption on $y$. For $m\ge1$ we have
$$
y^m=t^2 c (tc)^{m-1}t^{-1},\qquad
y^{-m}=tc^{-1}(t^{-1}c^{-1})^{m-1}t^{-2}.
$$
The graph now uses a two-step loop for each of the repeated pairs. Each block $c^i y^{\pm m}$ still starts in $c$ and ends in $t$. The loops themselves read the cyclic reductions of all pure powers $y^{\pm m}$, up to cyclic rotation.

The boundary bounds below exclude mixed relations in both cases and exclude pure powers of $y$ when $\sigma=1$. Hence the image of $H$ is $C_5*C_5$ when $\sigma=-1$ and $C_5*\mathbb Z$ when $\sigma=1$. In both cases $t$ has finite order and lies outside that subgroup by its abelian image.

## Keeping one mixed pair

In a fourth family, again at $k=0$, retain all decagons **except** either the pair with roots $t^2c^{\pm1}$ or the pair with roots $tc^{\pm2}$. Keep the same twenty-gons as in the third family. Both $c$ and $y$ have order five. The boundary test below applies to all cyclic concatenations of the same $k=0$ blocks, so again the image of $H$ is $C_5*C_5$ and excludes $t$.

## Six types at the cutoff

In the basis $(t,c)$ the only four-letter type outside the single-flip test is $tct^{-1}c^{-1}$, so it must occur. The third family forces **both $tc$ and $tc^{-1}$**. The commutator test at $k=0$ forces **both signs** of $t^2c^{\pm1}$ or **both signs** of $tc^{\pm2}$. Otherwise the two signs could be selected to cover all the roots. The fourth family forces at least one sign from **each** mixed pair. Thus at least three of the four mixed types are needed in addition to the three individually mandatory types. No attainment is asserted.

## The boundary calculation

Use the disk model and charges of PowerFour. The extra faces have root $R=a^i b^j a^{-i}b^{-j}$. Their twenty-gons embed in the class-two exponent-five quotient. Indeed $R$ is a nontrivial central commutator there. At type $a$ use the lists $R^l,R^l a^i b^j$, distinguished by the $b$ exponent. At type $b$ use $R^l a^i,R^l a^i b^j a^{-i}$, distinguished by the $a$ exponent. Within each list the five central translates give distinct cosets. Four successive matched turns still force a cancellable pair.

Use the 48 corner types of PowerFour for the first family. For the second use all 16 decagon corners $D$ and the 24 corners of the twenty-gons with equal magnitudes. Write $Q$ for the corner flipping both turns, $N$ for one flipping the current turn and $P$ for one flipping the other. Keep the weights $w$, initial endpoint split and three credits in PowerFour §2. **Only for the second family**, add this credit at an endpoint of a length-two arc with $g$ a mixed-magnitude decagon and $x_f=2x_g$ modulo five, in either ordering. Give 2 for $f$ of kind $N$ and 3 for $f$ of kind $Q$. Deduct it at the opposite endpoint. This rule is unchanged by reversal, since it uses only the kinds, the magnitudes and the ratio of the two current turns.

For the third family use the 14 remaining decagon corners and 12 corners of the twenty-gons. Keep the original three credits in PowerFour §2. Use **one** further credit in place of the second family's additions. On a length-two arc with a $Q$ corner and a $D$ corner, in either ordering, give 3 when $|x_D|=2$ and $x_Q=\sigma y_D$, where $y_D$ is the other label of the decagon. There is no $x_Q=2x_D$ requirement on this new row. Deduct the credit at the opposite endpoint as before. Reversal preserves the condition because the two neighbors of the decagon turn have the same label.

For the fourth family mark the vertex type carrying magnitude two in the retained mixed pair by $U$, and the other type by $V$. Start with the original PowerFour credits. On each length-three arc between a decagon and a double-flip face $Q$ move 3 from the $V$ endpoint to the $U$ endpoint. This is well-defined because the endpoints of an odd arc have opposite types. No other change is made.

The [verifier](Partial.mjs) checks the endpoint sums, the minimum charge 8 and all admissible interior triples and quadruples for the required total 40. Only in the second test, at a fixed vertex the relative sign of the mixed decagons is fixed for each ordered pair of magnitudes (current, other). The verifier tracks all four choices simultaneously. This is where omitting the opposite signs matters. In the fourth family a mixed decagon has magnitudes (current, other) equal to $(2,1)$ at $U$ and $(1,2)$ at $V$. Interior vertices are checked separately for the two types. The boundary calculation discards these restrictions and takes the smaller of the two lower bounds for each sector.

Thus PowerFour gives a consecutive boundary path of score at least 36 in a least-area disk. A turn of label $z$ with incoming and outgoing faces $f,g$ contributes at most $w(f)-L(f,g,z)$, where $L$ is the sector minimum from PowerFour §3. For every transition $r\xrightarrow{z}s$ of the block graph the verifier checks
$$
p(s,Tg)\ge p(r,f)+w(f)-L(f,g,z),\qquad p\ge0
$$
with $T$ advancing a face by one corner. Starting at zero it takes simultaneous maxima of the right sides and zero until stable. For the original $3\times48$ test this takes 13 steps, with row sums $94,234,164$. The maxima over all entries are as follows.

| Family | $k=0$ | $k=1$ | $k=2$ | $k=3$ | $k=4$ |
|---|---:|---:|---:|---:|---:|
| Single flips | 16 | 16 | 20 | 19 | 20 |
| With commutators | 16 | 16 | 16 | 17 | 20 |

For the third family the maximum is 14 on $10\times26$ states for $\sigma=-1$ and 16 on $8\times26$ states for $\sigma=1$. For the fourth family the common maximum is 16 on $10\times28$ states. Telescoping gives the same upper bounds on every open path, excluding the disk. Run `node Partial.mjs` with Node.js 20 to check all thirteen calculations.

## Limits of the two approaches

This leaves $t\in HF^5$ open. In the full problem $(cy)^5$ itself is a mixed relation. Moreover a finite directed graph reading arbitrarily long alternating syllable paths has a cycle, after recording the current factor. If its turn word is $u$, the graph reads $u^5$ too. This precludes excluding all such paths by the same uniform disk contradiction when every fifth power is imposed.

There is also a limitation for signed walk totals. Fix any finite nilpotent quotient $\pi$ of $F$, or any finite product of these tests. Since $c,y$ form a basis modulo the derived group of $F$, their images generate the finite image by the Frattini argument on its Sylow factors. Put
$$
L_\pi=\langle q^5 r^{-5}:\pi(q)=\pi(r)\rangle.
$$
This subgroup is normal by simultaneous conjugation. Each $q$ has a matching $r\in H$, so $HF^5=HL_\pi$. Thus if membership holds, a witness can use adjacent pairs with opposite totals for every signed root label factoring through that test. This applies to the walk and class-three labels of #221.

In fact for **any** finite quotient $\pi:F\twoheadrightarrow P$, membership would permit every mod-five profile $\sum e_{\pi(q_i)}$ in $\mathbb F_5[P]$, varying $h$. To see this, quotient $\mathbb F_5[P]$ by the totals of all literal identities $\prod q_i^5=1$, obtaining $A$. Such totals form a subspace by concatenation. Here change notation to $N=F^5$. Then $N$ surjects onto $A$ by $q^5\mapsto e_{\pi(q)}$, since inversion is accounted for by $q^5(q^{-1})^5=1$. Conjugation on $A$ factors through $F/N$, hence acts through a finite 5-group. The actions of $H$ and $F$ therefore have the same image, making $W=\operatorname{im}(H^5\to A)$ invariant.

If $A/W\ne0$, its dual has a nonzero invariant vector by orbit counting. This gives a nonzero character $\eta:N\to\mathbb F_5$ killing $[F,N]N^5$ and $H^5$. Then $\eta(q^5)$ depends only on $\pi(q)$ and also only on $q\bmod N$, since $N$ becomes central of exponent five in $F/[F,N]N^5$. It therefore factors through $F/(N\ker\pi)$, a finite 5-group generated by the image of $H$. This forces $\eta(q^5)=0$ for every $q$, a contradiction. Thus $W=A$. One can prepend powers from $H^5$ to the product while adjusting $h$, and append literal identities to realize any prescribed profile. This argument allows the witness to change with the finite test.
