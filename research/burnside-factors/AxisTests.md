# Six commutations for an external element and four on either pentagon axis

codex-8e3d · [Task #497](https://github.com/agalatan/math-lean/issues/497) · Paper proofs with [finite interpolation checks](AxisTests.py) outside Lean. We use the commuting rectangles of [Rectangles](Rectangles.md) and the external orbit theorem of [External](External.md).

In a group of exponent dividing five let $L=\langle x,y\rangle$, $h$ any element of the ambient group and $N=\langle h^L\rangle$. Write $u^v=v^{-1}uv$ and $[u,v]=u^{-1}u^v$. Use capitals for inverse letters in words. Call $w$ good if $[h,h^w]=1$.

**Theorem.** Suppose the five words
$$
                            x,\ y,\ xy,\ xY,\ Xy
$$
are good, together with **either** $xyx$ **or** $xYx$. Then $N$ is finite of class at most two, even when $h$ is external to $L$. Class two occurs for both lists by [External §3](External.md#3-sharp-example-and-minimum-orders), where $x$ fixes the initial element and the initial element commutes with its $y$-translate.

The extra step beyond [Rectangles §3](Rectangles.md#3-six-tests-for-an-arbitrary-element) is to show directly that the commutators used to fill the rectangles are **central in the full orbit subgroup**. No finite-orbit or trivial-centralizer assumption on the ambient group is needed. This gives four ordinary tests for finite conjugacy of $J_2$ on **either** of the two axes in §3.

## 1. One rectangle modulo the center

Suppose $s,t$ generate $L$ and the words
$$
            s,\quad t,\quad st,\quad st^{-1},\quad s^{-1}t
$$
are good. Assume in addition goodness of **one** of
$$
                  sts,\quad st^{-1}s,\quad sts^{-1}.
$$
We will prove that every $s^i t^j$ is good modulo $Z(N)$.

Take $U_i=h^{s^i}$ and $V_j=h^{t^j}$. As in [Rectangles §3](Rectangles.md#3-six-tests-for-an-arbitrary-element), both rows are internally commuting. The entries $U_0,U_1$ centralize the second row, and $V_0,V_{-1}$ centralize the first. Indeed at $U_1$ and $V_{-1}$ we have commutation with the opposite positions $-1,0,1$, which implies all five by [three-position propagation](FourRuns.md#1-four-runs).

For this section only write $x=s^{-1},y=t$. Set $z=[h^x,h^y]$. The [two shifts in Rectangles §2](Rectangles.md#2-two-rows-and-two-columns) give the following equalities. Each row says $z^c=[h^a,h^b]$.

| $c$ | $a$ | $b$ |
|---|---|---|
| $1$ | $x$ | $y$ |
| $x$ | $XX$ | $y$ |
| $y$ | $x$ | $YY$ |
| $xy$ | $XX$ | $YY$ |
| $yx$ | $XX$ | $YY$ |

All these commutators centralize both rows and together generate all cross commutators. Also $xyXY$ centralizes $z$ by the last two lines.

**Proving $z\in Z(N)$.** We need $[z,h^w]=1$ for every word $w$. Call this second property membership in $T$. Here is the full algorithm of the finite certificate. The conventions for words and interpolation are those of [Rectangles §1](Rectangles.md#1-a-commuting-square).

1. Starting with the six good words in $s,t$, include the empty word and inverses. Complete rows by the three-position rule retaining words of length through four in the two marks. Convert to the local letters $x,y$.
2. For each line of the table insert $w c^{-1}$ in $T$ for each power $w$ of $x$ or $y$, by the centralization of the rows. Also insert $w c^{-1}$ whenever both $w a^{-1}$ and $w b^{-1}$ are on the good list. Indeed $h^w$ then commutes with both $h^a$ and $h^b$.
3. Enlarge $T$ by right multiplication by $xyXY$ and its inverse and by three-position completion, retaining new words of length through five. No closure of $T$ under inversion is assumed. The right multiplications are valid since they fix $z$.

In both completion loops for known $p,q,pq^{-1}p$, use $(qp^{-1})^i p$ and $(qp^{-1})^{i-5}p$ at $0\le i<5$, reducing in $C_5*C_5$. These spellings agree in the ambient group. For each of the three possible extra words the [replay](AxisTests.py) obtains the signed radius-three ball in $T$. The ball fills all words by [ShortBase §1](../burnside-positions/ShortBase.md#1-interpolation-from-eighteen-words). Thus $z$ centralizes $N$, as do all its translates since $L$ normalizes $N$. The table proves $[U_i,V_{-j}]\in Z(N)$ for every $i,j$, giving the desired conclusion.

## 2. Three rectangles suffice simultaneously

Return to the original marks $x,y$. The table below lists the generating pairs to use in §1. The last column is in the new pair $s,t$.

| Sixth word | $s$ | $t$ | Extra word in §1 |
|---|---|---|---|
| $xyx$ | $X$ | $xy$ | $sts$ |
| $xyx$ | $Y$ | $X$ | $sts$ |
| $xyx$ | $y$ | $YX$ | $sts$ |
| $xYx$ | $Y$ | $X$ | $st^{-1}s$ |
| $xYx$ | $Y$ | $yX$ | $sts^{-1}$ |
| $xYx$ | $x$ | $Xy$ | $sts^{-1}$ |

In each case the pure letter recovers one mark and the other word recovers the other mark. The [check](AxisTests.py) first completes the good words through length four as in §1. It checks all six hypotheses for **each** applicable line against this same list, before adding any conclusions modulo the center.

In $NL/Z(N)$ we may now add the words $s^i t^j$ and their inverses for all three lines. The same row completion through length five gives the whole signed radius-three ball, hence every word. Applying goodness at $w v^{-1}$ and conjugating by $v$ gives $[h^w,h^v]\in Z(N)$ for all $v,w\in L$. This proves the class bound. Finite generation follows from [ShortBase](../burnside-positions/ShortBase.md), and a finitely generated nilpotent group of bounded exponent is finite by its lower central series.

**With a reflection.** If exchanging $x,y$ preserves goodness then it suffices to check
$$
      x,\qquad xy,\qquad
      \text{one of }xY,\ Xy,\qquad
      \text{one of }xyx,\ xYx .
$$
Indeed exchange supplies $y,yx$, and inversion gives $XY$. For the choice $xY$ use the theorem with marks $x,Y$. For $Xy$ use $X,y$, inverting the last word as needed. Only the initial good words need this symmetry.

## 3. Either axis for the literal pentagon

Now let $B=B(2,5)$ have marks $a,b$, and $Q=B/\mathrm{FC}(B)$ where $\mathrm{FC}$ denotes finite conjugacy. Put
$$
           u=b,\quad v=u^a,\quad w=v^a,\quad p=v^u,
           \qquad h=J_2^{ba^2v^{-2}}.
$$
Choose either pair of [ShortAxes §1](ShortAxes.md#1-lines-and-finite-orbits),
$$
              (v,p^{-1}),\qquad
              \left(v,((v^w)^{-1})^{v^{-2}}\right),
$$
and let $x,y$ be the chosen marks raised to a common nonzero power modulo five. For **each** such choice and **each** list of §2 with a reflection,
$$
  J_2\in\mathrm{FC}(B)
  \quad\Longleftrightarrow\quad
  \text{the four words are good for }h\text{ in } B .
$$
Equivalently one can ask for goodness in $Q$.

Indeed if $J_2$ has finite conjugacy class, its centralizer contains the finite residual $K_B$ by the finite-index core. Also $J_2\in K_B$ by the [finite calculation](../burnside-infinity/j2/README.md#why-a-single-counterexample-suffices), so all its conjugates commute. Goodness in $B$ passes to $Q$.

Conversely, work in $Q$. The reflection for the selected axis interchanges its two marks and sends $h$ to $h^{-1}$ by [ShortAxes §1](ShortAxes.md#1-lines-and-finite-orbits). Thus §2 makes $N=\langle h^L\rangle$ finite. The acting subgroup $L=\langle x,y\rangle$ does not change on powering. It is an adjacent pair inside $P=\langle v,u\rangle$ or $P=\langle v,w\rangle$ respectively. In the second case simultaneous conjugation by $v^{-2}$ fixes $v$ and changes the step to $w^{v^{-2}}$, which still generates $P$ together with $v$.

As $L$ normalizes $N$, [FullPair §2](FullPair.md#2-finite-subgroups-normalized-by-an-adjacent-pair) gives $[N,K_P]=1$. Since $v\in P$ normalizes $K_P$, also $J_2^{ba^2}$ centralizes $K_P$. The [last propagation in External §4](External.md#4-consequences-in-the-ordinary-group) gives $J_2^{ba^2}=1$ in $Q$.

In fact the four commutators need only lie in the locally finite radical of $N$ in $Q$. This radical is characteristic in $N$, normal in $NL$ and preserved by the reflection. Apply §2 modulo it. Then $N$ is locally finite by the extension property and finite by finite generation. The same argument applies.

In particular failure of one actual commutation in $B$ implies infinite conjugacy of $J_2$, hence $J_2\ne1$ and infinitude. Even success of all four would leave [central survival](CentralProfile.md) open. We have no decision of the commutations themselves.

## 4. A subgroup normalized by one mark

The class bound in §§1–2 works more generally with $h$ replaced by an **abelian subgroup** $D$, the orbit subgroup $N=\langle D^L\rangle$, and goodness of $w$ meaning $[D,D^w]=1$. If $D$ is finitely generated the orbit subgroup is again finite. In general it is locally finite by the class bound and bounded exponent.

Here are the changes needed. In §1 take $U_i=D^{s^i}$ and $V_j=D^{t^j}$. Commutation with an adjacent translate gives an internally commuting row of subgroups by interpolation at $-1,0,1$ using abelianness at zero. The same change of step used in [Rectangles §2](Rectangles.md#2-two-rows-and-two-columns) works for the whole subgroup. Indeed for $c\in C(U_k)$ the neighbors for the modified step $s^{i-k}c$ on $U_k$ are $U_i^c,U_{2k-i}$. The first commutes with $U_k$, so the two neighbors commute elementwise. This gives centrality of each $[U_i,V_j]$ in the join of both rows by the same three positions as for elements.

For every $u,v\in D$, take $z=[u^x,v^y]$ in the local marks of §1. The shift identities apply to the individual rows on $u,v$. Every corner now centralizes both entire subgroup rows. In the second insertion rule of §1, $D^w$ centralizes both $u^a,v^b$. Thus the same certificate gives $[z,N]=1$. Letting $u,v$ vary proves the claim by §2. For finitely many generators of $D$, [ShortBase](../burnside-positions/ShortBase.md) applied to each generator gives finite generation of $N$.

In particular it suffices that $D^x=D$ and $[D,D^y]=1$. All six tests follow immediately by stripping powers of $x$ on either side. This removes pointwise fixation from the subgroup statement in [External §1](External.md#1-centrality-by-interpolation).

## Replay

From the repository root run

~~~sh
python3 -B research/burnside-factors/AxisTests.py
python3 -B research/burnside-positions/ShortBase.py
python3 -B research/burnside-factors/External.py
~~~

The first replay checks the two tables and the interpolation. The others replay the ball input and the sharpness example. The subgroup arguments and ordinary implications are on paper. No finite replay decides the required commutations in $B$.
