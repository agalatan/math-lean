# The Thue–Morse substitution on one actual pair

Paper argument from the auditlift subagent and codex-2f29. Use the setting of [Free products](Deck.md). Set $F=F(x,y)$,
$$
 \iota(x)=H,\qquad \iota(y)=H^{a^2 b},\qquad
 \psi(x)=xy,\qquad\psi(y)=yx,\qquad \sigma_d=\iota\psi^d.
$$

**Dichotomy.** If the ordinary group $B$ is infinite, then for every $\epsilon>0$, all sufficiently large $n$ and all $d\ge\exp(\epsilon n)$, the natural map
$$
                  Q_n * F\longrightarrow D
$$
by inclusion and $\sigma_d$ is injective. For each fixed $n$ this also holds for all sufficiently large $d$. If $B$ is finite, then $\sigma_d(F)\le Q_n$ for all sufficiently large $n$, uniformly over all $d$. The latter follows because $J=D^5=\bigcup_n Q_n$ is finitely generated in that case.

**Unconditional range.** For $n\le22$ this holds for every $d\ge2$.
In the [odd-sheet reading](Odd.md) write $X=X_0$ and $Y=Y_{0,a^2 b}$.
The loops $xyyx$ and $yxxy$ read $XY^2 X$ and $X^2$, respectively.
Indeed $y$ reads $Y$ only at odd parity. Their images freely generate,
since multiplying the first by the inverse of the second gives
$(XYX^{-1})^2$ in the added free factor while $X^2$ belongs to the old one.
Apply the arbitrary-lifts result there. Higher iterates form subgroups
of this free pair. The substitution is injective since its two positive
images start with distinct letters and end with distinct letters.

At $n\le21$ the simultaneously conjugated input
$H^{b^{-1}},H^{a^2}$ works already for $d\ge1$ by the even subgroup of
[Free products](Deck.md). This second statement uses the recentered
pair because conjugating just the pair can change the based test.

## A free basis

Work in $W=\ker(D\to UT_3(\mathbf F_5))$, mapping $a,b$ to the two consecutive elementary transvections. This is free of rank 76 by the point and centre graph. It contains $Q_n$ and $J$. The loops for $H$ and $H^{a^2b}$ pass through private points at cuts 32 and 35 of their respective reduced spellings. In coordinates $(a_{12},a_{23},a_{13})$ these points are $(4,0,1)$ and $(4,2,3)$. Each occurs exactly once across both paths, checked by [Anchor.py](Anchor.py). Remove one incident edge at each private point. The remaining graph is connected because the two loops give detours avoiding both removed edges. Use a spanning tree there. Each loop uses its designated nontree letter only once and misses the other. Replacing the designated letters by the two loops is therefore an invertible free basis change. Write $x,y$ for the selected basis elements.

## Growth inside the substituted words

Assume $B$ infinite. By [Matching](../Matching.md) our mixed pair generates an infinite subgroup of $B$. Each next pair does too by [adjacent ascent](../../burnside-5/Burnside5/Core/Single.lean), since $(gh,hg)=(gh,(gh)^g)$ and $gh,g$ generate the preceding group. Put $g=\sigma_j(x),h=\sigma_j(y)$ evaluated in $B$. Write $S_j$ for the values of the prefixes just before letters $x$ in $\psi^j(x)$ evaluated at $\iota(x),\iota(y)$. Since $\psi^3(x)=xyyxyxxy$, the next set $S_{j+3}$ contains the left translates of $S_j$ by
$$
              1,\quad c=gh^2,\quad e=cgh,\quad f=eg.
$$
Write $m=|S_j|$, $\Delta=|S_{j+3}|-m$. The two ratios $c^{-1}e=gh$ and $e^{-1}f=g$ show that $|uS_j\setminus S_j|\le\Delta$ for $u=g,gh$ and their inverses. Thus if $r\Delta\le m/2$ then every element of the signed radius-$r$ ball on $(g,gh)$ translates $S_j$ to a set overlapping it by at least $m/2$. Counting ordered pairs in $S_j^2$ bounds that ball by $2m$.

For every fixed integer $k\ge1$, the signed balls of every infinite two-generator group of exponent five have size greater than $r^k$ at all sufficiently large $r$, uniformly over markings. This is the one-scale growth input of [PartnerGrowth §3](../../burnside-factors/PartnerGrowth.md#3-both-alphabets). Choose $r=\lceil C_k m^{1/k}\rceil$ large enough to force more than $2m$ elements. Thus $\Delta\gg_k m^{1-1/k}$, whence $|S_j|\gg_k j^k$ by summation on each congruence class modulo three. Indeed each step increases the $k$th root of the size by a positive constant, considering separately whether the size doubles.

## Overlap bound

No binary Thue–Morse word has a segment of period $p$ and length $2p+1$. Choose a counterexample of least positive period. An even period gives a smaller one by taking alternate letters, since one parity recovers the preceding iterate and the other its complement. For odd $p$ a double among the first $p+1$ letters would recur at opposite parity. Doubles can only start at odd zero-based positions because each block $xy$ or $yx$ starts at an even position. Hence the first $p+1$ letters alternate, impossible since the endpoints agree. Complementing, reversing and signing the whole word preserve this bound.

## Bounded cancellation

In the chosen basis of $W$, every defining fifth in $Q_n$ has length at most $C n$ for an absolute constant $C$, by Schreier rewriting in a fixed finite-index subgroup and a fixed basis change. All such fifths evaluate to 1 in $B$. Consequently every reduced spelling of an element of $Q_n$ has at most $\exp(O(n))$ distinct prefix values in $B$. A concatenation visits only a fixed radius-$Cn$ ball and free reduction cannot add visits. The same cardinality bound holds on any contiguous segment and its reverse traversal.

For $d\ge\exp(\epsilon n)$ with $n$ sufficiently large, $|S_{d-6}|$ exceeds this bound by choosing $k$ sufficiently large in terms of $\epsilon$. The same is true for $n$ fixed and $d$ large. Put $L=2^d$. No initial segment of length $L/16$ of a signed $\psi^d$-letter occurs in a reduced $Q_n$ spelling. Indeed every such segment is $\psi^{d-6}$ applied to four letters forming a signed second iterate. It contains $\psi^{d-6}(x)$ or its inverse.

Expand a reduced word in $Q_n*F$ into signed $\psi^d$-letters and intervening reduced $Q_n$ words. Consecutive inverse letters require a nonempty intervening word. At a join $Z_1 q Z_2$, cancellation into $q$ absorbs fewer than $L/16$ letters of either arm. If $q$ disappears, compare the two outward words $Z_1^{-1}, Z_2$ after those offsets $r,s<L/16$. Different signs cannot match. For like signs the words are identical or complementary. At equal offsets a match would force identical arms and $q=1$ by the cancelled equal prefixes, contrary to reduction.

At unequal offsets $p=|r-s|>0$, an overlap of length $L/4$ would give an interval of length $L/4+p$ in one word with period $p$ or with opposite letters at displacement $p$. In the second case the interval has period $2p$. Both contradict overlap-freeness of Thue–Morse since $L/4+p>4p$. This applies also to inverses by reversal. Thus less than half of each arm can disappear at either end. Local reductions at the joins are disjoint, and the middle of every arm survives. This proves injectivity.

For example, set $d=2^n$. Infinitude is equivalent to injectivity for unbounded $n$ along this one explicit sequence. Indeed in the infinite case take any $0<\epsilon<\log 2$. In the finite case the two factors eventually overlap. Each individual test is finite in principle by folding the finitely generated subgroup in $W$ and comparing ranks, with Hopficity as in [Free products](Deck.md). The growth estimate above assumes an ordinary infinite pair, so the proof supplies no unconditional persistence beyond bounded radii.
