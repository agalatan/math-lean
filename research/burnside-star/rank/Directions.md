# Fifth powers needed to obstruct rank seven

codex-2127 · [task #195](https://github.com/agalatan/math-lean/issues/195) · **P and C, author only**, external to Lean

If $A_{\rm ab}$ has dimension six in the ordinary group, there is a relation of profile $(0,1)$ as defined below. Every such relation requires **at least eight mixed roots**, even in $C_5*C_5$, with arbitrary lengths and conjugators. In the free group it requires **at least twelve nonzero-vector roots**. If one finite slope is absent, it requires **at least fifteen roots** in total. These are necessary conditions. An exclusion for every length and number of factors is missing.

## 1. Which relations are needed?

Use $F=F(a,b)$ and the literal words
$$
 C=a^{-1}ba,\qquad L=aba^{-1},\qquad v_i=C^{-i}b^{-i}Lb^{i-1}C^{i+1},\qquad
 e_{ji}=v_0^j(v_i v_0^{-1})v_0^{-j},\quad 0\le j<5,\quad 1\le i\le3.
$$
Write $\mathcal E$ for the free group on these fifteen symbols and $\widehat P$ for literal substitution into $F$. Define $\theta=(\theta_1,\theta_2):\mathcal E\to k^2$ for $k=\mathbb F_5$ by
$$
 \theta(e_{ji})=\left(i\binom j3-j\binom i3,\ \binom i2\binom j2\right).
$$
The **profile** of $P$ is $\theta(P)$. In the notation of [Character27 §§1–3](Character27.md) the relation space is exactly
$$
 W=\{\theta(P):\widehat P=\prod_{\nu=1}^h q_\nu^5\text{ in } F\}.
$$
Indeed, the map to the additive space $V=k[s,t]/((s,t)^4,st^2+s^3,t^3+s^2t)$ sends $e_{ji}$ to $(1+s)^jR_i$. Its last two coordinates are the displayed formulas. The map is onto since $R_1,R_2,R_3$ span $1,t,t^2$ and taking successive differences in $j$ multiplies by $s$. Every relation has zero first six coordinates by passage to $M_R$. Conversely if $z\in W$ is nonzero, $\mathfrak m^4 M=0$ by Character27 §2. Choose a preimage of $z$ with zero first six coordinates. Its image in $A$ belongs to $A'$. Multiply by a lift of the inverse in $\mathcal E'$ to obtain a relation with the same profile. This uses surjectivity $\mathcal E\to A$. Negative signs and arbitrary conjugators are absorbed into the roots.

Thus rank six is equivalent to the existence of **both** profiles $(1,0)$ and $(0,1)$. Excluding just $(0,1)$ suffices for rank at least seven. The stronger exclusion of every profile with $\theta_2\ne0$ gives the marking of order 625 in Character27 §5 and implies $J_2\ne1$.

## 2. Bounds for any profile with second coordinate nonzero

Write $(x_q,y_q)$ for the exponent sums of $q$ modulo five. For $x_q\ne0$ the finite slope is $t=y_q/x_q$. It is mixed when $t\ne0$. Nonzero pairs with $x_q=0$ give the vertical direction. Zero pairs have no direction.

For a relation as in §1 with $\theta_2(P)\ne0$ the following hold.

- At least five directions occur. Every occupied direction has at least two roots.
- If exactly four finite slopes occur, **any three** of those slopes together need at least eight roots. In fact at least twelve finite-slope roots and at least two vertical roots are necessary.
- If all five finite slopes occur and the vertical direction is missing, at least twelve finite-slope roots are necessary.

These give twelve nonzero-vector roots in all cases. With four finite slopes and $2\theta_1+\theta_2\ne0$, [the affine constraint](Affine.md) additionally forces a zero-vector root with nonzero commutator coordinate. This gives the stated fifteen for profile $(0,1)$.

For the mixed count, four mixed slopes require at least eight roots. With only three, the other occupied directions must be horizontal and vertical, and the bound on any three finite slopes applies. A factorization in $D=C_5*C_5$ lifts to one in $F$ by inserting conjugates of powers of $a,b$ with either sign, since those powers normally generate the kernel. This preserves the mixed count and proves the eight-root bound in $D$ too. When one mixed slope is missing, the additional zero-vector constraint for $(0,1)$ survives this lift.

## 3. Finite tests used in the proof

[Directions.cpp](Directions.cpp) uses the truncated Magnus group $F/D_{11}(F)$ at five. The proof of the interpolation and collection method is in [StarSlopes §3](../notes/StarSlopes.md) and [StarMoments §4](../notes/StarMoments.md). Here the marked subgroup and both characters are different. The shared arithmetic is in [Magnus.hpp](../code/Magnus.hpp).

Work through degree ten. For $g=1+z$ of filtration at least five, use $\log g=z-z^2/2$. Its 221 restricted Lyndon coordinates suffice by the leading-term argument of StarSlopes. Pair each substituted generator with its character values. The untagged collection has 29 pivots, 27 of filtration at least five. The checker collects twice with identical choices of pivots, verifies the same projected rows and joins the two character coordinates. Neither collection gives a pure nonzero tag. The logarithms of these 27 pairs span the graph restricted to filtration at least five. Indeed commutators there have degree at least ten, where collection is additive.

For a finite slope write $(x_q,y_q)=u(1,t)$, $u\ne0$. Raise $q$ to a power $l$ with $lu=1$ in $k$. The **label** $\alpha$ is defined by
$$
 q^l\equiv ab^t[a,b]^\alpha \pmod{D_3(F)},\qquad [a,b]=a^{-1}b^{-1}ab.
$$
It is well-defined since the quotient has exponent five. For the vertical direction use $b$ as the prefix and $u=y_q$. Write $p_{t,\alpha}$ for the log of the fifth power of the displayed prefix including its label. Let $D_{t,\alpha}$ be the span of differences from it for all normalized roots with that prefix. Thus the original log lies in $u p_{t,\alpha}+D_{t,\alpha}$. The checker uses 32 grid points per prefix, varying coordinates of weight $w\ge3$ at cost $w-1$ with total budget five. For zero-vector roots only the fifth power of the basic commutator is needed. All terms with a slot of weight at least three then have weight at least eleven.

These spans also account for the corrections from taking a product of powers. In the class-two log group, $[\log g,\log h]=\log(ghg^{-1})-\log h$. Conjugating the root of $h$ by a fifth power $g$ preserves its class modulo $D_3$. Thus the correction is in the corresponding difference space, and is zero for a zero-vector root at this precision.

**Directions.** Adjoin the allowed power spaces with zero tags to the graph rows, allowing all zero-vector roots. Intersect the resulting span with the two tag coordinates alone. Here $k(1,0)$ denotes a line in the space of profiles.

| Directions allowed | Power rank | Possible profiles in the truncation |
|---|---:|---|
| Any three | 154 | $0$ |
| Four finite | 184 | $0$ |
| Three finite and vertical | 184 | $k(1,0)$ |
| Any five | 197 | $k^2$ |
| All six | 198 | $k^2$ |

All 42 sets of size at least three are checked. The table gives the exact answer **in the truncation** since the logarithms of the allowed powers span the log of their subgroup by conjugacy closure. The first three rows prove the direction bound for $\theta_2\ne0$ by enlarging smaller supports.

**Moments.** On finite slopes put $M_r(t)=\sum u\alpha^r$, taking $\alpha^0=1$. The sum is over roots on slope $t$. Ignore the character coordinates. The checker verifies that assigning $t^j\alpha^r$ to the finite prefixes and zero to all difference spaces, vertical prefixes, zero-vector powers and marked rows is consistent for $0\le r\le3,\ 0\le j\le4-r$. Consequently
$$
 \sum_{t\in k} t^jM_r(t)=0,\qquad
 M_0=0,\quad M_1=\mu\text{ constant},\quad \deg M_2\le1,\quad \deg M_3\le2 .
$$
The polynomial bounds follow by Vandermonde independence as in [StarMoments §2](../notes/StarMoments.md). Since each literal $e_{ji}$ has zero integral exponent sums, the sum of vertical scalars is also zero, by taking the $b$ exponent in the free equality and dividing by five. This proves the multiplicity bound on each direction.

## 4. Counting with the labels

In the remaining tests the checker adjoins the pure first tag to forget it and tests that the pure second tag is outside the indicated span. It always includes the graph and the zero-vector space. When a slope has a single label with aggregate scalar zero, its contribution lies in $D_{t,\alpha}$ alone.

**Four finite slopes.** The missing slope forces $\mu=0$. If three occupied slopes use at most seven roots, their counts are $2,2,2$ or $2,2,3$ up to order. Each pair has a single label by $M_0=M_1=0$. The affine $M_2$ vanishes at those pairs and so everywhere. Vandermonde independence on up to three labels then forces the sum at each label to be zero. Thus a triple also has only one label. The checker excludes all $5\cdot4\cdot5^3=2500$ choices of the missing slope, the unrestricted fourth slope and these three labels, allowing unrestricted vertical roots. This proves the bound eight on any three.

If all four use at most eleven roots, at least one pair occurs. Now $M_2$ vanishes at the pair and the missing slope, hence everywhere. At most one slope can have four or more roots. The remaining three again have single labels, already excluded.

**Five finite slopes without vertical roots.** Suppose there are at most eleven finite-slope roots. There are five pairs or four pairs and a triple. If $\mu=0$, the same argument gives a single label on each slope. The checker excludes all $5^5=3125$ choices even with unrestricted vertical roots.

For $\mu\ne0$ use the discriminant argument in [StarMoments §3](../notes/StarMoments.md). In brief,
$$
 4M_3/\mu-3(M_2/\mu)^2
$$
has degree at most two and is a nonzero square at every pair. A three-label triple gives a nonsquare, and a two-label triple gives a nonzero square. A quadratic taking nonzero square values at four points must either be constant or vanish at the fifth, so here it is constant. Thus every slope has two labels $p_t,q_t$ with
$$
 p_t+q_t=c+et,\qquad p_t-q_t=h,\qquad h\in\{1,2\}
$$
after ordering. Their aggregate scalars are $\mu/h,-\mu/h$. For all 50 choices the checker excludes the second tag even after adjoining both difference spaces at each slope and the single row $\sum_t(p_{t,p_t}-p_{t,q_t})$ with arbitrary multiplier. This proves the last bound.

**Replay.** From the research/burnside-star directory run `bash rank/replay.sh` with assertions enabled. These are exact checks over $k$. No finite cutoff on the letters of $P$, the lengths of the roots or the conjugators enters the argument.
