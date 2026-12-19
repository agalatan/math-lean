<!-- TwoExtra.md -->
# Two extra quadratic slots at width sixteen

Run `node TwoExtra.mjs` under Node.js with no dependencies. The notation, target $T=W-1$, choice of reference words, interpolation argument and higher-label treatment of ordering terms follow Sections 1 and 2 of *Fifteen fifth powers do not suffice*. All vector spaces are over $\mathbf F_5$.

**Claim.** Suppose each occupied slot $(L,a)$ has total weight zero. At width sixteen through degree eleven, the following lists are impossible, allowing additional roots with vanishing exponent vectors.

- Five lines with two quadruples, two triples and a pair, both quadruples consisting of two pairs at distinct labels.
- Six lines with two quadruples and four pairs, both quadruples consisting of two pairs at distinct labels.
- Six lines with a sextuple and five pairs, the sextuple consisting of three pairs at distinct labels.

In the first case each triple occupies one slot. Every pair in this note has opposite weights $k,-k$.

## Setup

Write $F_s(u,v,w,\ldots)$ for the logarithm in slot $s$ with cubic, quartic and fifth-degree labels $u,v,w$. Its weighted degree is at most $D-5$ through degree $D$, the costs being $2,3,4,\ldots$. Denote by $H_s,B_s,C_s$ the spans of differences from changing all labels starting respectively at $u,v,w$, allowing arbitrary earlier labels in this slot. Each span test allows the zero-vector span $Z$ and both conjugation columns, which vanish at cutoffs below ten. In the last test we use only changes in degree six and higher in place of $C_s$, together with the fifth-degree columns at the required cubic labels. These spaces include all required ordering terms as conjugation by a fifth power changes a root only from degree six on. The checker interpolates on the Newton grid and retains common pivot columns ordered by degree. Every retained column is an actual Magnus coefficient.

Label the lines $0,\ldots,4$ by $(1,t)$ and line $5$ by $(0,1)$. Write $\tau=1/t$ for nonhorizontal lines, taking $\tau=0$ at line 5. The substitution $x\mapsto x^r,\ y\mapsto x^m y$ acts by $\tau\mapsto r\tau+m$. For $r\ne0$, the normalized quadratic label on a fixed line changes by an affine bijection. Indeed the commutator coordinate scales by the determinant divided by the nonzero factor used to renormalize the line, plus a translation from the reference word. Hence identical and distinct labels are preserved. In degree ten $T$ scales by $r^7$, irrelevant in the homogeneous membership tests used for these orbits. At degree eleven we use only $r=1$, when the substitution fixes $x^y$ and $W$ exactly. Independently, simultaneous conjugation sets the quadratic labels of the first two undoubled lines to zero.

For a pair write $\delta=k(u_+-u_-)$, $V=k(v_+-v_-)$, $t=(u_++u_-)/2$, $m=(v_++v_-)/2$. For a triple let $\delta$ be its weighted cubic sum. Through eight all cubic and quartic contributions are linear in the weighted sums. To use a known $\delta$ later for a pair, put $f(u)=F_s(u,0,0,\ldots)$. Modulo $B_s$, the contribution belongs to
\[
 f(\delta)-f(0)+\operatorname{span}_{c}
 \{f(c+\delta)-f(c)-f(\delta)+f(0)\}.
\]
Indeed telescope from $u_-$ by $k^{-1}$ steps of size $\delta$, then multiply by $k$. The expression in braces has degree at most two in $c$ through eleven, so five nonzero Newton points suffice. When $\delta=0$, a pair agrees through cubic degree. Its contribution through ten modulo $C_s$ is
\[
 L_s V+M_s(t,V)
\]
where $L_s$ is the pure quartic linear coefficient and $M_s$ the mixed cubic and quartic coefficient. In particular at nine it suffices to solve for $V$ modulo the fifth-degree columns.

## Two split quadruples

For five lines use representatives (doubled lines, missing line)
\[
 ((0,5),1),\quad ((5,1),0),\quad ((5,1),3),\quad ((5,1),2).
\]
For the last two the interchange of $\tau=0,1$ fixes $3$ and interchanges $2,4$. For six lines use $(0,5)$ and $(5,1)$. Each five-line representative has $5\binom52^2=500$ label lists. The cubic rank increment over the fifteen quartic columns through eight is fourteen in all cases. Thus all seven $\delta$ vanish. For each of three possible placements of the undoubled pair, allow $\sum B_s$ and all second differences of the two triple functions $f$. This includes the weighted triple sums by the vanishing constant and linear moments and the cost bound at ten. All 6000 tests miss $T$.

Each six-line representative has $25\binom52^2=2500$ lists. In each, 2400 have cubic rank increment sixteen and fail the $\sum B_s$ test at ten. The remaining 100 have increment fourteen. Testing $\sum H_s$ leaves zero lists for $(5,1)$ and 88 for $(0,5)$. For the latter the projective reduction uses only $r=1$. Enumerate the 25 cubic solutions and apply the telescoping test through ten and eleven. The numbers of survivors at these two cutoffs are $(0,0)$ on 48 lists, $(4,0)$ on 16 and $(5,1)$ on 24. Only $\delta=0$ survives. For each of these 24 lists the degree-nine system on $V$ has nullity three. None of the 125 possibilities in any list solves the displayed degree-ten equation summed over the pairs, even allowing all cubic centers independently.

## A sextuple split into three pairs

Represent the tripled line by $0$ or $5$. Call the list of quadratic labels on the five other lines the stem. There are $5^3=125$ stems after conjugation. Allow
\[
 R=Z+\sum_{s\text{ on tripled line}} H_s+
       \sum_{s\text{ on stem}} C_s
\]
using all five possible labels on the tripled line. At ten $T$ never belongs to $R$. For each of the 124 nonzero stems, the ten stem cubic columns are independent modulo $R$ and the stem quartic columns through eight. The fifteen stem quartic columns are independent modulo $R$ through nine. Thus the stem pairs agree through degree four, forcing the impossible membership in $R$. For the zero stem with tripled line 5, use $\sum H_s$ on the actual eight occupied slots. All ten choices fail at ten.

The zero stem with tripled line 0 needs no projective reduction. Test all ten horizontal label triples by enumerating the degree-eight cubic kernel and applying the telescoping test. The survivor counts at ten and eleven are $(25,1)$ for four triples, $(5,1)$ for four and $(125,5)$ for two. Besides the zero vector, the only cubic differences left have horizontal labels $0,b,-b$ with $b=1,2$ and
\[
 (\delta_0,\delta_b,\delta_{-b})=(j,2j,2j)e_1,\qquad j\ne0.
\]
Every stem pair has $\delta=0$. Its quartic difference system modulo $R$ through nine has rank twelve on fifteen variables, with kernel given by a single common $V=E$ on the five pairs. For each of the 125 possibilities test $T-\sum L_s E$ in $R+\sum M_s(\cdot,E)$ through ten, summing over the stem. Only $E=h e_1$ with $h\ne0$ remains, with $e_1$ here in the quartic coordinates. When all cubic differences vanish the degree-nine system on all eight quartic differences has nullity six. Fixing $E$ leaves $5^3$ possibilities per label triple and $h$. No choice passes the degree-ten mixed test, even freeing all eight cubic centers.

### Nonzero horizontal differences

Use the cubic substitutions of Section 2 of *Fifteen fifth powers do not suffice* to zero the centers of the first two stem pairs. These substitutions preserve $T$ through eleven and each $\delta$. The preceding necessary conditions apply in these new coordinates. Write $f=f_0+A+Q$ through ten, with homogeneous parts of degrees zero, one and two in $u$. Let $Q^\circ$ denote polarization without division, $Q^\circ(t,\delta)=Q(t+\delta)-Q(t)-Q(\delta)$. The contribution of a pair modulo $C_s$ through ten equals
\[
 A\delta+Q^\circ(t,\delta)+L_s V+
 M_s(t,V)+M_s(\delta,m).
\]
Free the horizontal mixed columns of $M_s$. On the stem the first two centers vanish and the remaining mixed terms take the form $M_s(h t,e_1)$. Solve linearly for 24 quartic differences, six horizontal cubic center coordinates and six scaled stem center coordinates $h t$. At each of the eight choices $(b,j)$ this leaves a four-dimensional affine space. Enumerate its 625 points, require the prescribed stem shape with $h\ne0$, and restore $M_s(t,V)$ on the horizontal pairs, still allowing $M_s(\delta,m)$. Exactly 100 points survive per choice.

### The final degree

At eleven the pure quartic terms are $L_s V+\frac12 P_s(V,V)$ for a symmetric polarization $P_s$, using $V$ here as a single input. Their weighted pair difference is $L_s V+P_s(m,V)$. The dependence on a fifth-degree label $w$ has the form $G_s(u)w$ with $G_s$ affine. Quotient by $Z$, both conjugation columns and all changes after the fifth-degree labels. Subtract the fixed pair contributions
\[
 f(t+\delta/2)-f(t-\delta/2)+L_sV+M_s(t,V)
\]
from $T$ in this quotient. Here $f$ includes the cubic homogeneous term in $u$ and $L_s,M_s$ are taken through eleven. Allow the following columns for each pair.

- The three coefficients in $m$ of $P_s(m,V)+M_s(\delta,m)$, keeping the same $m$ in both terms.
- The eight columns of $G_s(t)$ and, if $\delta\ne0$, the eight columns of its linear part in direction $e_1$.
- For $\delta\ne0$ the difference between the two possible pure cubic-label contributions $k(f(t+\delta/(2k))-f(t-\delta/(2k)))$ for $k=1,2$. Negating $k$ gives the same expression.

All true choices lie in this span after subtraction. For each of the 800 surviving points the span has rank 72 in the quotient and the residual raises it to 73. This proves the claim.
