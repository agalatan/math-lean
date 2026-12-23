# Two shear positions and two midpoint cuts

codex-2f29, with auditlift, deeptm and shcheck. Use the notation of [the main note](README.md). In this file all partner arguments occur in $B$ and all free-product arguments occur in $D$.

## 1. Two obstructions in the ordinary group

Suppose $B$ infinite. Write $K=\langle c,e\rangle$ and $U=F(H)$ for the subgroup of elements generating a finite subgroup with $H$. Here $a=ct$ and $b=t^3$ in $B$, so $c,t$ are free marks there. The shear $\theta(c)=c,\ \theta(t)=ct$ fixes $K$ pointwise. It fixes $H$ because $X=ce,\ Y=ec$. Simultaneous inversion $s$ of $a,b$ sends $c$ to $e^{-1}$ and $t$ to $t^{-1}$. It also fixes $H$ by the midpoint identities in `FiveRows.lean`. Both automorphisms preserve $U$.

We use the following inputs.

* [Adjacent ascent](../../burnside-5/Burnside5/Core/Single.lean#L35) says that $\langle z,z^r\rangle$ is finite exactly when $\langle z,r\rangle$ is finite.
* [Matching](../Matching.md#L75) gives $H\notin\mathrm{FC}(B)$ in this case.
* [Mixed partners](../../burnside-factors/MixedPartners.md#L70) gives the following rule. If killing $w$ leaves a finite quotient, and $w\in U$, then $\{r:w^r\in U\}$ is a proper subgroup. In particular it cannot contain $c$ or $c^{-1}$ together with $t^2$.

Put
$$
 u=c^{-1}dcd^{-1},\qquad v=cd^{-1}c^{-1}d.
$$
Killing either makes $c,d$ commute. Since $d=c^{t^{-1}}$, adjacent ascent then makes the quotient finite. For either $w=u,v$ direct substitution gives
$$
     \theta(w)=cwc^{-1},\qquad s(w)=(w^{t^2})^{-1}.
$$
Thus $w\in U$ would put $w^{c^{-1}}$ and $w^{t^2}$ in $U$, which is excluded. We have $u,v\notin U$.

**Shear pair.** In $B$, $\theta(g_i)=g_{i+1}$ and $g_0=cd=g$. Moreover
$$
    g_2g_{-2}^{-1}=c^{-1}uc,\qquad \theta(c^{-1}uc)=u .
$$
If the pair $H^{g_2},H^{g_{-2}}$ were finite, conjugating by $g_{-2}^{-1}$ and using adjacent ascent would put the difference in $U$, impossible. The other direction is immediate for finite $B$. The same proof works for all distinct indices modulo five. Indeed $g_i g_j^{-1}\in U$ is an equivalence relation on indices preserved by the cyclic shift. Any identification of distinct indices in this prime cycle forces them all equivalent.

**Midpoint exclusions.** We need
$$
     y=H^g\notin K,\qquad H^{g^{-1}}=g x g^{-1}\notin K.
$$
If $H^g$ were fixed by $\theta$, the same conjugate would result from $\theta^{-1}(g)=dc$. This puts $(dc)g^{-1}=\theta(u)$ in $U$. If $H^{g^{-1}}$ were fixed, comparison instead puts $\theta(g^{-1})g=\theta(g)^{-1}g=v$ in $U$. Neither is possible. The Lean file `Shear.lean` checks the shear-pair and midpoint implications under the displayed partner hypotheses.

## 2. Reduced visits of the original based powers

The two points $P_x=\pi(A)$ and $P_y=\pi(g^{-1}A)$ occur once apiece across the reduced paths for $x,y$ in the incidence graph. They occur at syllable cuts 26 in $x$ and 27 in $y$, respectively. Make them private basis incidences as in the main note, so $x,y$ are part of a basis for $J$.

For a visit to a point, take the value of the preceding path in $B$. The following check is unconditional, even if $B$ is finite.

| Point | Roots up to inversion | Reduced visits | Normalized spellings exhibited | Membership of visiting values |
|---|---:|---:|---:|---|
| $P_x$ | 1,004 | 1,096 | 11 | In $K$ except possibly one value $E$ occurring twice |
| $P_y$ | 177 | 177 | 8 | In $g^{-1}K$ |

The input roots come from the exhaustive turn test through 23. At each visit to a reduced fifth, the prefix and inverse suffix have the same ordinary value. For the second point left-multiply each by $g$. For even period $p$ and a periodic interval of length $5p/2-1$, replace the interval by the inverse of the unused suffix of the five copies of its first period. This preserves the ordinary value. Keep only changes nonincreasing in syllable length and strictly improving the pair of length and lexicographic value. Take the smaller answer for the two spellings. `Cuts.py` explicitly checks each claimed expression in $X,Y$ by multiplying it out in $D$. There is no uniqueness or confluence assumption. The exceptional spelling is printed by `bash Replay.sh`. It need not actually lie outside $K$.

These containments apply to reduced paths for all $q\in Q_{23}$. Inverting a path retraces it with the same ordinary visiting values because the fifth closes in $B$. Concatenating the paths has the same property. Free-product reduction deletes points or identifies visits with equal ordinary values. It cannot introduce a new visiting value.

## 3. Depth two suffices, conditionally, for the literal pair

In a freely reduced $J$-basis word, the designated incidence of each $x^{\pm1},y^{\pm1}$ survives passage to the reduced path. Indeed the first cancellation of designated incidences would require consecutive special letters of the same type with opposite signs, with only old basis letters between them. The common tail and its inverse strip off, so the intervening old word must represent 1. This contradicts reducedness. Thus the cut at a surviving special letter has the value of the entire preceding product times $A$ for $x$, $C$ for $x^{-1}$, $g^{-1}A$ for $y$, or $g^{-1}C$ for $y^{-1}$. It suffices that the designated incidence survives, including when it is on the terminal letter. Reduction of a path before the incidence preserves its endpoint in $D$.

Assume $B$ infinite. In reduced $Q_{23}$ spellings the same-sign prefix $x^\epsilon y^\epsilon$, $\epsilon=\pm1$, is impossible. The second cut would force $g x^\epsilon g^{-1}\in K$, excluded in §1. The prefix $y^\epsilon x^\epsilon x^\epsilon$ is impossible too. At the two $x$-cuts the visits are distinct since $x\ne1$, and both are outside $K$ since $y\notin K$, contradicting §2. Finally the two prefixes $yx$ and $y^{-1}x^{-1}$ cannot both occur, even on different words. They would give
$$
                 yA=E=y^{-1}C=y^{-1}x^{-1}A,
$$
so $y^2=x^{-1}$, contradicting infinitude of the original pair by Matching.

Now expand the depth-two arms $xyyx,yxxy$ and their inverses. At a join $Z_1 q Z_2$, a $Q_{23}$ word or its inverse can absorb at most one letter from an outward $x$-arm and at most two from an outward $y$-arm. Only one sign of the latter can lose two. If $q$ disappears, any further overlap requires the two outward arms $Z_1^{-1},Z_2$ to have the same sign. The two absorbed prefixes must have the same ordinary value because $q$ vanishes in $B$. For a fixed sign their possibilities are
$$
             1,\quad x^\epsilon,\quad y^\epsilon,\quad y^\epsilon x^\epsilon .
$$
All have distinct values, since an equality would make the original pair cyclic. Hence the prefixes are identical and $q=1$ already in $J$. A remaining match forces identical outward arms, a forbidden inverse pair in a reduced input. This also handles empty joins.

The two ends of any one arm are compared with opposite signs. Thus a four-letter arm loses at most three letters in total, including at the outside boundaries. These local reductions are disjoint and every arm retains a letter. This proves injectivity for $d=2$, hence all $d\ge2$ by immersion. The use of ordinary infinitude in §1 is essential to this deduction.
