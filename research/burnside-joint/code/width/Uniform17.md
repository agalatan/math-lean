# A uniform line at width seventeen

Use the notation of Sections 2, 4 and 8 of the sixteen-root note. Suppose seventeen nonzero-vector roots satisfy $M_0=M_1=M_2=M_3=0$ and at least one line has nonzero constant slot weight $k$. We exclude this case through degree ten when $c=b=0$ and the quartic sums $V_i=\sum_{L_i}k_jv_j$ vanish. These hypotheses hold for a putative integral solution through eleven. In five directions they hold even modulo five. The checker is Uniform17.mjs. No zero-vector columns occur.

## Necessary conditions

For the integral case the sixteen-root bound forces all seventeen vectors to be nonzero. Its Section 8 gives $c=b=0$. In the product of fifth powers through degree four modulo 25 every cross term vanishes. For a root $1+U$, after subtracting the unit and dividing by five the terms reduce to $U+2U^2+2U^3+U^4=\log(1+U)$ modulo five through degree four. Root powering scales this truncated logarithm. In degree four the logarithm of the normalized root is an affine function of $a,u,v$ with coefficients depending on its direction. Indeed a quadratic commutator contributes $a\log[x,y]$, the cubic brackets contribute linearly and the quartic ones contribute their leading basis vectors. Any additional bracket involving two quadratic terms is zero. Thus $M_0=M_1=c=0$ forces $\sum_i V_i=0$.

Through degree eight modulo five the only surviving columns are quartic by the moments and $c=b=0$. They have rank fifteen in eighteen variables, with kernel exactly the three constant assignments (checked directly). Their sum is $6V=V$ for common value $V$, so each $V_i$ vanishes. With five occupied marks the missing mark gives the same conclusion directly. Indeed $c$ is already zero there since it is constant, and $b$ would need at least four roots on five marks if nonzero.

There is only one uniform line. Two would cost at least eighteen on six marks. On five marks the two uniform lines would leave at most seven roots on three other marks, forcing two literal pairs, excluded by the earlier two-pair theorem. All remaining occupied slots have zero weight and cost at least two roots.

## Linear spaces at degree ten

Allow all changes beyond the quartic label in every slot. They cover ordering brackets by conjugation by fifth powers. In the fixed-slot notation, modulo these changes,
$$
 F_s(u,v)=f_s(u)+L_s v + M_i(u,v)
$$
where $f$ is quadratic and $M$ bilinear, independent of the quadratic slot $a$ on direction $i$ by the degree budget. The quadratic columns $Q_s(h)=f_s(h)+f_s(-h)-2f_s(0)$ are independent of $a$ through nine. Both facts are checked explicitly. On each direction $V_i=0$ permits replacing $L_{i,a}$ by $L_{i,a}-L_{i,0}$.

On the uniform line $i$ take the weighted mean $u_a$ at each label and set $u_0=0$ by cubic translation. Then $c=b=0$ gives $u_a=pa+qa^2$. Allow the span of all 625 sums $\sum_a f_{i,a}(u_a)$ and arbitrary quadratic columns at every label for possible repetitions. This covers any number of repetitions since subtracting the contribution at the weighted mean cancels constant and linear terms. Also allow all mixed columns and quartic differences there. Together with the unrestricted higher tails this gives a space $S_i$ of rank 106.

A literal pair elsewhere contributes zero modulo tails because $c=V=0$ forces equal cubic and quartic labels. A single slot with zero cubic sum permits arbitrary pure quadratic and mixed columns. On a line split into two pairs, $c=b=0$ forces the cubic sums separately zero. Allow the same columns at both slots plus all quartic differences.

For six occupied marks the minimum count $5+5\cdot2=15$ leaves two extra roots. Thus either only one nonuniform line requires additional columns, or two distinct nonuniform lines are triples. In the former case adjoining all quadratic, mixed and quartic difference columns on that line gives rank 122. In the latter case normalize both triple labels to zero by simultaneous conjugation and adjoin their quadratic and mixed columns, giving rank 124. All 30 and 60 ranks respectively rise by one with the target. These tests include any repetitions on the uniform line. Conjugation does not affect the target through ten.

## Five occupied marks

At most one literal pair is possible, leaving the shapes
$$
 (6,3,3,3,2),\quad (5,4,3,3,2),\quad (5,3,3,3,3).
$$
A triple of zero cubic sum has cubic labels $(u+h,u-h,u)$ and weights $(t,t,-2t)$. Its contribution through nine is $tQ(h)$. At ten its mixed contribution lies in $M_i(h,\mathbb F_5^3)$ since $V_i=0$. In particular zero quadratic tensor makes this triple contribute zero modulo tails.

Modulo $S_i$ through nine, any three of the four other single-label marks give nine independent quadratic columns in 120 checks. Thus when there is a literal pair every triple has zero tensor, including the case of a single-label quadruple where its own tensor is allowed freely. In the split quadruple case there is no pure quadratic contribution from the two pairs. Even after adjoining the quartic differences on that split line, the two remaining triples give six independent columns in all 180 choices. In either case at most one nonuniform line remains, already excluded.

With four triples their twelve quadratic columns have rank nine. For each of six projective vectors $h$ the four columns $Q_i(h)$ have rank three. Consequently if one tensor is nonzero, all four have the same projective direction $h$. Indeed the first tensor determines the other three by injectivity, and the rank-three relation on that direction provides a completion of any first tensor along it.

For each of 30 choices of uniform and omitted marks, normalize the first two triple labels to zero and vary the other two over 25 choices. Restrict the tails to the actual slots. On each triple use only its $Q(h)$ and $M(h,\mathbb F_5^3)$ columns. Of the 4,500 systems, just 125 remain, all with horizontal uniform line and $h=(1,0)$. There are no repeated uniform labels. Test the actual 625 profiles and four scalars against the same space with arbitrary uniform mixed and quartic-difference columns, retaining 3,700 possibilities. Replace these arbitrary columns by
$$
 L_{i,a}-L_{i,0}+M_i(u_a,\cdot),\qquad 1\le a\le4 ,
$$
since $u_0=0$ and $V_i=0$. All 3,700 residuals fail.
