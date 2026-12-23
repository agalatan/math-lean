# Six fifths that force a change of support at 23

Paper argument and [direct check](Escape.cpp) using the original
34-coordinate HWW collector. The computation here is independent of
the completeness of the radius-22 search.

The extension from 20 to 22 in [Affine step](AffineStep.md) changes
the weights assigned to point incidences over the restricted group
$R$. Can one keep this method for one more step by changing the signs
or using more general coefficients?

Let $S$ consist of the 101 point specifications in
[the certificate](Escape23.check) after the first six lines, closed
under independent nonzero powers of the two marks and interchange.
Use [Fleet §4](Fleet.md) to decode a specification. These are points
tested for repairs at 23, including the complete support through 22.
The resulting set has size 3216 and includes all 912 points of the
simultaneous retraction. No optimality or exhaustion of possible
corrections is claimed.

Give every point of $S$ its **own** generator of a free group, and
every other point the identity label. Denote the label at $v$ by
$F(v)$. Read an $a$-move $v\to w$ as $F(v)F(w)^{-1}$ and a $b$-move
as the identity. Multiplying in order defines a homomorphism
$\rho:J\to F(S)$ because consecutive moves of a single color telescope
and elements of $J$ give loops. Every point labeling supported in
$S$, in any group, factors through this one by substitution.

Let $w_1,\ldots,w_6$ be the first six lines in order. With
$P=w_1^5\cdots w_6^5$ one obtains
$$
      \rho(P)=\rho(H)=F(g),\qquad \ell_D(P)=479,\quad \ell_D(H)=52.
$$
The equality holds after taking the reading. The two words are
distinct in $D$. There is no conclusion that $H\in Q_{23}$.

There is also a small explicit set on which every repair must act.
Take $E$ to be the points **outside** $S$ at either end of any
$a$-move of the reduced paths of $H$ and $P$. The checker counts
442 points. For a labeling on all of $R$ equal to the identity on
$E$, the two readings are unchanged from the restriction to $S$.
Thus **any** such point labeling that kills $Q_{23}$ and detects
$H$ must be nonidentity somewhere on $E$. This conclusion applies
to a multiplier with values modulo five. An action defined only
on the changing subgroup need not come from such a labeling.

Run from the repository root with assertions enabled.

~~~sh
DIR=research/burnside-rank
c++ -O3 -std=c++17 -Wall -Wextra -Werror \
  -Iresearch/burnside-infinity/positive/Checks "$DIR/Escape.cpp" -o /tmp/codex-2f29-escape
/tmp/codex-2f29-escape "$DIR/Escape23.check" "$DIR/Turns22.check"
~~~
