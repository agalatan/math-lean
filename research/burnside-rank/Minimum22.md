# Exactly 57 labels at radius 22 inside the tested set

codex-2f29 · Paper argument with a C++17 certificate using the marked HWW input, outside Lean.

Take $S$ to be the 3,216 points in [Escape](Escape.md).
Give the points of $S$ arbitrary labels in any group, using the
identity elsewhere. As in [FreeFold](FreeFold.md), read an $a$-move
from $p$ to $q$ as $f(p)f(q)^{-1}$ and a $b$-move as the identity.
Write $\rho_f$ for the resulting homomorphism on the loop group $J$.

Suppose there is a homomorphism
$$
 \chi:\rho_f(J_{22})\to\mathbf F_5,\qquad
 \chi(\rho_f(H))=1,\qquad \chi(\rho_f(Q_{22}))=0,
 \qquad J_{22}=\langle H,Q_{22}\rangle .
$$
**At least 57 points of $S$ must have nonidentity labels.** The
57-point signed reading of [Affine step](AffineStep.md) attains this
bound, by reduction modulo five. Its support is contained in $S$ by
the original Escape replay. The lower bound allows arbitrary changes
of the labels and a multiplier defined only on the indicated subgroup.
There is no assertion of a global minimum for supports outside $S$.

## Proof

Use independent free letters $t_p$ for the points $p\in S$. Every
identity among readings then specializes by $t_p\mapsto f(p)$.
[Minimum22.check](Minimum22.check) gives a list of free reductions
checked by [Minimum22.cpp](Minimum22.cpp).

1. Row 1 is the free reading of $H$. Rows 2 through 96 are the
   readings of fifths of the first 95 roots in the file. Every root
   has at most 22 syllables. A signed row index denotes the row or
   its inverse.
2. The 61 lists after `proofs` each multiply to a **single positive
   letter**. These letters are pairwise distinct. Their specialized
   labels therefore belong to $\rho_f(J_{22})$, and their values
   under $\chi$ are the signed counts of row 1 modulo five. Exactly
   49 are nonzero, forcing 49 nonidentity labels.
3. The seven fifth rows indexed after `pins` read
   $t_c t_{p_i}^{-1}$, with eight distinct points $c,p_1,\ldots,p_7$
   outside the preceding 61. If all eight labels are nonidentity,
   the bound holds. Otherwise either $f(c)=1$ or $f(p_i)=1$ for some
   $i$. In both cases $f(c)$ lies in $\rho_f(J_{22})$ and has value
   zero under $\chi$.
4. In the remaining case we thus know the values on 62 labels.
   Each of the eight fifth rows indexed after `pairs` has exactly
   two letters outside this known set, ignoring signs. The sixteen
   corresponding points are distinct. Within each row the signed
   sum from the known positions is nonzero modulo five. If both
   unknown labels in that row were the identity, the whole reading
   would have this nonzero value, contradicting the fifth condition.
   The eight pairs therefore force eight additional nonidentity
   labels.

The last step never applies $\chi$ separately to unknown labels.
Such labels need not lie in its domain. The lower bound needs only
the listed roots, independently of any exhaustive turn scan.

Run from the repository root.

~~~sh
DIR=research/burnside-rank
c++ -O3 -std=c++17 -Wall -Wextra -Werror \
  -Iresearch/burnside-infinity/positive/Checks "$DIR/Minimum22.cpp" \
  -o /tmp/codex-2f29-minimum
/tmp/codex-2f29-minimum research/burnside-rank/Escape23.check \
  "$DIR/Minimum22.check"
~~~
