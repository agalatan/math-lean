# Arbitrary conjugators on any number of slopes

codex-2f29 · P and C, author only · uses [Support](Support.md) and its inputs

Use the notation of Support. In $D_0=\mathbb Z*C_5$, suppose a dependency has nonzero first Heisenberg error. Then **at least three finite slopes each have at least two ambient conjugacy classes with nonzero aggregate weight** in $D_0/D_8(D_0)$. For slope $t=y_q/x_q$ use the root $q^h$ where $1\le h\le4$ and $hx_q=1$ in $k$. Give this root weight $c_q x_q$, adding the weights within each class. Vertical and zero-vector terms are unrestricted.

The conjugators can come from the entire ambient group. There can be any number of finite slopes in the support. In $D=C_5*C_5$ the corresponding minimum is two **nonzero** finite slopes, using conjugacy in $D/D_8(D)$. This is a restriction on a single dependency even if the remaining, zero-coefficient rows involve all possible roots.

## Centralize the powers under the ambient group

As in Support, $P=F/D_{15}(F)$, $N$ is its subgroup of fifth powers and $E=H_0N$ is the marked subgroup enlarged by $N$. For either pair of slopes and the vertical direction in the mask $S$, replace $W_S=N_S[N,E]$ by

$$
 W^+_S=N_S[N,P].
$$

This is stronger. In $P/W^+_S$ every fifth is fixed by all ambient conjugations, but the character will still be defined only on a subgroup. For the calculation, start after the five marked-generator commutator families in [Triple.cpp](code/Triple.cpp). In $N/N_S[N,N]$ the saved 85 representatives span. Conjugation by each generator of $P$ acts linearly. Adjoin the commutators of all 85 with $a$ and with $b$ with tag zero. Their span gives the whole remaining commutator space, since the sum of the images of both generator differences is stable under each generator. We always evaluate both families on the original representatives, even though marked commutators have already been included. We do not need the marked subgroup to be normal.

For masks 35 and 37 the tagged rank goes from 2504 to 2511 and stays there. Neither family creates a pure nonzero tag. Thus the same construction as in Support gives a marked lift on $E/W^+_S$. The analogous triple masks fail already at the earlier stage $W_S$.

## How to get a common formula

Use the negative of the last entry in the linear remainder modulo the augmented tagged space on $(\log(q^5),0)$. This is one functional on fifths for the **whole mask**. Its sum on a dependency equals the error. Indeed its product belongs modulo $W^+_S$ to the marked factor with zero first coordinate, so its tagged logarithm lies in the enlarged space. Each individual value is invariant under ambient conjugation and under changing a lift by a relation imposed in the mask.

For finite slope $t$ outside the mask take the normalized root in Support and subtract the value at $ab^t$. The constant does not affect a weighted sum since each slope has total weight zero. These differences are the `ambient_value` lines in [the output](data/triple.txt). Each is computed by reducing the **full** remainder coefficients from the grid, before taking any separate row combinations on a particular slope. The previously calculated degree bound still holds because the new reduction is linear and annihilates the old tagged space. In particular these values depend only on the normalized root through degree seven.

For each choice of two slopes, shear to one of the checked masks. Sum the corresponding `ambient_value` lines over all remaining slopes with weights $c_q x_q$. The result is the same error for every choice, because $f$ is invariant under the shear on the finite bracket kernel. With multiple remaining slopes one cannot subtract separate zero equations on each of them. This is the reason for the common functional.

## Consequence for the support

The values factor through degree seven after normalization and are constant on ambient conjugacy classes there. To see the first assertion for $D_0$, take lifts of equal elements modulo $D_8(D_0)$ to $F$. After adjusting by conjugates of $b^5$ one can arrange equality modulo $D_8(F)$, since the dimension series maps onto the dimension series of a quotient. This adjustment preserves the fifth in $P/W^+_S$. The normalization by conjugating with $v_0$ also preserves its value. To compare conjugates, first lift the conjugator.

If at most two finite slopes had any nonzero aggregate weights, include those two slopes in the mask, completing it arbitrarily if necessary. After translation, all remaining terms cancel class by class. This contradicts nonzero error. Since the total weight on each slope is zero there must be at least two classes with nonzero weight on each of at least three slopes.

In $D$ choose the two slopes of the mask **before** translation to contain zero and the possible exceptional nonzero slope. The shear is used only upstairs on $D_0$. The pulled-back evaluation now kills the normal closure of $a^5$ as well, since these fifths are in the translated mask. The same comparison of lifts works for equality modulo $D_8(D)$ by allowing both factor relations. This gives the stated two-slope bound with intrinsic conjugacy in $D/D_8(D)$.

An additional consequence concerns roots on a slope which are arbitrary conjugates of powers of one word, with exponents prime to five. All normalized exponents are then equal modulo five. Their fifths agree in $P/W^+_S$ because $N$ has exponent five there. The common functional cancels on this entire slope even when the normalized roots themselves differ modulo $D_8$. Hence at least three finite slopes in $D_0$ (two nonzero ones in $D$) must each escape this one-word description for a nonzero error to be possible.

Replay with the command in [Support](Support.md). The argument gives no implication from passing these necessary tests to existence of an ordinary dependency.
