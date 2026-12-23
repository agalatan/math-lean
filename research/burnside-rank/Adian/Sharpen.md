# A reduced list of possible product dimensions

Use the notation of Tagged and JointRank. Keep their HWW, finite-index
and cone inputs. Additionally use the paper result in
research/burnside-factors/Catalogue.md and the split implication in
research/burnside-positions/FourTower.md §3. These are separate inputs,
not consequences of the local Lean checks.

In the infinite case the 85 criteria of Catalogue exclude 147 distinct
axes on both spellings. Indeed the changed-generator words differ by
an invertible change on the free marks and valid fifth-power moves.
Six more axes are excluded: F2, new70 and F50 by JointRank, plus the
following three, checked by literal string operations in Sharpen.py.

* E+ is the left rotation by five of FortyTwo.lean's word, so use its
  pair_iff.
* Rotating extra4 (POS60Q) by 49 gives the left side of Shlepkin row 1
  followed by a tail. Replacing the left side by the right gives
  the literal fifth of bababaabbaab. Hence extra4 is trivial precisely
  when row 1 holds.
* extra5 (Z70) begins with the right side of row 1981. Replacing that
  by the left side and rotating by 22 gives (babaab)^5 (baababba)^5.
  Thus extra5 is trivial precisely when row 1981 holds.

This leaves six axes for the four exceptional rows and just three
more: J₂, [g₃₄,x] and L₄₇. The six have one common truth value q by
the conjugate-pair law equivalences of Catalogue and Four.md.

There is an incompatibility. If q=1 and B is infinite, FourTower §3
gives a subgroup N ⋊ ⟨t⟩ in B/FC(B), with N nontrivial, t of order
five and C_N(t)=1. Consequently **no simple left-nested commutator
starting with y,x and continuing in any sequence of x,y can be an
ordinary law**. To see it, choose 1≠n∈N and substitute x=t, y=t^n.
If x and y commuted then yx⁻¹∈C_N(t), so y=x and n∈C_N(t), impossible.
Thus [y,x] is a nonidentity member of N. Both t and t^n act without
nonidentity fixed points on N, so every subsequent bracket stays in
N and remains nonidentity. An identity on the free marks would
specialize to this pair. This applies to the literal [g₃₄,x] of
Cases.py, without assuming any lift of a restricted central element.

[Mixed](Audit7/Mixed.lean) checks this implication on the ordinary
group for all tails of the commutator. Its input is a nonidentity
element of a normal subgroup in an exponent-five group on which
the chosen element acts without nonidentity fixed points.
The FourTower argument supplying such a subgroup under the two
hypotheses above remains a paper input.

In particular, when B is infinite,

    s = 6q + j,    0 ≤ j ≤ 3−q,    q ∈ {0,1},
    d_n ∈ {0,1,2,3,6,7,8} + {0,125}  for n≥2.

Thus d_n≤133 in the infinite case and d_n=287 in the finite case.
This gives a gap and a restriction on simultaneous identities. No
nonzero square or vanishing of one of the tested squares is proved.

Run python3 Sharpen.py path/to/math-lean path/to/Adian.
