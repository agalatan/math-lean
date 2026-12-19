-- codex-2f29. A locally nilpotent set of generators of a two-sided ideal.
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Ideal.Operations

namespace Burnside5.Burnside.Mixed
open scoped Pointwise

variable {R : Type*} [Ring R]

/-- Every finite collection of letters has a length at which all its products vanish. -/
def LocallyNil (S : Set R) : Prop :=
  ∀ F : Set R, F.Finite → F ⊆ S → ∃ n : ℕ, F ^ n ⊆ ({0} : Set R)

private theorem span_pow (F : Set R) [(Ideal.span F).IsTwoSided] (n : ℕ) :
    (Ideal.span F)^n = Ideal.span (F^n) := by
  induction n with
  | zero => simp [Submodule.pow_zero]
  | succ n ih => rw [Ideal.IsTwoSided.pow_succ, ih, Ideal.span_mul_span, pow_succ']

/-- If I is generated as a left ideal by a locally nilpotent set and is
finitely generated as a left ideal, then I is nilpotent. Right stability
of I is needed, but no finite subset of letters has to be conjugation-stable. -/
theorem nilpotence {I : Ideal R} [I.IsTwoSided] {S : Set R} (gen : I = Ideal.span S)
    (fg : I.FG) (loc : LocallyNil S) : ∃ n : ℕ, I^n = ⊥ := by
  have hfg : (Ideal.span S).FG := gen ▸ fg
  obtain ⟨F,hF,h⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp hfg
  have eq : I = Ideal.span (F : Set R) := gen.trans h
  obtain ⟨n,hn⟩ := loc F F.finite_toSet hF
  have : (Ideal.span (F : Set R)).IsTwoSided := eq ▸ inferInstanceAs I.IsTwoSided
  refine ⟨n,?_⟩
  rw [eq, span_pow]
  exact bot_unique (Ideal.span_le.mpr fun _ hx => Ideal.mem_bot.mpr (hn hx))

/-- Idempotence holds, for example, for the augmentation ideal of a perfect
group, and is preserved on passing to any quotient algebra. -/
theorem vanish {I : Ideal R} [I.IsTwoSided] {S : Set R} (gen : I = Ideal.span S)
    (fg : I.FG) (loc : LocallyNil S) (idem : I * I = I) : I = ⊥ := by
  obtain ⟨n,hn⟩ := nilpotence gen fg loc
  have eq (m : ℕ) : I^(m+1) = I := by
    induction m with
    | zero => exact Submodule.pow_one _
    | succ m ih => rw [Ideal.IsTwoSided.pow_succ, ih, idem]
  rw [← eq n, Ideal.IsTwoSided.pow_succ, hn]
  exact bot_unique Ideal.mul_le_right

#print axioms nilpotence
#print axioms vanish
end Burnside5.Burnside.Mixed
