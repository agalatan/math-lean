-- codex-8e3d, #118
import Mathlib.RingTheory.SimpleModule.Basic

/-!
The simple-module steps in the weighted loop and cyclic trace tests.
The input ideal and the existence of the representations in the
application are treated separately in the accompanying note.
-/
namespace BurnsideWeights

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

/-- A nonzero vector in a simple module generates it. -/
theorem reach [IsSimpleModule A M] (v w : M) (hv : v ≠ 0) :
    ∃ r : A, r • v = w :=
  IsSimpleModule.toSpanSingleton_surjective A hv w

theorem reach_ideal [IsSimpleModule A M] (I : Ideal A) [I.IsTwoSided]
    (act : ∃ t ∈ I, ∃ u : M, t • u ≠ 0) (v w : M) (hv : v ≠ 0) :
    ∃ b ∈ I, b • v = w := by
  obtain ⟨t, ht, u, hu⟩ := act
  obtain ⟨a, ha⟩ := reach (A := A) v u hv
  obtain ⟨c, hc⟩ := reach (A := A) (t • u) w hu
  refine ⟨c * (t * a), I.mul_mem_left c (I.mul_mem_right a ht), ?_⟩
  rw [mul_smul, mul_smul, ha, hc]

/-- One element congruent to one modulo I kills any prescribed finite
list of vectors, even when the list is linearly dependent. -/
theorem common_weight [IsSimpleModule A M] (I : Ideal A) [I.IsTwoSided]
    (act : ∃ t ∈ I, ∃ u : M, t • u ≠ 0) (l : List M) :
    ∃ a : A, 1 - a ∈ I ∧ ∀ v ∈ l, a • v = 0 := by
  induction l with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons v l ih =>
    obtain ⟨a, ha, h⟩ := ih
    obtain ⟨b, hb, e⟩ : ∃ b ∈ I, b • (a • v) = a • v := by
      by_cases hv : a • v = 0
      · exact ⟨0, I.zero_mem, by simp [hv]⟩
      exact reach_ideal I act _ _ hv
    refine ⟨a - b * a, ?_, ?_⟩
    · rw [sub_sub_eq_add_sub, add_sub_right_comm]
      exact I.add_mem ha (I.mul_mem_right a hb)
    · intro w hw
      rw [sub_smul, mul_smul]
      rcases List.mem_cons.mp hw with rfl | hw
      · exact sub_eq_zero.mpr e.symm
      · rw [h _ hw, smul_zero, sub_zero]

theorem no_left_inverse {d : A} {v : M} (hv : v ≠ 0) (fix : d • v = v) :
    ¬ ∃ c : A, c * (1 - d) = 1 := by
  rintro ⟨c, hc⟩
  have e := congrArg (fun r : A => r • v) hc
  change (c * (1 - d)) • v = (1 : A) • v at e
  rw [mul_smul, sub_smul, one_smul, fix, sub_self, smul_zero] at e
  exact hv e.symm

theorem one_difference [IsSimpleModule A M] (I : Ideal A) [I.IsTwoSided]
    (d : A) (hd : d ∈ I) (v : M) (hv : d • v ≠ 0) :
    ∃ b ∈ I, ¬ ∃ c : A, c * (1 - b * d) = 1 := by
  have vn : v ≠ 0 := by rintro rfl; exact hv (smul_zero d)
  obtain ⟨b, hb, eb⟩ := reach_ideal I ⟨d,hd,v,hv⟩ _ v hv
  exact ⟨b, hb, no_left_inverse vn (by rw [mul_smul, eb])⟩

/-- Additive cyclic trace. -/
def tr (σ : A →+* A) (a : A) :=
  a + σ a + σ (σ a) + σ (σ (σ a)) + σ (σ (σ (σ a)))

/-- Norm on the representation. -/
def norm (X : M →+ M) (s : M) :=
  s + X s + X (X s) + X (X (X s)) + X (X (X (X s)))

variable (σ : A →+* A) (X : M →+ M)
    (compatible : ∀ a : A, ∀ w : M, X (a • w) = σ a • X w)

theorem norm_fixed (s : M) (five : X (X (X (X (X s)))) = s) :
    X (norm X s) = norm X s := by
  simp only [norm, map_add, five]
  ac_rfl

include compatible in
theorem trace_action (a : A) (v : M) (hv : X v = v) :
    tr σ a • v = norm X (a • v) := by
  simp only [tr, norm, add_smul, compatible, hv]

include compatible in
/-- In the application X acts by x, σ by conjugation by x, and
the norm image v is cyclic under the residual subgroup. -/
theorem trace_obstruction (s : M) (five : X (X (X (X (X s)))) = s)
    (hn : norm X s ≠ 0) (cyclic : ∀ w : M, ∃ r : A, r • norm X s = w) :
    ∃ r : A, r • norm X s = s ∧ ¬ ∃ c : A, c * (1 - tr σ r) = 1 := by
  obtain ⟨r, hr⟩ := cyclic s
  exact ⟨r, hr, no_left_inverse hn
    (by rw [trace_action σ X compatible r _ (norm_fixed X s five), hr])⟩

#print axioms reach
#print axioms reach_ideal
#print axioms common_weight
#print axioms no_left_inverse
#print axioms one_difference
#print axioms norm_fixed
#print axioms trace_action
#print axioms trace_obstruction

end BurnsideWeights
