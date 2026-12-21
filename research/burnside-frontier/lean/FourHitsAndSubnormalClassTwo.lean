-- gemini-6135, #308
import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.Order.Filter.Ultrafilter.Basic
import PerfectSupportsAndRowObstruction

/-!
Pure-Mathlib Lean 4 formalization for `research/burnside-frontier` (#308, Refs #255, #287, #294,
#302), importing **only** Mathlib and `PerfectSupportsAndRowObstruction.lean` (`0` `sorry`,
`0` `native_decide`, `0` warnings, standard axioms only):

1. **Levi's 1942 2-Engel Theorem (`two_engel_triple_comm_pow_three` &
   `two_engel_class_two_of_exp_five`):** In any group where every element commutes with its
   commutators (`∀ u v, Commute u ⁅u, v⁆`), every triple commutator has order dividing `3`
   (`⁅⁅x, y⁆, z⁆ ^ 3 = 1`), hence vanishes when the exponent divides `5`.
2. **Universal 2-Engel & Class-2 Bound for 4-Hit Wreath Subgroups (`wreath_four_hit_two_engel`,
   `wreath_four_hit_class_two`, `wreath_four_hit_perfect_trivial`,
   `wreath_five_fibers_active_of_perfect`):** For *any* group `U` and any shift-invariant subgroup
   `T ≤ (Fin 5 → U)` satisfying the four `5`-step norm identities, the `1`-fiber stabilizer
   `H₀ = {t ∈ T : t 4 = 1}` is `2`-Engel (even without any torsion assumption on `U`), hence
   nilpotent of class at most `2` whenever `U` has exponent dividing `5`.
3. **Universal Subnormal Class-2 Core & Coset Five-Hits (`subnormal_step_core_class_two`,
   `perfect_normal_in_normal_is_normal`, `subnormal_coset_five_hits_of_perfect`):** In any group
   `G` of exponent dividing `5`, every `M ◁ N ◁ G` satisfies `γ₃(M) ≤ M.normalCore`; every perfect
   `P ◁ N ◁ G` is normal in `G`; and every perfect `P ≤ N` not contained in `M` moves all five
   cosets `g^k M` (`k ∈ {0,1,2,3,4}`) for every `g ∈ G`.
4. **Four Translates of a Perfect Support (`FourHits.md`, `#287`, §§1–7):** Complete pure-Mathlib
   proofs of `cubic_automorphism_perfect_trivial`, `exponent_five_four_translates_perfect_support`,
   `exponent_five_finiteResidual_perfect`, `exponent_five_inter_translate_locallyFinite`,
   `exponent_five_fpf_three_translates_five_hits`,
   `exponent_five_four_choices_simultaneous_generation`, and
   `exponent_five_four_choices_fg_finite_list`.
-/

namespace BurnsideFrontier

open scoped commutatorElement

private lemma comm_mem {G : Type*} [Group G] (H : Subgroup G) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    ⁅a, b⁆ ∈ H := by
  rw [commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)

private lemma comm_swap_inv {G : Type*} [Group G] (a b : G) : ⁅a, b⁆ = ⁅b, a⁆⁻¹ := by
  simp only [commutatorElement_def]
  group

private lemma conj_mul_inv_eq_comm {G : Type*} [Group G] (a c : G) :
    (a * c * a⁻¹) * c⁻¹ = ⁅a, c⁆ :=
  (commutatorElement_def a c).symm

private def centralizerElem {G : Type*} [Group G] (z : G) : Subgroup G where
  carrier := {u : G | Commute z u}
  one_mem' := Commute.one_right z
  mul_mem' ha hb := ha.mul_right hb
  inv_mem' ha := ha.inv_right

private lemma fin5_cases {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (i : Fin 5) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private lemma fin5_missing_step (k₁ k₂ k₃ : Fin 5)
    (h10 : k₁ ≠ 0) (h20 : k₂ ≠ 0) (h30 : k₃ ≠ 0)
    (h12 : k₁ ≠ k₂) (h13 : k₁ ≠ k₃) (h23 : k₂ ≠ k₃) :
    ∃ s : Fin 5, s ≠ 0 ∧ ∀ r : Fin 5, r ≠ 0 → r ≠ 2 →
      r * s = k₁ ∨ r * s = k₂ ∨ r * s = k₃ := by
  have hdec : ∀ a ∈ (Finset.univ : Finset (Fin 5)),
      ∀ b ∈ (Finset.univ : Finset (Fin 5)),
      ∀ c ∈ (Finset.univ : Finset (Fin 5)),
      a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
      (3 * -(a + b + c) ≠ 0 ∧
        ∀ r ∈ (Finset.univ : Finset (Fin 5)), r ≠ 0 → r ≠ 2 →
          r * (3 * -(a + b + c)) = a ∨ r * (3 * -(a + b + c)) = b ∨
            r * (3 * -(a + b + c)) = c) := by
    decide
  obtain ⟨hs0, hrs⟩ := hdec k₁ (Finset.mem_univ _) k₂ (Finset.mem_univ _) k₃ (Finset.mem_univ _)
    h10 h20 h30 h12 h13 h23
  exact ⟨3 * -(k₁ + k₂ + k₃), hs0, fun r hr0 hr2 ↦ hrs r (Finset.mem_univ _) hr0 hr2⟩

/-! ## Section 1: Levi's 2-Engel Theorem (`[[x, y], z]^3 = 1`, Class `≤ 2` in Exponent `5`) -/

section TwoEngelLevi

variable {G : Type*} [Group G]

private lemma two_engel_conj_comm (hc : ∀ u v : G, Commute u ⁅u, v⁆) (u v : G) :
    Commute u (v * u * v⁻¹) := by
  have h1 : Commute u ⁅u⁻¹, v⁆ := by simpa only [inv_inv] using (hc u⁻¹ v).inv_left
  have h2 : Commute u (u * ⁅u⁻¹, v⁆) := (Commute.refl u).mul_right h1
  have heq : u * ⁅u⁻¹, v⁆ = v * u * v⁻¹ := by
    simp only [commutatorElement_def]
    group
  rwa [heq] at h2

private lemma two_engel_comm_inv_left (hc : ∀ u v : G, Commute u ⁅u, v⁆) (u v : G) :
    ⁅u⁻¹, v⁆ = ⁅u, v⁆⁻¹ := by
  have h1 : u⁻¹ * (v * u * v⁻¹) = (v * u * v⁻¹) * u⁻¹ :=
    (two_engel_conj_comm hc u v).inv_left.eq
  calc ⁅u⁻¹, v⁆ = u⁻¹ * (v * u * v⁻¹) := by simp only [commutatorElement_def]; group
    _ = (v * u * v⁻¹) * u⁻¹ := h1
    _ = ⁅u, v⁆⁻¹ := by simp only [commutatorElement_def]; group

private lemma two_engel_cyclic (hc : ∀ u v : G, Commute u ⁅u, v⁆) (x y z : G) :
    ⁅⁅y, z⁆, x⁆ = ⁅⁅x, y⁆, z⁆ := by
  have hexp : ⁅x * z, y⁆ = (x * ⁅z, y⁆ * x⁻¹) * ⁅x, y⁆ := by
    simp only [commutatorElement_def]
    group
  have hxz : (x * z) * ((x * ⁅z, y⁆ * x⁻¹) * ⁅x, y⁆) =
      ((x * ⁅z, y⁆ * x⁻¹) * ⁅x, y⁆) * (x * z) := by
    rw [← hexp]
    exact (hc (x * z) y).eq
  have hxy_fix : x⁻¹ * ⁅x, y⁆ * x = ⁅x, y⁆ := by
    calc x⁻¹ * ⁅x, y⁆ * x = x⁻¹ * (⁅x, y⁆ * x) := by group
      _ = x⁻¹ * (x * ⁅x, y⁆) := by rw [(hc x y).symm.eq]
      _ = ⁅x, y⁆ := by group
  have hconj : z * x * ⁅z, y⁆ * ⁅x, y⁆ = ⁅z, y⁆ * ⁅x, y⁆ * z * x := by
    have h0 : x⁻¹ * ((x * z) * ((x * ⁅z, y⁆ * x⁻¹) * ⁅x, y⁆)) * x =
        x⁻¹ * (((x * ⁅z, y⁆ * x⁻¹) * ⁅x, y⁆) * (x * z)) * x :=
      congrArg (fun w ↦ x⁻¹ * w * x) hxz
    have hlhs : x⁻¹ * ((x * z) * ((x * ⁅z, y⁆ * x⁻¹) * ⁅x, y⁆)) * x =
        z * x * ⁅z, y⁆ * (x⁻¹ * ⁅x, y⁆ * x) := by group
    have hrhs : x⁻¹ * (((x * ⁅z, y⁆ * x⁻¹) * ⁅x, y⁆) * (x * z)) * x =
        ⁅z, y⁆ * (x⁻¹ * ⁅x, y⁆ * x) * z * x := by group
    rw [hlhs, hrhs, hxy_fix] at h0
    exact h0
  have hzy_inv : z⁻¹ * ⁅z, y⁆⁻¹ = ⁅z, y⁆⁻¹ * z⁻¹ := (hc z y).inv_left.inv_right.eq
  have hxy_inv : ⁅x, y⁆⁻¹ * x⁻¹ = x⁻¹ * ⁅x, y⁆⁻¹ := (hc x y).inv_left.inv_right.symm.eq
  have hcore : ⁅⁅z, y⁆⁻¹, x⁆ = ⁅z⁻¹, ⁅x, y⁆⁆ := by
    calc ⁅⁅z, y⁆⁻¹, x⁆
        = (⁅z, y⁆⁻¹ * z⁻¹) * (z * x * ⁅z, y⁆ * ⁅x, y⁆) * (⁅x, y⁆⁻¹ * x⁻¹) := by
          simp only [commutatorElement_def]; group
      _ = (z⁻¹ * ⁅z, y⁆⁻¹) * (⁅z, y⁆ * ⁅x, y⁆ * z * x) * (x⁻¹ * ⁅x, y⁆⁻¹) := by
          rw [← hzy_inv, hconj, hxy_inv]
      _ = ⁅z⁻¹, ⁅x, y⁆⁆ := by simp only [commutatorElement_def]; group
  have h1 : ⁅z, y⁆⁻¹ = ⁅y, z⁆ := (comm_swap_inv y z).symm
  have h2 : ⁅z⁻¹, ⁅x, y⁆⁆ = ⁅⁅x, y⁆, z⁆ := by
    rw [two_engel_comm_inv_left hc z ⁅x, y⁆]
    exact (comm_swap_inv ⁅x, y⁆ z).symm
  rw [h1, h2] at hcore
  exact hcore

/-- **Levi's 1942 2-Engel Theorem (`3`-torsion bound):** In any group where every element commutes
with all its commutators, every weight-`3` commutator `⁅⁅x, y⁆, z⁆` satisfies
`⁅⁅x, y⁆, z⁆ ^ 3 = 1`. -/
theorem two_engel_triple_comm_pow_three (hc : ∀ u v : G, Commute u ⁅u, v⁆) (x y z : G) :
    ⁅⁅x, y⁆, z⁆ ^ 3 = 1 := by
  have hhw : (x * ⁅⁅x⁻¹, y⁆, z⁆ * x⁻¹) * (z * ⁅⁅z⁻¹, x⁆, y⁆ * z⁻¹) *
      (y * ⁅⁅y⁻¹, z⁆, x⁆ * y⁻¹) = 1 := by
    simp only [commutatorElement_def]
    group
  have hterm : ∀ a b c : G, a * ⁅⁅a⁻¹, b⁆, c⁆ * a⁻¹ = ⁅⁅a, b⁆, c⁆⁻¹ := by
    intro a b c
    rw [two_engel_comm_inv_left hc a b, two_engel_comm_inv_left hc ⁅a, b⁆ c]
    have hcyc : ⁅⁅a, b⁆, c⁆ = ⁅a, ⁅b, c⁆⁆⁻¹ := by
      rw [← two_engel_cyclic hc a b c]
      exact comm_swap_inv ⁅b, c⁆ a
    have hca : Commute a ⁅⁅a, b⁆, c⁆⁻¹ := by
      rw [hcyc, inv_inv]
      exact hc a ⁅b, c⁆
    calc a * ⁅⁅a, b⁆, c⁆⁻¹ * a⁻¹ = (a * ⁅⁅a, b⁆, c⁆⁻¹) * a⁻¹ := rfl
      _ = (⁅⁅a, b⁆, c⁆⁻¹ * a) * a⁻¹ := by rw [hca.eq]
      _ = ⁅⁅a, b⁆, c⁆⁻¹ := by group
  rw [hterm x y z, hterm z x y, hterm y z x,
    two_engel_cyclic hc y z x, two_engel_cyclic hc x y z] at hhw
  have hp3 : (⁅⁅x, y⁆, z⁆ ^ 3)⁻¹ = 1 := by
    calc (⁅⁅x, y⁆, z⁆ ^ 3)⁻¹
        = ⁅⁅x, y⁆, z⁆⁻¹ * ⁅⁅x, y⁆, z⁆⁻¹ * ⁅⁅x, y⁆, z⁆⁻¹ := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]; group
      _ = 1 := hhw
  exact inv_eq_one.mp hp3

/-- **Levi's 2-Engel Theorem in Exponent `5`:** Any `2`-Engel group of exponent dividing `5` is
nilpotent of class at most `2` (`⁅⁅x, y⁆, z⁆ = 1`). -/
theorem two_engel_class_two_of_exp_five (h5 : IsExponentFive G)
    (hc : ∀ u v : G, Commute u ⁅u, v⁆) (x y z : G) :
    ⁅⁅x, y⁆, z⁆ = 1 := by
  let c := ⁅⁅x, y⁆, z⁆
  have h3 : c ^ 3 = 1 := two_engel_triple_comm_pow_three hc x y z
  have h5c : c ^ 5 = 1 := h5 c
  have h6 : c ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, h3, one_pow]
  calc c = c ^ 5 * c := by rw [h5c, one_mul]
    _ = c ^ 6 := (pow_succ c 5).symm
    _ = 1 := h6

end TwoEngelLevi

/-! ## Section 2: Universal 2-Engel & Class-2 Bound for 4-Hit Wreath Subgroups -/

/-- Cyclic coordinate shift `ρ(t)(i) = t(i + 1)` on `5`-tuples `Fin 5 → U`. -/
def tupleShift {U : Type*} (t : Fin 5 → U) : Fin 5 → U :=
  fun i ↦ t (i + 1)

/-- Predicate stating that `T ≤ (Fin 5 → U)` is invariant under `tupleShift` and satisfies the
four `5`-step norm identities `t 0 * t s * t (2*s) * t (3*s) * t (4*s) = 1` (`s ≠ 0`). -/
def IsFiveNormWreathBase {U : Type*} [Group U] (T : Subgroup (Fin 5 → U)) : Prop :=
  (∀ t ∈ T, tupleShift t ∈ T) ∧
    (∀ t ∈ T, ∀ s : Fin 5, s ≠ 0 → t 0 * t s * t (2 * s) * t (3 * s) * t (4 * s) = 1)

/-- The `1`-fiber stabilizer `H₀ = {t ∈ T : t 4 = 1}` inside `T ≤ (Fin 5 → U)`. -/
def fourHitSubgroup {U : Type*} [Group U] (T : Subgroup (Fin 5 → U)) :
    Subgroup (Fin 5 → U) where
  carrier := {t : Fin 5 → U | t ∈ T ∧ t 4 = 1}
  one_mem' := ⟨T.one_mem, rfl⟩
  mul_mem' {a b} ha hb := ⟨T.mul_mem ha.1 hb.1, by change a 4 * b 4 = 1; simp [ha.2, hb.2]⟩
  inv_mem' {a} ha := ⟨T.inv_mem ha.1, by change (a 4)⁻¹ = 1; simp [ha.2]⟩

section WreathFourHit

variable {U : Type*} [Group U]

private def rhoPow (r : Fin 5) (t : Fin 5 → U) : Fin 5 → U :=
  fun i ↦ t (i + r)

private lemma rhoPow_mem {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    (r : Fin 5) {t : Fin 5 → U} (ht : t ∈ T) : rhoPow r t ∈ T := by
  fin_cases r
  · change rhoPow 0 t ∈ T
    have h : rhoPow 0 t = t := by funext i; fin_cases i <;> rfl
    rwa [h]
  · exact hT.1 t ht
  · change rhoPow 2 t ∈ T
    have h : rhoPow 2 t = tupleShift (tupleShift t) := by funext i; fin_cases i <;> rfl
    rw [h]
    exact hT.1 _ (hT.1 t ht)
  · change rhoPow 3 t ∈ T
    have h : rhoPow 3 t = tupleShift (tupleShift (tupleShift t)) := by funext i; fin_cases i <;> rfl
    rw [h]
    exact hT.1 _ (hT.1 _ (hT.1 t ht))
  · change rhoPow 4 t ∈ T
    have h : rhoPow 4 t = tupleShift (tupleShift (tupleShift (tupleShift t))) := by
      funext i; fin_cases i <;> rfl
    rw [h]
    exact hT.1 _ (hT.1 _ (hT.1 _ (hT.1 t ht)))

private lemma norm_at {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {t : Fin 5 → U} (ht : t ∈ T) (i s : Fin 5) (hs : s ≠ 0) :
    t i * t (i + s) * t (i + 2 * s) * t (i + 3 * s) * t (i + 4 * s) = 1 := by
  have h := hT.2 (rhoPow i t) (rhoPow_mem hT i ht) s hs
  simpa only [rhoPow, zero_add, add_comm i] using h

private lemma four_hit_norms {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {x : Fin 5 → U} (hx : x ∈ fourHitSubgroup T) :
    x 0 * x 1 * x 2 * x 3 = 1 ∧
      x 0 * x 2 * x 1 * x 3 = 1 ∧
      x 0 * x 3 * x 1 * x 2 = 1 ∧
      x 0 * x 3 * x 2 * x 1 = 1 := by
  have hx4 : x 4 = 1 := hx.2
  have n1 : 1 * x 0 * x 1 * x 2 * x 3 = 1 := by
    simpa [hx4] using norm_at hT hx.1 4 1 (by decide)
  have n2 : x 0 * x 2 * 1 * x 1 * x 3 = 1 := by
    simpa [hx4] using norm_at hT hx.1 0 2 (by decide)
  have n3 : x 0 * x 3 * x 1 * 1 * x 2 = 1 := by
    simpa [hx4] using norm_at hT hx.1 0 3 (by decide)
  have n4 : 1 * x 3 * x 2 * x 1 * x 0 = 1 := by
    simpa [hx4] using norm_at hT hx.1 4 4 (by decide)
  refine ⟨by simpa using n1, by simpa using n2, by simpa using n3, ?_⟩
  have n4' : x 3 * x 2 * x 1 * x 0 = 1 := by simpa using n4
  calc x 0 * x 3 * x 2 * x 1 = x 0 * (x 3 * x 2 * x 1 * x 0) * (x 0)⁻¹ := by group
    _ = 1 := by rw [n4']; group

private lemma four_hit_basic {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {x : Fin 5 → U} (hx : x ∈ fourHitSubgroup T) :
    Commute (x 1) (x 2) ∧ Commute (x 0) (x 3) ∧ x 0 * x 3 = (x 1 * x 2)⁻¹ := by
  obtain ⟨e1, e2, e3, _⟩ := four_hit_norms hT hx
  have h12 : x 1 * x 2 = x 2 * x 1 := by
    have h : x 0 * (x 1 * x 2) * x 3 = x 0 * (x 2 * x 1) * x 3 := by
      calc x 0 * (x 1 * x 2) * x 3 = x 0 * x 1 * x 2 * x 3 := by group
        _ = 1 := e1
        _ = x 0 * x 2 * x 1 * x 3 := e2.symm
        _ = x 0 * (x 2 * x 1) * x 3 := by group
    exact mul_left_cancel (mul_right_cancel h)
  have hprod : x 0 * x 3 = (x 1 * x 2)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    calc (x 0 * x 3) * (x 1 * x 2) = x 0 * x 3 * x 1 * x 2 := by group
      _ = 1 := e3
  have h30 : x 3 * x 0 = (x 1 * x 2)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    calc (x 3 * x 0) * (x 1 * x 2)
        = x 3 * (x 0 * x 1 * x 2 * x 3) * (x 3)⁻¹ := by group
      _ = 1 := by rw [e1]; group
  exact ⟨h12, hprod.trans h30.symm, hprod⟩

private lemma one_nonzero_eq_one {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {t : Fin 5 → U} (ht : t ∈ T) (i : Fin 5) (hz : ∀ j : Fin 5, j ≠ i → t j = 1) :
    t i = 1 := by
  have h := norm_at hT ht i 1 (by decide)
  have h1 : t (i + 1) = 1 := hz (i + 1) (by fin_cases i <;> decide)
  have h2 : t (i + 2) = 1 := hz (i + 2) (by fin_cases i <;> decide)
  have h3 : t (i + 3) = 1 := hz (i + 3) (by fin_cases i <;> decide)
  have h4 : t (i + 4) = 1 := hz (i + 4) (by fin_cases i <;> decide)
  have h' : t i * t (i + 1) * t (i + 2) * t (i + 3) * t (i + 4) = 1 := by simpa using h
  simpa [h1, h2, h3, h4] using h'

private lemma two_nonzero_prod_eq_one {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {t : Fin 5 → U} (ht : t ∈ T) :
    (t 1 = 1 → t 3 = 1 → t 4 = 1 → t 0 * t 2 = 1) ∧
      (t 2 = 1 → t 3 = 1 → t 4 = 1 → t 0 * t 1 = 1) := by
  refine ⟨fun h1 h3 h4 ↦ ?_, fun h2 h3 h4 ↦ ?_⟩
  · have h := hT.2 t ht 1 (by decide)
    simpa [h1, h3, h4] using h
  · have h := hT.2 t ht 1 (by decide)
    simpa [h2, h3, h4] using h

private lemma flip_exact {p₁ p₂ q₁ q₂ : U}
    (hp : Commute p₁ p₂) (hq : Commute q₁ q₂) (hpq : Commute (p₁ * q₁) (p₂ * q₂)) :
    ⁅p₂⁻¹, q₁⁆ = ⁅p₁⁻¹, q₂⁆ := by
  have hp_inv : p₂⁻¹ * p₁⁻¹ = p₁⁻¹ * p₂⁻¹ := hp.inv_left.inv_right.symm.eq
  have hq_inv : q₁⁻¹ * q₂⁻¹ = q₂⁻¹ * q₁⁻¹ := hq.inv_left.inv_right.eq
  calc ⁅p₂⁻¹, q₁⁆
      = (p₂⁻¹ * p₁⁻¹) * ((p₁ * q₁) * (p₂ * q₂)) * (q₂⁻¹ * q₁⁻¹) := by
        simp only [commutatorElement_def]; group
    _ = (p₁⁻¹ * p₂⁻¹) * ((p₂ * q₂) * (p₁ * q₁)) * (q₁⁻¹ * q₂⁻¹) := by
        rw [hp_inv, hpq.eq, ← hq_inv]
    _ = ⁅p₁⁻¹, q₂⁆ := by simp only [commutatorElement_def]; group

private lemma four_hit_flip_12 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {x w : Fin 5 → U} (hx : x ∈ fourHitSubgroup T) (hw : w ∈ fourHitSubgroup T) :
    ⁅x 2, w 1⁆ = ⁅x 1, w 2⁆ := by
  have hxi := (fourHitSubgroup T).inv_mem hx
  have hp := (four_hit_basic hT hxi).1
  have hq := (four_hit_basic hT hw).1
  have hpq := (four_hit_basic hT ((fourHitSubgroup T).mul_mem hxi hw)).1
  have h := flip_exact hp hq hpq
  simpa only [Pi.inv_apply, inv_inv] using h

private lemma four_hit_flip_03 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {x w : Fin 5 → U} (hx : x ∈ fourHitSubgroup T) (hw : w ∈ fourHitSubgroup T) :
    ⁅x 3, w 0⁆ = ⁅x 0, w 3⁆ := by
  have hxi := (fourHitSubgroup T).inv_mem hx
  have hp := (four_hit_basic hT hxi).2.1
  have hq := (four_hit_basic hT hw).2.1
  have hpq := (four_hit_basic hT ((fourHitSubgroup T).mul_mem hxi hw)).2.1
  have h := flip_exact hp hq hpq
  simpa only [Pi.inv_apply, inv_inv] using h

/-- Doubling re-indexing `σ(t)(i) = t(2*i + 1)`, which fixes slot `4`, permutes `(0,1,3,2)` as a
`4`-cycle, and preserves `IsFiveNormWreathBase`. -/
private def sigmaMap (t : Fin 5 → U) : Fin 5 → U :=
  fun i ↦ t (2 * i + 1)

private def sigmaInvMap (t : Fin 5 → U) : Fin 5 → U :=
  fun i ↦ t (3 * (i - 1))

private def sigmaSubgroup (T : Subgroup (Fin 5 → U)) : Subgroup (Fin 5 → U) where
  carrier := {t : Fin 5 → U | sigmaInvMap t ∈ T}
  one_mem' := T.one_mem
  mul_mem' ha hb := T.mul_mem ha hb
  inv_mem' ha := T.inv_mem ha

omit [Group U] in
private lemma sigmaInv_sigma (t : Fin 5 → U) : sigmaInvMap (sigmaMap t) = t := by
  funext i
  fin_cases i <;> rfl

private lemma sigma_mem_sigmaSubgroup {T : Subgroup (Fin 5 → U)} {t : Fin 5 → U} (ht : t ∈ T) :
    sigmaMap t ∈ sigmaSubgroup T := by
  change sigmaInvMap (sigmaMap t) ∈ T
  rwa [sigmaInv_sigma]

private lemma sigma_mem_fourHit {T : Subgroup (Fin 5 → U)} {t : Fin 5 → U}
    (ht : t ∈ fourHitSubgroup T) : sigmaMap t ∈ fourHitSubgroup (sigmaSubgroup T) :=
  ⟨sigma_mem_sigmaSubgroup ht.1, ht.2⟩

private lemma sigmaSubgroup_isFiveNorm {T : Subgroup (Fin 5 → U)}
    (hT : IsFiveNormWreathBase T) : IsFiveNormWreathBase (sigmaSubgroup T) := by
  refine ⟨fun t ht ↦ ?_, fun t ht s hs ↦ ?_⟩
  · change sigmaInvMap (tupleShift t) ∈ T
    have heq : sigmaInvMap (tupleShift t) = rhoPow 2 (sigmaInvMap t) := by
      funext i; fin_cases i <;> rfl
    rw [heq]
    exact rhoPow_mem hT 2 ht
  · have h2s : (2 * s : Fin 5) ≠ 0 := by fin_cases s <;> simp at hs ⊢
    have h := norm_at hT ht 1 (2 * s) h2s
    have e0 : sigmaInvMap t 1 = t 0 := rfl
    have e1 : sigmaInvMap t (1 + 2 * s) = t s := by fin_cases s <;> rfl
    have e2 : sigmaInvMap t (1 + 2 * (2 * s)) = t (2 * s) := by fin_cases s <;> rfl
    have e3 : sigmaInvMap t (1 + 3 * (2 * s)) = t (3 * s) := by fin_cases s <;> rfl
    have e4 : sigmaInvMap t (1 + 4 * (2 * s)) = t (4 * s) := by fin_cases s <;> rfl
    rwa [e0, e1, e2, e3, e4] at h

/-- Shifted conjugation `ρ⁻ʳ(h * ρʳ(u) * h⁻¹)` inside `fourHitSubgroup T`. -/
private def shiftedConj (r : Fin 5) (h u : Fin 5 → U) : Fin 5 → U :=
  rhoPow (-r) (h * rhoPow r u * h⁻¹)

private lemma shiftedConj_mem_fourHit {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    (r : Fin 5) {h u : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hu : u ∈ fourHitSubgroup T) :
    shiftedConj r h u ∈ fourHitSubgroup T := by
  refine ⟨rhoPow_mem hT (-r) (T.mul_mem (T.mul_mem hh.1 (rhoPow_mem hT r hu.1)) (T.inv_mem hh.1)),
    ?_⟩
  change h (4 + -r) * u ((4 + -r) + r) * (h (4 + -r))⁻¹ = 1
  rw [show (4 + -r) + r = (4 : Fin 5) by fin_cases r <;> rfl, hu.2, mul_one, mul_inv_cancel]

/-- Exact triple commutation `(T1)` on `(2, 0, 1)`: `Commute ⁅h 0, u 2⁆ (w 1)` for all
`h, u, w ∈ fourHitSubgroup T`. -/
private lemma four_hit_T1_201 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h u w : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hu : u ∈ fourHitSubgroup T)
    (hw : w ∈ fourHitSubgroup T) :
    Commute ⁅h 0, u 2⁆ (w 1) := by
  have hui := (fourHitSubgroup T).inv_mem hu
  have ht2 := shiftedConj_mem_fourHit hT 2 hh hui
  have h1 : ⁅shiftedConj 2 h u⁻¹ 2, w 1⁆ = ⁅shiftedConj 2 h u⁻¹ 1, w 2⁆ :=
    four_hit_flip_12 hT ht2 hw
  have hs2 : shiftedConj 2 h u⁻¹ 2 = h 0 * (u 2)⁻¹ * (h 0)⁻¹ := by
    change h (2 + -2) * u⁻¹ ((2 + -2) + 2) * (h (2 + -2))⁻¹ = _
    rfl
  have hs1 : shiftedConj 2 h u⁻¹ 1 = (u 1)⁻¹ := by
    change h 4 * u⁻¹ (4 + 2) * (h 4)⁻¹ = _
    rw [hh.2, one_mul, inv_one, mul_one]
    rfl
  have hflip : ⁅(u 2)⁻¹, w 1⁆ = ⁅(u 1)⁻¹, w 2⁆ := four_hit_flip_12 hT hui hw
  rw [hs2, hs1, ← hflip] at h1
  have hc_u2 : Commute ⁅u 2, h 0⁆ (w 1) := by
    calc ⁅u 2, h 0⁆ * w 1
        = u 2 * ⁅h 0 * (u 2)⁻¹ * (h 0)⁻¹, w 1⁆ * (w 1 * (h 0 * (u 2)⁻¹ * (h 0)⁻¹)) := by
          simp only [commutatorElement_def]; group
      _ = u 2 * ⁅(u 2)⁻¹, w 1⁆ * (w 1 * (h 0 * (u 2)⁻¹ * (h 0)⁻¹)) := by rw [h1]
      _ = w 1 * ⁅u 2, h 0⁆ := by simp only [commutatorElement_def]; group
  rw [comm_swap_inv (h 0) (u 2)]
  exact hc_u2.inv_left

private lemma four_hit_T1_013 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h u w : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hu : u ∈ fourHitSubgroup T)
    (hw : w ∈ fourHitSubgroup T) :
    Commute ⁅h 1, u 0⁆ (w 3) :=
  four_hit_T1_201 (sigmaSubgroup_isFiveNorm hT) (sigma_mem_fourHit hh)
    (sigma_mem_fourHit hu) (sigma_mem_fourHit hw)

private lemma four_hit_T1_132 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h u w : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hu : u ∈ fourHitSubgroup T)
    (hw : w ∈ fourHitSubgroup T) :
    Commute ⁅h 3, u 1⁆ (w 2) :=
  four_hit_T1_013 (sigmaSubgroup_isFiveNorm hT) (sigma_mem_fourHit hh)
    (sigma_mem_fourHit hu) (sigma_mem_fourHit hw)

private lemma four_hit_T1_320 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h u w : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hu : u ∈ fourHitSubgroup T)
    (hw : w ∈ fourHitSubgroup T) :
    Commute ⁅h 2, u 3⁆ (w 0) :=
  four_hit_T1_132 (sigmaSubgroup_isFiveNorm hT) (sigma_mem_fourHit hh)
    (sigma_mem_fourHit hu) (sigma_mem_fourHit hw)

/-- Centrality of `z(x) = ⁅x 0, x 1⁆ = ⁅x 2, x 0⁆ = ⁅x 1, x 3⁆ = ⁅x 3, x 2⁆` against every
coordinate of every element of `fourHitSubgroup T`. -/
private lemma four_hit_self_comm_central {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {x : Fin 5 → U} (hx : x ∈ fourHitSubgroup T) :
    ⁅x 2, x 0⁆ = ⁅x 0, x 1⁆ ∧
      ⁅x 1, x 3⁆ = ⁅x 0, x 1⁆ ∧
      ⁅x 3, x 2⁆ = ⁅x 0, x 1⁆ ∧
      (∀ w ∈ fourHitSubgroup T, ∀ i : Fin 5, Commute ⁅x 0, x 1⁆ (w i)) := by
  obtain ⟨hc12, hc03, hprod03⟩ := four_hit_basic hT hx
  have hx4 : x 4 = 1 := hx.2
  let t₁ : Fin 5 → U := ⁅x, rhoPow 1 x⁆
  have ht₁ : t₁ ∈ T := comm_mem T hx.1 (rhoPow_mem hT 1 hx.1)
  have ht₁_1 : t₁ 1 = 1 := by
    change ⁅x 1, x 2⁆ = 1
    exact commutatorElement_eq_one_iff_mul_comm.mpr hc12.eq
  have ht₁_3 : t₁ 3 = 1 := by change ⁅x 3, x 4⁆ = 1; simp [hx4]
  have ht₁_4 : t₁ 4 = 1 := by change ⁅x 4, x 0⁆ = 1; simp [hx4]
  have hprod_t₁ : ⁅x 0, x 1⁆ * ⁅x 2, x 3⁆ = 1 :=
    (two_nonzero_prod_eq_one hT ht₁).1 ht₁_1 ht₁_3 ht₁_4
  have heq32 : ⁅x 3, x 2⁆ = ⁅x 0, x 1⁆ := by
    rw [comm_swap_inv (x 3) (x 2)]
    exact (eq_inv_of_mul_eq_one_left hprod_t₁).symm
  let t₂ : Fin 5 → U := ⁅x, rhoPow 2 x⁆
  have ht₂ : t₂ ∈ T := comm_mem T hx.1 (rhoPow_mem hT 2 hx.1)
  have ht₂_2 : t₂ 2 = 1 := by change ⁅x 2, x 4⁆ = 1; simp [hx4]
  have ht₂_3 : t₂ 3 = 1 := by
    change ⁅x 3, x 0⁆ = 1
    exact commutatorElement_eq_one_iff_mul_comm.mpr hc03.symm.eq
  have ht₂_4 : t₂ 4 = 1 := by change ⁅x 4, x 1⁆ = 1; simp [hx4]
  have hprod_t₂ : ⁅x 0, x 2⁆ * ⁅x 1, x 3⁆ = 1 :=
    (two_nonzero_prod_eq_one hT ht₂).2 ht₂_2 ht₂_3 ht₂_4
  have hc_w2 : ∀ w ∈ fourHitSubgroup T, Commute ⁅x 0, x 1⁆ (w 2) := by
    intro w hw
    let k := ⁅t₁, rhoPow 2 w⁆
    have hk : k ∈ T := comm_mem T ht₁ (rhoPow_mem hT 2 hw.1)
    have h0 : k 0 = 1 := one_nonzero_eq_one hT hk 0 fun j hj ↦ by
      fin_cases j
      · exact absurd rfl hj
      · change ⁅t₁ 1, _⁆ = 1; simp [ht₁_1]
      · change ⁅t₁ 2, w 4⁆ = 1; simp [hw.2]
      · change ⁅t₁ 3, _⁆ = 1; simp [ht₁_3]
      · change ⁅t₁ 4, _⁆ = 1; simp [ht₁_4]
    exact commutatorElement_eq_one_iff_mul_comm.mp h0
  have hc_w1 : ∀ w ∈ fourHitSubgroup T, Commute ⁅x 0, x 1⁆ (w 1) := by
    intro w hw
    let k := ⁅t₁, rhoPow 4 w⁆
    have hk : k ∈ T := comm_mem T ht₁ (rhoPow_mem hT 4 hw.1)
    have h2 : k 2 = 1 := one_nonzero_eq_one hT hk 2 fun j hj ↦ by
      fin_cases j
      · change ⁅t₁ 0, w 4⁆ = 1; simp [hw.2]
      · change ⁅t₁ 1, _⁆ = 1; simp [ht₁_1]
      · exact absurd rfl hj
      · change ⁅t₁ 3, _⁆ = 1; simp [ht₁_3]
      · change ⁅t₁ 4, _⁆ = 1; simp [ht₁_4]
    have h23 : Commute ⁅x 2, x 3⁆ (w 1) := commutatorElement_eq_one_iff_mul_comm.mp h2
    rw [eq_inv_of_mul_eq_one_left hprod_t₁]
    exact h23.inv_left
  have hc02_w3 : ∀ w ∈ fourHitSubgroup T, Commute ⁅x 0, x 2⁆ (w 3) := by
    intro w hw
    let k := ⁅t₂, rhoPow 3 w⁆
    have hk : k ∈ T := comm_mem T ht₂ (rhoPow_mem hT 3 hw.1)
    have h0 : k 0 = 1 := one_nonzero_eq_one hT hk 0 fun j hj ↦ by
      fin_cases j
      · exact absurd rfl hj
      · change ⁅t₂ 1, w 4⁆ = 1; simp [hw.2]
      · change ⁅t₂ 2, _⁆ = 1; simp [ht₂_2]
      · change ⁅t₂ 3, _⁆ = 1; simp [ht₂_3]
      · change ⁅t₂ 4, _⁆ = 1; simp [ht₂_4]
    exact commutatorElement_eq_one_iff_mul_comm.mp h0
  have hc02_w0 : ∀ w ∈ fourHitSubgroup T, Commute ⁅x 0, x 2⁆ (w 0) := by
    intro w hw
    let k := ⁅t₂, rhoPow 4 w⁆
    have hk : k ∈ T := comm_mem T ht₂ (rhoPow_mem hT 4 hw.1)
    have h1 : k 1 = 1 := one_nonzero_eq_one hT hk 1 fun j hj ↦ by
      fin_cases j
      · change ⁅t₂ 0, w 4⁆ = 1; simp [hw.2]
      · exact absurd rfl hj
      · change ⁅t₂ 2, _⁆ = 1; simp [ht₂_2]
      · change ⁅t₂ 3, _⁆ = 1; simp [ht₂_3]
      · change ⁅t₂ 4, _⁆ = 1; simp [ht₂_4]
    have h13 : Commute ⁅x 1, x 3⁆ (w 0) := commutatorElement_eq_one_iff_mul_comm.mp h1
    rw [eq_inv_of_mul_eq_one_left hprod_t₂]
    exact h13.inv_left
  have hc31 : ⁅x 3, x 1⁆ = ⁅x 0, x 2⁆ := by
    rw [comm_swap_inv (x 3) (x 1)]
    exact (eq_inv_of_mul_eq_one_left hprod_t₂).symm
  have h03_1 : ⁅x 0 * x 3, x 1⁆ = 1 := by
    have hc_prod : Commute (x 0 * x 3) (x 1) := by
      rw [hprod03]
      exact ((Commute.refl (x 1)).mul_left hc12.symm).inv_left
    exact commutatorElement_eq_one_iff_mul_comm.mpr hc_prod.eq
  have hexp03 : ⁅x 0 * x 3, x 1⁆ = (x 0 * ⁅x 3, x 1⁆ * (x 0)⁻¹) * ⁅x 0, x 1⁆ := by
    simp only [commutatorElement_def]; group
  have hfix0 : x 0 * ⁅x 3, x 1⁆ * (x 0)⁻¹ = ⁅x 0, x 2⁆ := by
    rw [hc31]
    calc x 0 * ⁅x 0, x 2⁆ * (x 0)⁻¹ = (x 0 * ⁅x 0, x 2⁆) * (x 0)⁻¹ := rfl
      _ = (⁅x 0, x 2⁆ * x 0) * (x 0)⁻¹ := by rw [(hc02_w0 x hx).symm.eq]
      _ = ⁅x 0, x 2⁆ := by group
  rw [hexp03, hfix0] at h03_1
  have heq20 : ⁅x 2, x 0⁆ = ⁅x 0, x 1⁆ := by
    rw [comm_swap_inv (x 2) (x 0)]
    exact (eq_inv_of_mul_eq_one_right h03_1).symm
  have heq13 : ⁅x 1, x 3⁆ = ⁅x 0, x 1⁆ := by
    rw [← heq20, comm_swap_inv (x 2) (x 0)]
    exact eq_inv_of_mul_eq_one_right hprod_t₂
  refine ⟨heq20, heq13, heq32, fun w hw i ↦ ?_⟩
  have h20_inv : ⁅x 0, x 1⁆ = ⁅x 0, x 2⁆⁻¹ := eq_inv_of_mul_eq_one_right h03_1
  fin_cases i
  · rw [h20_inv]; exact (hc02_w0 w hw).inv_left
  · exact hc_w1 w hw
  · exact hc_w2 w hw
  · rw [h20_inv]; exact (hc02_w3 w hw).inv_left
  · change Commute ⁅x 0, x 1⁆ (w 4)
    rw [hw.2]
    exact Commute.one_right _

/-- Subgroup generated by all coordinates of elements of `fourHitSubgroup T`. -/
private def coordClosure (T : Subgroup (Fin 5 → U)) : Subgroup U :=
  Subgroup.closure {u : U | ∃ w ∈ fourHitSubgroup T, ∃ i : Fin 5, w i = u}

/-- Subgroup of `U` commuting with every coordinate of every element of `fourHitSubgroup T`. -/
private def coordCenter (T : Subgroup (Fin 5 → U)) : Subgroup U where
  carrier := {z : U | ∀ w ∈ fourHitSubgroup T, ∀ i : Fin 5, Commute z (w i)}
  one_mem' _ _ _ := Commute.one_left _
  mul_mem' ha hb w hw i := (ha w hw i).mul_left (hb w hw i)
  inv_mem' ha w hw i := (ha w hw i).inv_left

private lemma coord_mem_closure {T : Subgroup (Fin 5 → U)} {w : Fin 5 → U}
    (hw : w ∈ fourHitSubgroup T) (i : Fin 5) : w i ∈ coordClosure T :=
  Subgroup.subset_closure ⟨w, hw, i, rfl⟩

private lemma coordCenter_comm {T : Subgroup (Fin 5 → U)} {z u : U}
    (hz : z ∈ coordCenter T) (hu : u ∈ coordClosure T) : Commute z u := by
  have hle : coordClosure T ≤ centralizerElem z := by
    refine (Subgroup.closure_le (centralizerElem z)).mpr ?_
    rintro _ ⟨w, hw, i, rfl⟩
    exact hz w hw i
  exact hle hu

private lemma sigma_coordCenter_le {T : Subgroup (Fin 5 → U)} :
    coordCenter (sigmaSubgroup T) ≤ coordCenter T := by
  intro z hz w hw i
  have h := hz (sigmaMap w) (sigma_mem_fourHit hw) (3 * (i - 1))
  have heq : sigmaMap w (3 * (i - 1)) = w i := by fin_cases i <;> rfl
  rwa [heq] at h

private lemma self_comm_mem_center {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {x : Fin 5 → U} (hx : x ∈ fourHitSubgroup T) (i j : Fin 5) :
    ⁅x i, x j⁆ ∈ coordCenter T := by
  obtain ⟨hc12, hc03, _⟩ := four_hit_basic hT hx
  obtain ⟨heq20, heq13, heq32, hcent⟩ := four_hit_self_comm_central hT hx
  have hz : ⁅x 0, x 1⁆ ∈ coordCenter T := hcent
  have hx4 : x 4 = 1 := hx.2
  refine @fin5_cases (fun a ↦ ⁅x a, x j⁆ ∈ coordCenter T) ?_ ?_ ?_ ?_ ?_ i <;>
    refine @fin5_cases (fun b ↦ ⁅x _, x b⁆ ∈ coordCenter T) ?_ ?_ ?_ ?_ ?_ j
  · simp
  · exact hz
  · rw [comm_swap_inv (x 0) (x 2), heq20]; exact (coordCenter T).inv_mem hz
  · rw [commutatorElement_eq_one_iff_mul_comm.mpr hc03.eq]; exact (coordCenter T).one_mem
  · simp [hx4]
  · rw [comm_swap_inv (x 1) (x 0)]; exact (coordCenter T).inv_mem hz
  · simp
  · rw [commutatorElement_eq_one_iff_mul_comm.mpr hc12.eq]; exact (coordCenter T).one_mem
  · rw [heq13]; exact hz
  · simp [hx4]
  · rw [heq20]; exact hz
  · rw [commutatorElement_eq_one_iff_mul_comm.mpr hc12.symm.eq]; exact (coordCenter T).one_mem
  · simp
  · rw [comm_swap_inv (x 2) (x 3), heq32]; exact (coordCenter T).inv_mem hz
  · simp [hx4]
  · rw [commutatorElement_eq_one_iff_mul_comm.mpr hc03.symm.eq]; exact (coordCenter T).one_mem
  · rw [comm_swap_inv (x 3) (x 1), heq13]; exact (coordCenter T).inv_mem hz
  · rw [heq32]; exact hz
  · simp
  · simp [hx4]
  · simp [hx4]
  · simp [hx4]
  · simp [hx4]
  · simp [hx4]
  · simp [hx4]

private lemma comm_eq_of_div_mem_center {T : Subgroup (Fin 5 → U)} {c₁ c₂ u : U}
    (hc₂ : c₂ ∈ coordClosure T) (hu : u ∈ coordClosure T) (hz : c₁ * c₂⁻¹ ∈ coordCenter T) :
    ⁅c₁, u⁆ = ⁅c₂, u⁆ := by
  let z := c₁ * c₂⁻¹
  have hzu : z⁻¹ * u⁻¹ = u⁻¹ * z⁻¹ :=
    (coordCenter_comm ((coordCenter T).inv_mem hz) ((coordClosure T).inv_mem hu)).eq
  have hzc : z * ⁅c₂, u⁆ = ⁅c₂, u⁆ * z :=
    (coordCenter_comm hz (comm_mem (coordClosure T) hc₂ hu)).eq
  calc ⁅c₁, u⁆ = ⁅z * c₂, u⁆ := by rw [show c₁ = z * c₂ by simp only [z]; group]
    _ = z * (c₂ * u * c₂⁻¹) * (z⁻¹ * u⁻¹) := by simp only [commutatorElement_def]; group
    _ = z * (c₂ * u * c₂⁻¹) * (u⁻¹ * z⁻¹) := by rw [hzu]
    _ = (z * ⁅c₂, u⁆) * z⁻¹ := by simp only [commutatorElement_def]; group
    _ = (⁅c₂, u⁆ * z) * z⁻¹ := by rw [hzc]
    _ = ⁅c₂, u⁆ := by group

private lemma flip_mod_center {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {x w : Fin 5 → U} (hx : x ∈ fourHitSubgroup T) (hw : w ∈ fourHitSubgroup T) (i j : Fin 5) :
    ⁅x j, w i⁆ * ⁅x i, w j⁆⁻¹ ∈ coordCenter T := by
  have hxi := (fourHitSubgroup T).inv_mem hx
  have hxw := (fourHitSubgroup T).mul_mem hxi hw
  let p₁ := (x i)⁻¹
  let p₂ := (x j)⁻¹
  let q₁ := w i
  let q₂ := w j
  have hp₁ : p₁ ∈ coordClosure T := (coordClosure T).inv_mem (coord_mem_closure hx i)
  have hp₂ : p₂ ∈ coordClosure T := (coordClosure T).inv_mem (coord_mem_closure hx j)
  have hq₂ : q₂ ∈ coordClosure T := coord_mem_closure hw j
  have hzp : ⁅p₁, p₂⁆ ∈ coordCenter T := self_comm_mem_center hT hxi i j
  have hzq : ⁅q₁, q₂⁆ ∈ coordCenter T := self_comm_mem_center hT hw i j
  have hzpq : ⁅p₁ * q₁, p₂ * q₂⁆ ∈ coordCenter T := self_comm_mem_center hT hxw i j
  let z₁ := ⁅p₁, p₂⁆⁻¹ * ⁅p₁ * q₁, p₂ * q₂⁆
  have hz₁ : z₁ ∈ coordCenter T := (coordCenter T).mul_mem ((coordCenter T).inv_mem hzp) hzpq
  have hz₂ : ⁅q₁, q₂⁆⁻¹ ∈ coordCenter T := (coordCenter T).inv_mem hzq
  have hc₁ : (p₁⁻¹ * p₂⁻¹) * z₁ = z₁ * (p₁⁻¹ * p₂⁻¹) :=
    (coordCenter_comm hz₁ ((coordClosure T).mul_mem ((coordClosure T).inv_mem hp₁)
      ((coordClosure T).inv_mem hp₂))).symm.eq
  have hc₂ : ⁅p₁⁻¹, q₂⁆ * ⁅q₁, q₂⁆⁻¹ = ⁅q₁, q₂⁆⁻¹ * ⁅p₁⁻¹, q₂⁆ :=
    (coordCenter_comm hz₂ (comm_mem (coordClosure T) ((coordClosure T).inv_mem hp₁) hq₂)).symm.eq
  have hid : ⁅x j, w i⁆ * ⁅x i, w j⁆⁻¹ = z₁ * ⁅q₁, q₂⁆⁻¹ := by
    have h0 : ⁅p₂⁻¹, q₁⁆ = ((p₁⁻¹ * p₂⁻¹) * z₁) * (p₂ * q₂ * p₁ * q₂⁻¹) * ⁅q₁, q₂⁆⁻¹ := by
      simp only [z₁, commutatorElement_def]; group
    have h1 : p₁⁻¹ * p₂⁻¹ * (p₂ * q₂ * p₁ * q₂⁻¹) = ⁅p₁⁻¹, q₂⁆ := by
      simp only [commutatorElement_def]; group
    calc ⁅x j, w i⁆ * ⁅x i, w j⁆⁻¹
        = ⁅p₂⁻¹, q₁⁆ * ⁅p₁⁻¹, q₂⁆⁻¹ := by simp only [p₁, p₂, q₁, q₂, inv_inv]
      _ = (((p₁⁻¹ * p₂⁻¹) * z₁) * (p₂ * q₂ * p₁ * q₂⁻¹) * ⁅q₁, q₂⁆⁻¹) * ⁅p₁⁻¹, q₂⁆⁻¹ := by
          rw [h0]
      _ = (z₁ * (p₁⁻¹ * p₂⁻¹ * (p₂ * q₂ * p₁ * q₂⁻¹)) * ⁅q₁, q₂⁆⁻¹) * ⁅p₁⁻¹, q₂⁆⁻¹ := by
          rw [hc₁]; group
      _ = (z₁ * (⁅p₁⁻¹, q₂⁆ * ⁅q₁, q₂⁆⁻¹)) * ⁅p₁⁻¹, q₂⁆⁻¹ := by rw [h1]; group
      _ = z₁ * ⁅q₁, q₂⁆⁻¹ := by rw [hc₂]; group
  rw [hid]
  exact (coordCenter T).mul_mem hz₁ hz₂

/-- Subgroup of `coordClosure T` commuting modulo `coordCenter T` with `a`. -/
private def czSubgroup (T : Subgroup (Fin 5 → U)) (a : U) : Subgroup U where
  carrier := {u : U | u ∈ coordClosure T ∧ ⁅a, u⁆ ∈ coordCenter T}
  one_mem' := ⟨(coordClosure T).one_mem, by simp⟩
  mul_mem' {u v} hu hv := by
    refine ⟨(coordClosure T).mul_mem hu.1 hv.1, ?_⟩
    have hid : ⁅a, u * v⁆ = ⁅a, u⁆ * (u * ⁅a, v⁆ * u⁻¹) := by
      simp only [commutatorElement_def]; group
    have hfix : u * ⁅a, v⁆ * u⁻¹ = ⁅a, v⁆ := by
      calc u * ⁅a, v⁆ * u⁻¹ = (u * ⁅a, v⁆) * u⁻¹ := rfl
        _ = (⁅a, v⁆ * u) * u⁻¹ := by rw [(coordCenter_comm hv.2 hu.1).symm.eq]
        _ = ⁅a, v⁆ := by group
    rw [hid, hfix]
    exact (coordCenter T).mul_mem hu.2 hv.2
  inv_mem' {u} hu := by
    refine ⟨(coordClosure T).inv_mem hu.1, ?_⟩
    have hid : ⁅a, u⁻¹⁆ = u⁻¹ * ⁅a, u⁆⁻¹ * u := by
      simp only [commutatorElement_def]; group
    have hz : ⁅a, u⁆⁻¹ ∈ coordCenter T := (coordCenter T).inv_mem hu.2
    have hfix : u⁻¹ * ⁅a, u⁆⁻¹ * u = ⁅a, u⁆⁻¹ := by
      calc u⁻¹ * ⁅a, u⁆⁻¹ * u = (u⁻¹ * ⁅a, u⁆⁻¹) * u := rfl
        _ = (⁅a, u⁆⁻¹ * u⁻¹) * u := by
            rw [(coordCenter_comm hz ((coordClosure T).inv_mem hu.1)).symm.eq]
        _ = ⁅a, u⁆⁻¹ := by group
    rw [hid, hfix]
    exact hz

private lemma mem_cz_symm {T : Subgroup (Fin 5 → U)} {a b : U}
    (ha : a ∈ coordClosure T) (hb : b ∈ czSubgroup T a) : a ∈ czSubgroup T b := by
  refine ⟨ha, ?_⟩
  rw [comm_swap_inv b a]
  exact (coordCenter T).inv_mem hb.2

private lemma shifted_comm_mem_center {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    (r i : Fin 5) {h k w : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T)
    (hw : w ∈ fourHitSubgroup T) :
    ⁅h (i - r), k i⁆ ∈ czSubgroup T (w (4 + r)) := by
  have hc_mem : ⁅h (i - r), k i⁆ ∈ coordClosure T :=
    comm_mem (coordClosure T) (coord_mem_closure hh (i - r)) (coord_mem_closure hk i)
  refine ⟨hc_mem, ?_⟩
  have hki := (fourHitSubgroup T).inv_mem hk
  let X := shiftedConj r h k⁻¹
  have hX : X ∈ fourHitSubgroup T := shiftedConj_mem_fourHit hT r hh hki
  have hXi : X i = h (i - r) * (k i)⁻¹ * (h (i - r))⁻¹ := by
    change h (i + -r) * k⁻¹ ((i + -r) + r) * (h (i + -r))⁻¹ = _
    have e1 : i + -r = i - r := by fin_cases i <;> fin_cases r <;> rfl
    have e2 : (i - r) + r = i := by fin_cases i <;> fin_cases r <;> rfl
    rw [e1, e2]
    rfl
  have hX0 : X (4 + r) = (k (4 + r))⁻¹ := by
    change h ((4 + r) + -r) * k⁻¹ (((4 + r) + -r) + r) * (h ((4 + r) + -r))⁻¹ = _
    have e1 : (4 + r) + -r = (4 : Fin 5) := by fin_cases r <;> rfl
    rw [e1, hh.2, one_mul, inv_one, mul_one]
    rfl
  have hf1 := flip_mod_center hT hX hw (4 + r) i
  have hf2 := flip_mod_center hT hki hw (4 + r) i
  rw [hXi, hX0] at hf1
  change ⁅(k i)⁻¹, w (4 + r)⁆ * ⁅(k (4 + r))⁻¹, w i⁆⁻¹ ∈ coordCenter T at hf2
  let z := ⁅h (i - r) * (k i)⁻¹ * (h (i - r))⁻¹, w (4 + r)⁆ * ⁅(k i)⁻¹, w (4 + r)⁆⁻¹
  have hz : z ∈ coordCenter T := by
    have heq : z = (⁅h (i - r) * (k i)⁻¹ * (h (i - r))⁻¹, w (4 + r)⁆ *
        ⁅(k (4 + r))⁻¹, w i⁆⁻¹) * (⁅(k i)⁻¹, w (4 + r)⁆ * ⁅(k (4 + r))⁻¹, w i⁆⁻¹)⁻¹ := by
      simp only [z]; group
    rw [heq]
    exact (coordCenter T).mul_mem hf1 ((coordCenter T).inv_mem hf2)
  have hcomm_ki : k i * z = z * k i := (coordCenter_comm hz (coord_mem_closure hk i)).symm.eq
  have hmain : ⁅⁅k i, h (i - r)⁆, w (4 + r)⁆ = z := by
    let b := (k i)⁻¹
    let c := h (i - r) * (k i)⁻¹ * (h (i - r))⁻¹
    have hcz : ⁅c, w (4 + r)⁆ = z * ⁅b, w (4 + r)⁆ := by simp only [z, b, c]; group
    calc ⁅⁅k i, h (i - r)⁆, w (4 + r)⁆
        = k i * ⁅c, w (4 + r)⁆ * (w (4 + r) * b * (w (4 + r))⁻¹) := by
          simp only [b, c, commutatorElement_def]; group
      _ = (k i * z) * ⁅b, w (4 + r)⁆ * (w (4 + r) * b * (w (4 + r))⁻¹) := by rw [hcz]; group
      _ = z * (k i * ⁅b, w (4 + r)⁆ * (w (4 + r) * b * (w (4 + r))⁻¹)) := by
          rw [hcomm_ki]; group
      _ = z := by simp only [b, commutatorElement_def]; group
  have hmem_ki : ⁅k i, h (i - r)⁆ ∈ czSubgroup T (w (4 + r)) := by
    refine ⟨comm_mem (coordClosure T) (coord_mem_closure hk i) (coord_mem_closure hh (i - r)), ?_⟩
    rw [comm_swap_inv (w (4 + r)) ⁅k i, h (i - r)⁆, hmain]
    exact (coordCenter T).inv_mem hz
  rw [comm_swap_inv (h (i - r)) (k i)]
  exact ((czSubgroup T (w (4 + r))).inv_mem hmem_ki).2

private lemma sq_flip_cz {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (i j : Fin 5)
    (hhi : h i ∈ czSubgroup T ⁅h i, k j⁆) :
    h j ∈ czSubgroup T ⁅h i, k j⁆ := by
  refine ⟨coord_mem_closure hh j, ?_⟩
  have h2 := (fourHitSubgroup T).mul_mem hh hh
  have hsq := flip_mod_center hT h2 hk j i
  change ⁅h i * h i, k j⁆ * ⁅h j * h j, k i⁆⁻¹ ∈ coordCenter T at hsq
  let c := ⁅h j, k i⁆
  have hc : c ∈ coordClosure T :=
    comm_mem (coordClosure T) (coord_mem_closure hh j) (coord_mem_closure hk i)
  let z₀ := ⁅h i, k j⁆ * c⁻¹
  have hz₀ : z₀ ∈ coordCenter T := flip_mod_center hT hh hk j i
  have hhi_u : h i ∈ coordClosure T := coord_mem_closure hh i
  have hhj_u : h j ∈ coordClosure T := coord_mem_closure hh j
  have hsq_id : ∀ a b : U, ⁅a * a, b⁆ = ⁅a, ⁅a, b⁆⁆ * (⁅a, b⁆ * ⁅a, b⁆) := fun a b ↦ by
    simp only [commutatorElement_def]; group
  have heq_ic : ⁅h i, ⁅h i, k j⁆⁆ = ⁅h i, c⁆ := by
    have h1 : ⁅⁅h i, k j⁆, h i⁆ = ⁅c, h i⁆ := comm_eq_of_div_mem_center hc hhi_u hz₀
    rw [comm_swap_inv (h i) ⁅h i, k j⁆, h1, ← comm_swap_inv (h i) c]
  have heq_jc : ⁅h j, ⁅h i, k j⁆⁆ = ⁅h j, c⁆ := by
    have h1 : ⁅⁅h i, k j⁆, h j⁆ = ⁅c, h j⁆ := comm_eq_of_div_mem_center hc hhj_u hz₀
    rw [comm_swap_inv (h j) ⁅h i, k j⁆, h1, ← comm_swap_inv (h j) c]
  have hprod_z0 : ⁅h i, k j⁆ * ⁅h i, k j⁆ = (z₀ * z₀) * (c * c) := by
    have h1 : ⁅h i, k j⁆ = z₀ * c := by simp only [z₀]; group
    have h2' : c * z₀ = z₀ * c := (coordCenter_comm hz₀ hc).symm.eq
    calc ⁅h i, k j⁆ * ⁅h i, k j⁆ = z₀ * (c * z₀) * c := by rw [h1]; group
      _ = (z₀ * z₀) * (c * c) := by rw [h2']; group
  have hz₀_sq : z₀ * z₀ ∈ coordCenter T := (coordCenter T).mul_mem hz₀ hz₀
  have hcomm_zsq : ⁅h i, c⁆ * (z₀ * z₀) = (z₀ * z₀) * ⁅h i, c⁆ :=
    (coordCenter_comm hz₀_sq (comm_mem (coordClosure T) hhi_u hc)).symm.eq
  have hdiff : (z₀ * z₀) * ⁅h i, c⁆ * ⁅h j, c⁆⁻¹ ∈ coordCenter T := by
    have heq : ⁅h i * h i, k j⁆ * ⁅h j * h j, k i⁆⁻¹ = (z₀ * z₀) * ⁅h i, c⁆ * ⁅h j, c⁆⁻¹ := by
      calc ⁅h i * h i, k j⁆ * ⁅h j * h j, k i⁆⁻¹
          = (⁅h i, ⁅h i, k j⁆⁆ * (⁅h i, k j⁆ * ⁅h i, k j⁆)) *
              (⁅h j, c⁆ * (c * c))⁻¹ := by rw [hsq_id (h i) (k j), hsq_id (h j) (k i)]
        _ = (⁅h i, c⁆ * (z₀ * z₀)) * (c * c) * ((c * c)⁻¹ * ⁅h j, c⁆⁻¹) := by
            rw [heq_ic, hprod_z0]; group
        _ = (z₀ * z₀) * ⁅h i, c⁆ * ⁅h j, c⁆⁻¹ := by rw [hcomm_zsq]; group
    rwa [← heq]
  have hic_z : ⁅h i, c⁆ ∈ coordCenter T := by
    rw [← heq_ic, comm_swap_inv (h i) ⁅h i, k j⁆]
    exact (coordCenter T).inv_mem hhi.2
  have hjc_inv : ⁅h j, c⁆⁻¹ ∈ coordCenter T := by
    have heq : ⁅h j, c⁆⁻¹ = ((z₀ * z₀) * ⁅h i, c⁆)⁻¹ * ((z₀ * z₀) * ⁅h i, c⁆ * ⁅h j, c⁆⁻¹) := by
      group
    rw [heq]
    exact (coordCenter T).mul_mem
      ((coordCenter T).inv_mem ((coordCenter T).mul_mem hz₀_sq hic_z)) hdiff
  have hid : ⁅⁅h i, k j⁆, h j⁆ = ⁅h j, c⁆⁻¹ := by
    rw [comm_swap_inv ⁅h i, k j⁆ (h j), heq_jc]
  rw [hid]
  exact hjc_inv

private lemma stage1_pair_01 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    h m ∈ czSubgroup T ⁅h 0, k 1⁆ := by
  have hm0 : h 0 ∈ czSubgroup T ⁅h 0, k 1⁆ :=
    mem_cz_symm (coord_mem_closure hh 0) (shifted_comm_mem_center hT 1 1 hh hk hh)
  have hm3 : h 3 ∈ czSubgroup T ⁅h 0, k 1⁆ := by
    have h10 := shifted_comm_mem_center hT 4 0 hk hh hh
    change ⁅k 1, h 0⁆ ∈ czSubgroup T (h 3) at h10
    have h01 : ⁅h 0, k 1⁆ ∈ czSubgroup T (h 3) := by
      rw [comm_swap_inv (h 0) (k 1)]; exact (czSubgroup T (h 3)).inv_mem h10
    exact mem_cz_symm (coord_mem_closure hh 3) h01
  have hm1 : h 1 ∈ czSubgroup T ⁅h 0, k 1⁆ := sq_flip_cz hT hh hk 0 1 hm0
  have hm2 : h 2 ∈ czSubgroup T ⁅h 0, k 1⁆ := by
    have he3 := (four_hit_norms hT hh).2.2.1
    have h2eq : h 2 = (h 0 * h 3 * h 1)⁻¹ := eq_inv_of_mul_eq_one_right he3
    rw [h2eq]
    exact (czSubgroup T ⁅h 0, k 1⁆).inv_mem
      ((czSubgroup T ⁅h 0, k 1⁆).mul_mem ((czSubgroup T ⁅h 0, k 1⁆).mul_mem hm0 hm3) hm1)
  fin_cases m
  · exact hm0
  · exact hm1
  · exact hm2
  · exact hm3
  · change h 4 ∈ czSubgroup T ⁅h 0, k 1⁆
    rw [hh.2]
    exact (czSubgroup T ⁅h 0, k 1⁆).one_mem

private lemma stage1_pair_23 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    h m ∈ czSubgroup T ⁅h 2, k 3⁆ := by
  have hm0 : h 0 ∈ czSubgroup T ⁅h 2, k 3⁆ :=
    mem_cz_symm (coord_mem_closure hh 0) (shifted_comm_mem_center hT 1 3 hh hk hh)
  have hm3 : h 3 ∈ czSubgroup T ⁅h 2, k 3⁆ := by
    have h32 := shifted_comm_mem_center hT 4 2 hk hh hh
    change ⁅k 3, h 2⁆ ∈ czSubgroup T (h 3) at h32
    have h23 : ⁅h 2, k 3⁆ ∈ czSubgroup T (h 3) := by
      rw [comm_swap_inv (h 2) (k 3)]; exact (czSubgroup T (h 3)).inv_mem h32
    exact mem_cz_symm (coord_mem_closure hh 3) h23
  have hm2 : h 2 ∈ czSubgroup T ⁅h 2, k 3⁆ := by
    have hflip1 : ⁅h 3, k 2⁆ * ⁅h 2, k 3⁆⁻¹ ∈ coordCenter T := flip_mod_center hT hh hk 2 3
    have h32_3 : h 3 ∈ czSubgroup T ⁅h 3, k 2⁆ := by
      refine ⟨coord_mem_closure hh 3, ?_⟩
      rw [comm_eq_of_div_mem_center
        (comm_mem (coordClosure T) (coord_mem_closure hh 2) (coord_mem_closure hk 3))
        (coord_mem_closure hh 3) hflip1]
      exact hm3.2
    have h32_2 := sq_flip_cz hT hh hk 3 2 h32_3
    have hflip2 : ⁅h 2, k 3⁆ * ⁅h 3, k 2⁆⁻¹ ∈ coordCenter T := flip_mod_center hT hh hk 3 2
    refine ⟨coord_mem_closure hh 2, ?_⟩
    rw [comm_eq_of_div_mem_center
      (comm_mem (coordClosure T) (coord_mem_closure hh 3) (coord_mem_closure hk 2))
      (coord_mem_closure hh 2) hflip2]
    exact h32_2.2
  have hm1 : h 1 ∈ czSubgroup T ⁅h 2, k 3⁆ := by
    have he4 := (four_hit_norms hT hh).2.2.2
    have h1eq : h 1 = (h 0 * h 3 * h 2)⁻¹ := eq_inv_of_mul_eq_one_right he4
    rw [h1eq]
    exact (czSubgroup T ⁅h 2, k 3⁆).inv_mem
      ((czSubgroup T ⁅h 2, k 3⁆).mul_mem ((czSubgroup T ⁅h 2, k 3⁆).mul_mem hm0 hm3) hm2)
  fin_cases m
  · exact hm0
  · exact hm1
  · exact hm2
  · exact hm3
  · change h 4 ∈ czSubgroup T ⁅h 2, k 3⁆
    rw [hh.2]
    exact (czSubgroup T ⁅h 2, k 3⁆).one_mem

private lemma stage1_pair_12 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    h m ∈ czSubgroup T ⁅h 1, k 2⁆ := by
  let t := ⁅h, rhoPow 1 k⁆
  have ht : t ∈ T := comm_mem T hh.1 (rhoPow_mem hT 1 hk.1)
  have hnorm := hT.2 t ht 1 (by decide)
  have ht3 : t 3 = 1 := by change ⁅h 3, k 4⁆ = 1; simp [hk.2]
  have ht4 : t 4 = 1 := by change ⁅h 4, k 0⁆ = 1; simp [hh.2]
  change ⁅h 0, k 1⁆ * ⁅h 1, k 2⁆ * ⁅h 2, k 3⁆ * t 3 * t 4 = 1 at hnorm
  have hq4 : ⁅h 0, k 1⁆ * ⁅h 1, k 2⁆ * ⁅h 2, k 3⁆ = 1 := by
    simpa [ht3, ht4] using hnorm
  have h12eq : ⁅h 1, k 2⁆ = ⁅h 0, k 1⁆⁻¹ * ⁅h 2, k 3⁆⁻¹ := by
    calc ⁅h 1, k 2⁆
        = ⁅h 0, k 1⁆⁻¹ * (⁅h 0, k 1⁆ * ⁅h 1, k 2⁆ * ⁅h 2, k 3⁆) * ⁅h 2, k 3⁆⁻¹ := by group
      _ = ⁅h 0, k 1⁆⁻¹ * ⁅h 2, k 3⁆⁻¹ := by rw [hq4]; group
  have hc01 : ⁅h 0, k 1⁆ ∈ czSubgroup T (h m) :=
    mem_cz_symm (comm_mem (coordClosure T) (coord_mem_closure hh 0) (coord_mem_closure hk 1))
      (stage1_pair_01 hT hh hk m)
  have hc23 : ⁅h 2, k 3⁆ ∈ czSubgroup T (h m) :=
    mem_cz_symm (comm_mem (coordClosure T) (coord_mem_closure hh 2) (coord_mem_closure hk 3))
      (stage1_pair_23 hT hh hk m)
  have hc12 : ⁅h 1, k 2⁆ ∈ czSubgroup T (h m) := by
    rw [h12eq]
    exact (czSubgroup T (h m)).mul_mem ((czSubgroup T (h m)).inv_mem hc01)
      ((czSubgroup T (h m)).inv_mem hc23)
  exact mem_cz_symm (coord_mem_closure hh m) hc12

/-- Forward `σ`-step transfer on `(i, j) ↦ (2*i + 1, 2*j + 1)` with zero unification search. -/
private lemma sigma_step_center {i j : Fin 5}
    (H : ∀ {T : Subgroup (Fin 5 → U)}, IsFiveNormWreathBase T →
      ∀ {h k : Fin 5 → U}, h ∈ fourHitSubgroup T → k ∈ fourHitSubgroup T →
      ∀ m : Fin 5, ⁅⁅h i, k j⁆, h m⁆ ∈ coordCenter T)
    {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    ⁅⁅h (2 * i + 1), k (2 * j + 1)⁆, h m⁆ ∈ coordCenter T := by
  have hz := H (sigmaSubgroup_isFiveNorm hT) (sigma_mem_fourHit hh) (sigma_mem_fourHit hk)
    (3 * (m - 1))
  have heq : sigmaMap h (3 * (m - 1)) = h m := by fin_cases m <;> rfl
  change ⁅⁅h (2 * i + 1), k (2 * j + 1)⁆, sigmaMap h (3 * (m - 1))⁆ ∈
    coordCenter (sigmaSubgroup T) at hz
  rw [heq] at hz
  exact sigma_coordCenter_le hz

private lemma s1_01 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    ⁅⁅h 0, k 1⁆, h m⁆ ∈ coordCenter T := (stage1_pair_01 hT hh hk m).2

private lemma s1_13 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    ⁅⁅h 1, k 3⁆, h m⁆ ∈ coordCenter T := sigma_step_center (@s1_01 U _) hT hh hk m

private lemma s1_32 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    ⁅⁅h 3, k 2⁆, h m⁆ ∈ coordCenter T := sigma_step_center (@s1_13 U _) hT hh hk m

private lemma s1_20 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    ⁅⁅h 2, k 0⁆, h m⁆ ∈ coordCenter T := sigma_step_center (@s1_32 U _) hT hh hk m

private lemma s1_23 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    ⁅⁅h 2, k 3⁆, h m⁆ ∈ coordCenter T := (stage1_pair_23 hT hh hk m).2

private lemma s1_02 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    ⁅⁅h 0, k 2⁆, h m⁆ ∈ coordCenter T := sigma_step_center (@s1_23 U _) hT hh hk m

private lemma s1_10 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    ⁅⁅h 1, k 0⁆, h m⁆ ∈ coordCenter T := sigma_step_center (@s1_02 U _) hT hh hk m

private lemma s1_31 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    ⁅⁅h 3, k 1⁆, h m⁆ ∈ coordCenter T := sigma_step_center (@s1_10 U _) hT hh hk m

private lemma s1_12 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    ⁅⁅h 1, k 2⁆, h m⁆ ∈ coordCenter T := (stage1_pair_12 hT hh hk m).2

private lemma s1_30 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    ⁅⁅h 3, k 0⁆, h m⁆ ∈ coordCenter T := sigma_step_center (@s1_12 U _) hT hh hk m

private lemma s1_21 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    ⁅⁅h 2, k 1⁆, h m⁆ ∈ coordCenter T := sigma_step_center (@s1_30 U _) hT hh hk m

private lemma s1_03 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    ⁅⁅h 0, k 3⁆, h m⁆ ∈ coordCenter T := sigma_step_center (@s1_21 U _) hT hh hk m

private lemma stage1_off_diag {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T)
    (i j m : Fin 5) (hij : i ≠ j) :
    ⁅⁅h i, k j⁆, h m⁆ ∈ coordCenter T := by
  (fin_cases i <;> fin_cases j) <;> dsimp only
  · exact absurd rfl hij
  · exact s1_01 hT hh hk m
  · exact s1_02 hT hh hk m
  · exact s1_03 hT hh hk m
  · simp [hk.2]
  · exact s1_10 hT hh hk m
  · exact absurd rfl hij
  · exact s1_12 hT hh hk m
  · exact s1_13 hT hh hk m
  · simp [hk.2]
  · exact s1_20 hT hh hk m
  · exact s1_21 hT hh hk m
  · exact absurd rfl hij
  · exact s1_23 hT hh hk m
  · simp [hk.2]
  · exact s1_30 hT hh hk m
  · exact s1_31 hT hh hk m
  · exact s1_32 hT hh hk m
  · exact absurd rfl hij
  · simp [hk.2]
  · simp [hh.2]
  · simp [hh.2]
  · simp [hh.2]
  · simp [hh.2]
  · exact absurd rfl hij

private lemma comm_mul_right_cz {T : Subgroup (Fin 5 → U)} {a b₁ b₂ u : U}
    (ha : a ∈ coordClosure T) (hb₁ : b₁ ∈ coordClosure T) (hb₂ : b₂ ∈ coordClosure T)
    (hu : u ∈ coordClosure T)
    (hconj : ⁅⁅a, b₂⁆, b₁⁆ ∈ coordCenter T)
    (hc₁ : ⁅a, b₁⁆ ∈ czSubgroup T u) (hc₂ : ⁅a, b₂⁆ ∈ czSubgroup T u) :
    ⁅a, b₁ * b₂⁆ ∈ czSubgroup T u := by
  have hid : ⁅a, b₁ * b₂⁆ = ⁅a, b₁⁆ * (b₁ * ⁅a, b₂⁆ * b₁⁻¹) := by
    simp only [commutatorElement_def]; group
  rw [hid]
  refine (czSubgroup T u).mul_mem hc₁ ?_
  have hc₂_u : ⁅a, b₂⁆ ∈ coordClosure T := comm_mem (coordClosure T) ha hb₂
  have hdiv : (b₁ * ⁅a, b₂⁆ * b₁⁻¹) * ⁅a, b₂⁆⁻¹ ∈ coordCenter T := by
    rw [conj_mul_inv_eq_comm b₁ ⁅a, b₂⁆, comm_swap_inv b₁ ⁅a, b₂⁆]
    exact (coordCenter T).inv_mem hconj
  refine ⟨(coordClosure T).mul_mem ((coordClosure T).mul_mem hb₁ hc₂_u)
    ((coordClosure T).inv_mem hb₁), ?_⟩
  have h1 : ⁅b₁ * ⁅a, b₂⁆ * b₁⁻¹, u⁆ = ⁅⁅a, b₂⁆, u⁆ :=
    comm_eq_of_div_mem_center hc₂_u hu hdiv
  rw [comm_swap_inv u (b₁ * ⁅a, b₂⁆ * b₁⁻¹), h1, ← comm_swap_inv u ⁅a, b₂⁆]
  exact hc₂.2

private lemma s1_00 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    ⁅⁅h 0, k 0⁆, h m⁆ ∈ coordCenter T := by
  have hk_off : ∀ s r : Fin 5, s ≠ 0 → ⁅⁅h 0, k s⁆, k r⁆ ∈ coordCenter T := by
    intro s r hs
    have hswap : ⁅⁅k s, h 0⁆, k r⁆ ∈ coordCenter T :=
      stage1_off_diag hT hk hh s 0 r hs
    have hmem : k r ∈ czSubgroup T ⁅k s, h 0⁆ := ⟨coord_mem_closure hk r, hswap⟩
    have hsym := mem_cz_symm
      (comm_mem (coordClosure T) (coord_mem_closure hk s) (coord_mem_closure hh 0)) hmem
    have hinv := (czSubgroup T (k r)).inv_mem hsym
    rw [← comm_swap_inv (h 0) (k s)] at hinv
    exact (mem_cz_symm (coord_mem_closure hk r) hinv).2
  have hh_off : ∀ s : Fin 5, s ≠ 0 → ⁅h 0, k s⁆ ∈ czSubgroup T (h m) := fun s hs ↦
    mem_cz_symm (comm_mem (coordClosure T) (coord_mem_closure hh 0) (coord_mem_closure hk s))
      ⟨coord_mem_closure hh m, stage1_off_diag hT hh hk 0 s m hs.symm⟩
  have hk_cz : ∀ s r : Fin 5, s ≠ 0 → ⁅h 0, k s⁆ ∈ czSubgroup T (k r) := fun s r hs ↦
    mem_cz_symm (comm_mem (coordClosure T) (coord_mem_closure hh 0) (coord_mem_closure hk s))
      ⟨coord_mem_closure hk r, hk_off s r hs⟩
  have h12_hm : ⁅h 0, k 1 * k 2⁆ ∈ czSubgroup T (h m) :=
    comm_mul_right_cz (coord_mem_closure hh 0) (coord_mem_closure hk 1) (coord_mem_closure hk 2)
      (coord_mem_closure hh m) (hk_off 2 1 (by decide)) (hh_off 1 (by decide))
      (hh_off 2 (by decide))
  have h12_k3 : ⁅h 0, k 1 * k 2⁆ ∈ czSubgroup T (k 3) :=
    comm_mul_right_cz (coord_mem_closure hh 0) (coord_mem_closure hk 1) (coord_mem_closure hk 2)
      (coord_mem_closure hk 3) (hk_off 2 1 (by decide)) (hk_cz 1 3 (by decide))
      (hk_cz 2 3 (by decide))
  have h12_k0 : ⁅h 0, k 1 * k 2⁆ ∈ czSubgroup T (k 0) :=
    comm_mul_right_cz (coord_mem_closure hh 0) (coord_mem_closure hk 1) (coord_mem_closure hk 2)
      (coord_mem_closure hk 0) (hk_off 2 1 (by decide)) (hk_cz 1 0 (by decide))
      (hk_cz 2 0 (by decide))
  have h312_hm : ⁅h 0, k 3 * (k 1 * k 2)⁆ ∈ czSubgroup T (h m) :=
    comm_mul_right_cz (coord_mem_closure hh 0) (coord_mem_closure hk 3)
      ((coordClosure T).mul_mem (coord_mem_closure hk 1) (coord_mem_closure hk 2))
      (coord_mem_closure hh m) (mem_cz_symm (coord_mem_closure hk 3) h12_k3).2
      (hh_off 3 (by decide)) h12_hm
  have h312_k0 : ⁅h 0, k 3 * (k 1 * k 2)⁆ ∈ czSubgroup T (k 0) :=
    comm_mul_right_cz (coord_mem_closure hh 0) (coord_mem_closure hk 3)
      ((coordClosure T).mul_mem (coord_mem_closure hk 1) (coord_mem_closure hk 2))
      (coord_mem_closure hk 0) (mem_cz_symm (coord_mem_closure hk 3) h12_k3).2
      (hk_cz 3 0 (by decide)) h12_k0
  have he3_k : k 0 * (k 3 * (k 1 * k 2)) = 1 := by
    calc k 0 * (k 3 * (k 1 * k 2)) = k 0 * k 3 * k 1 * k 2 := by group
      _ = 1 := (four_hit_norms hT hk).2.2.1
  let b := k 3 * (k 1 * k 2)
  have hb_u : b ∈ coordClosure T :=
    (coordClosure T).mul_mem (coord_mem_closure hk 3)
      ((coordClosure T).mul_mem (coord_mem_closure hk 1) (coord_mem_closure hk 2))
  have hexp : 1 = ⁅h 0, k 0⁆ * (k 0 * ⁅h 0, b⁆ * (k 0)⁻¹) := by
    calc (1 : U) = ⁅h 0, 1⁆ := by simp
      _ = ⁅h 0, k 0 * b⁆ := by rw [he3_k]
      _ = ⁅h 0, k 0⁆ * (k 0 * ⁅h 0, b⁆ * (k 0)⁻¹) := by simp only [commutatorElement_def]; group
  have hconj_mem : k 0 * ⁅h 0, b⁆ * (k 0)⁻¹ ∈ czSubgroup T (h m) := by
    have hc_u : ⁅h 0, b⁆ ∈ coordClosure T := comm_mem (coordClosure T) (coord_mem_closure hh 0) hb_u
    have hdiv : (k 0 * ⁅h 0, b⁆ * (k 0)⁻¹) * ⁅h 0, b⁆⁻¹ ∈ coordCenter T := by
      rw [conj_mul_inv_eq_comm (k 0) ⁅h 0, b⁆]
      exact h312_k0.2
    refine ⟨(coordClosure T).mul_mem ((coordClosure T).mul_mem (coord_mem_closure hk 0) hc_u)
      ((coordClosure T).inv_mem (coord_mem_closure hk 0)), ?_⟩
    have h1 := comm_eq_of_div_mem_center hc_u (coord_mem_closure hh m) hdiv
    rw [comm_swap_inv (h m) (k 0 * ⁅h 0, b⁆ * (k 0)⁻¹), h1, ← comm_swap_inv (h m) ⁅h 0, b⁆]
    exact h312_hm.2
  have h00_eq : ⁅h 0, k 0⁆ = (k 0 * ⁅h 0, b⁆ * (k 0)⁻¹)⁻¹ :=
    eq_inv_of_mul_eq_one_left hexp.symm
  have h00_cz : ⁅h 0, k 0⁆ ∈ czSubgroup T (h m) := by
    rw [h00_eq]
    exact (czSubgroup T (h m)).inv_mem hconj_mem
  exact (mem_cz_symm (coord_mem_closure hh m) h00_cz).2

private lemma s1_11 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    ⁅⁅h 1, k 1⁆, h m⁆ ∈ coordCenter T := sigma_step_center (@s1_00 U _) hT hh hk m

private lemma s1_33 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    ⁅⁅h 3, k 3⁆, h m⁆ ∈ coordCenter T := sigma_step_center (@s1_11 U _) hT hh hk m

private lemma s1_22 {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (m : Fin 5) :
    ⁅⁅h 2, k 2⁆, h m⁆ ∈ coordCenter T := sigma_step_center (@s1_33 U _) hT hh hk m

private lemma stage1_all {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T)
    (i j m : Fin 5) :
    ⁅⁅h i, k j⁆, h m⁆ ∈ coordCenter T := by
  by_cases hij : i = j
  · subst hij
    fin_cases i <;> dsimp only
    · exact s1_00 hT hh hk m
    · exact s1_11 hT hh hk m
    · exact s1_22 hT hh hk m
    · exact s1_33 hT hh hk m
    · simp [hh.2]
  · exact stage1_off_diag hT hh hk i j m hij

private lemma stage2_jacobi_symm {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T)
    (i j m : Fin 5) :
    ⁅⁅h i, k j⁆, h m⁆ = ⁅⁅h m, k j⁆, h i⁆ := by
  let x := h i
  let y := k j
  let z := h m
  have hx_u : x ∈ coordClosure T := coord_mem_closure hh i
  have hy_u : y ∈ coordClosure T := coord_mem_closure hk j
  have hz_u : z ∈ coordClosure T := coord_mem_closure hh m
  have hhw : (x * ⁅⁅x⁻¹, y⁆, z⁆ * x⁻¹) * (z * ⁅⁅z⁻¹, x⁆, y⁆ * z⁻¹) *
      (y * ⁅⁅y⁻¹, z⁆, x⁆ * y⁻¹) = 1 := by
    simp only [commutatorElement_def]; group
  have hzx_z : ⁅z⁻¹, x⁆ ∈ coordCenter T := by
    have h1 : ⁅z, x⁆ ∈ coordCenter T := self_comm_mem_center hT hh m i
    have hid : z * ⁅z⁻¹, x⁆ * z⁻¹ = ⁅z, x⁆⁻¹ := by simp only [commutatorElement_def]; group
    have hfix : ⁅z⁻¹, x⁆ = ⁅z, x⁆⁻¹ := by
      calc ⁅z⁻¹, x⁆ = z⁻¹ * (z * ⁅z⁻¹, x⁆ * z⁻¹) * z := by group
        _ = (z⁻¹ * ⁅z, x⁆⁻¹) * z := by rw [hid]
        _ = (⁅z, x⁆⁻¹ * z⁻¹) * z := by
            rw [(coordCenter_comm ((coordCenter T).inv_mem h1)
              ((coordClosure T).inv_mem hz_u)).symm.eq]
        _ = ⁅z, x⁆⁻¹ := by group
    rw [hfix]
    exact (coordCenter T).inv_mem h1
  have hmid : z * ⁅⁅z⁻¹, x⁆, y⁆ * z⁻¹ = 1 := by
    have h0 : ⁅⁅z⁻¹, x⁆, y⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (coordCenter_comm hzx_z hy_u).eq
    rw [h0]; group
  have hdiv1 : ⁅x⁻¹, y⁆ * (⁅x, y⁆⁻¹)⁻¹ ∈ coordCenter T := by
    have hid : ⁅x⁻¹, y⁆ * (⁅x, y⁆⁻¹)⁻¹ = ⁅x⁻¹, ⁅x, y⁆⁻¹⁆ := by
      simp only [commutatorElement_def]; group
    have hc_u : ⁅x, y⁆ ∈ coordClosure T := comm_mem (coordClosure T) hx_u hy_u
    have hx_cz : x ∈ czSubgroup T ⁅x, y⁆ := ⟨hx_u, stage1_all hT hh hk i j i⟩
    have hxi_cz : x⁻¹ ∈ czSubgroup T ⁅x, y⁆ := (czSubgroup T ⁅x, y⁆).inv_mem hx_cz
    have hc_cz : ⁅x, y⁆⁻¹ ∈ czSubgroup T x⁻¹ :=
      (czSubgroup T x⁻¹).inv_mem (mem_cz_symm hc_u hxi_cz)
    rw [hid]
    exact hc_cz.2
  have hxy_z : ⁅⁅x, y⁆, z⁆ ∈ coordCenter T := stage1_all hT hh hk i j m
  have hinv_c : ⁅⁅x, y⁆⁻¹, z⁆ = ⁅⁅x, y⁆, z⁆⁻¹ := by
    let c := ⁅x, y⁆
    have hc_u : c ∈ coordClosure T := comm_mem (coordClosure T) hx_u hy_u
    have hid : c * ⁅c⁻¹, z⁆ * c⁻¹ = ⁅c, z⁆⁻¹ := by simp only [commutatorElement_def]; group
    calc ⁅c⁻¹, z⁆ = c⁻¹ * (c * ⁅c⁻¹, z⁆ * c⁻¹) * c := by group
      _ = (c⁻¹ * ⁅c, z⁆⁻¹) * c := by rw [hid]
      _ = (⁅c, z⁆⁻¹ * c⁻¹) * c := by
          rw [(coordCenter_comm ((coordCenter T).inv_mem hxy_z)
            ((coordClosure T).inv_mem hc_u)).symm.eq]
      _ = ⁅c, z⁆⁻¹ := by group
  have hfirst : x * ⁅⁅x⁻¹, y⁆, z⁆ * x⁻¹ = ⁅⁅x, y⁆, z⁆⁻¹ := by
    rw [comm_eq_of_div_mem_center ((coordClosure T).inv_mem (comm_mem (coordClosure T) hx_u hy_u))
      hz_u hdiv1, hinv_c]
    calc x * ⁅⁅x, y⁆, z⁆⁻¹ * x⁻¹ = (x * ⁅⁅x, y⁆, z⁆⁻¹) * x⁻¹ := rfl
      _ = (⁅⁅x, y⁆, z⁆⁻¹ * x) * x⁻¹ := by
          rw [(coordCenter_comm ((coordCenter T).inv_mem hxy_z) hx_u).symm.eq]
      _ = ⁅⁅x, y⁆, z⁆⁻¹ := by group
  have hdiv3 : ⁅y⁻¹, z⁆ * ⁅z, y⁆⁻¹ ∈ coordCenter T := by
    have hid : ⁅y⁻¹, z⁆ * ⁅z, y⁆⁻¹ = ⁅y⁻¹, ⁅y, z⁆⁻¹⁆ := by
      simp only [commutatorElement_def]; group
    have hc_u : ⁅y, z⁆ ∈ coordClosure T := comm_mem (coordClosure T) hy_u hz_u
    have hy_cz : y ∈ czSubgroup T ⁅y, z⁆ := ⟨hy_u, stage1_all hT hk hh j m j⟩
    have hyi_cz : y⁻¹ ∈ czSubgroup T ⁅y, z⁆ := (czSubgroup T ⁅y, z⁆).inv_mem hy_cz
    have hc_cz : ⁅y, z⁆⁻¹ ∈ czSubgroup T y⁻¹ :=
      (czSubgroup T y⁻¹).inv_mem (mem_cz_symm hc_u hyi_cz)
    rw [hid]
    exact hc_cz.2
  have hzy_x : ⁅⁅z, y⁆, x⁆ ∈ coordCenter T := stage1_all hT hh hk m j i
  have hthird : y * ⁅⁅y⁻¹, z⁆, x⁆ * y⁻¹ = ⁅⁅z, y⁆, x⁆ := by
    rw [comm_eq_of_div_mem_center (comm_mem (coordClosure T) hz_u hy_u) hx_u hdiv3]
    calc y * ⁅⁅z, y⁆, x⁆ * y⁻¹ = (y * ⁅⁅z, y⁆, x⁆) * y⁻¹ := rfl
      _ = (⁅⁅z, y⁆, x⁆ * y) * y⁻¹ := by rw [(coordCenter_comm hzy_x hy_u).symm.eq]
      _ = ⁅⁅z, y⁆, x⁆ := by group
  rw [hfirst, hmid, hthird, mul_one] at hhw
  exact eq_of_inv_mul_eq_one hhw

private lemma stage2_diag_zero {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) :
    ⁅⁅h 0, k 0⁆, h 0⁆ = 1 := by
  have hB021 : ⁅⁅h 0, k 2⁆, h 1⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (four_hit_T1_201 hT hh hk hh).eq
  have hB120 : ⁅⁅h 1, k 2⁆, h 0⁆ = 1 := (stage2_jacobi_symm hT hh hk 1 2 0).trans hB021
  have hB210 : ⁅⁅h 2, k 1⁆, h 0⁆ = 1 := by rw [four_hit_flip_12 hT hh hk]; exact hB120
  have hc320 : Commute ⁅h 3, k 2⁆ (h 0) := by
    rw [comm_swap_inv (h 3) (k 2)]
    exact (four_hit_T1_320 hT hk hh hh).inv_left
  have hq1 : ⁅h 1, k 0⁆ * ⁅h 2, k 1⁆ * ⁅h 3, k 2⁆ = 1 := by
    let t := ⁅rhoPow 1 h, k⁆
    have ht : t ∈ T := comm_mem T (rhoPow_mem hT 1 hh.1) hk.1
    have hn := hT.2 t ht 1 (by decide)
    have ht3 : t 3 = 1 := by change ⁅h 4, k 3⁆ = 1; simp [hh.2]
    have ht4 : t 4 = 1 := by change ⁅h 0, k 4⁆ = 1; simp [hk.2]
    change ⁅h 1, k 0⁆ * ⁅h 2, k 1⁆ * ⁅h 3, k 2⁆ * t 3 * t 4 = 1 at hn
    simpa [ht3, ht4] using hn
  have hB100 : ⁅⁅h 1, k 0⁆, h 0⁆ = 1 := by
    have hc210 : Commute ⁅h 2, k 1⁆ (h 0) := commutatorElement_eq_one_iff_mul_comm.mp hB210
    have h10eq : ⁅h 1, k 0⁆ = (⁅h 2, k 1⁆ * ⁅h 3, k 2⁆)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by simpa only [mul_assoc] using hq1)
    rw [h10eq]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (hc210.mul_left hc320).inv_left.eq
  have hc013 : Commute ⁅h 0, k 1⁆ (h 3) := by
    rw [comm_swap_inv (h 0) (k 1)]
    exact (four_hit_T1_013 hT hk hh hh).inv_left
  have hB013 : ⁅⁅h 0, k 1⁆, h 3⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr hc013.eq
  have hB310 : ⁅⁅h 3, k 1⁆, h 0⁆ = 1 := (stage2_jacobi_symm hT hh hk 3 1 0).trans hB013
  have hq2 : ⁅h 0, k 3⁆ * ⁅h 3, k 1⁆ * ⁅h 2, k 0⁆ = 1 := by
    let t := ⁅h, rhoPow 3 k⁆
    have ht : t ∈ T := comm_mem T hh.1 (rhoPow_mem hT 3 hk.1)
    have hn := norm_at hT ht 0 3 (by decide)
    have ht1 : t 1 = 1 := by change ⁅h 1, k 4⁆ = 1; simp [hk.2]
    have ht4 : t 4 = 1 := by change ⁅h 4, k 2⁆ = 1; simp [hh.2]
    have hn' : ⁅h 0, k 3⁆ * ⁅h 3, k 1⁆ * t 1 * t 4 * ⁅h 2, k 0⁆ = 1 := hn
    simpa [ht1, ht4] using hn'
  have hcomm_mul_l : ∀ a b : U, a ∈ coordClosure T → ⁅b, h 0⁆ ∈ coordCenter T →
      ⁅a * b, h 0⁆ = ⁅a, h 0⁆ * ⁅b, h 0⁆ := by
    intro a b ha hbz
    have hid : ⁅a * b, h 0⁆ = (a * ⁅b, h 0⁆ * a⁻¹) * ⁅a, h 0⁆ := by
      simp only [commutatorElement_def]; group
    have hfix : a * ⁅b, h 0⁆ * a⁻¹ = ⁅b, h 0⁆ := by
      calc a * ⁅b, h 0⁆ * a⁻¹ = (a * ⁅b, h 0⁆) * a⁻¹ := rfl
        _ = (⁅b, h 0⁆ * a) * a⁻¹ := by rw [(coordCenter_comm hbz ha).symm.eq]
        _ = ⁅b, h 0⁆ := by group
    rw [hid, hfix,
      (coordCenter_comm hbz (comm_mem (coordClosure T) ha (coord_mem_closure hh 0))).eq]
  have hB32_prod : ⁅⁅h 3, k 0⁆, h 0⁆ * ⁅⁅h 2, k 0⁆, h 0⁆ = 1 := by
    have h1 : ⁅⁅h 0, k 3⁆ * ⁅h 3, k 1⁆ * ⁅h 2, k 0⁆, h 0⁆ = 1 := by rw [hq2]; simp
    have ha1 : ⁅h 0, k 3⁆ ∈ coordClosure T :=
      comm_mem (coordClosure T) (coord_mem_closure hh 0) (coord_mem_closure hk 3)
    have ha2 : ⁅h 3, k 1⁆ ∈ coordClosure T :=
      comm_mem (coordClosure T) (coord_mem_closure hh 3) (coord_mem_closure hk 1)
    rw [hcomm_mul_l (⁅h 0, k 3⁆ * ⁅h 3, k 1⁆) ⁅h 2, k 0⁆
      ((coordClosure T).mul_mem ha1 ha2) (stage1_all hT hh hk 2 0 0),
      hcomm_mul_l ⁅h 0, k 3⁆ ⁅h 3, k 1⁆ ha1 (stage1_all hT hh hk 3 1 0),
      hB310, mul_one, ← four_hit_flip_03 hT hh hk] at h1
    exact h1
  let c₀ := ⁅h 0, k 0⁆
  have hcomm_mul_r : ∀ u v : U, u ∈ coordClosure T → ⁅c₀, v⁆ ∈ coordCenter T →
      ⁅c₀, u * v⁆ = ⁅c₀, u⁆ * ⁅c₀, v⁆ := by
    intro u v hu hvz
    have hid : ⁅c₀, u * v⁆ = ⁅c₀, u⁆ * (u * ⁅c₀, v⁆ * u⁻¹) := by
      simp only [commutatorElement_def]; group
    have hfix : u * ⁅c₀, v⁆ * u⁻¹ = ⁅c₀, v⁆ := by
      calc u * ⁅c₀, v⁆ * u⁻¹ = (u * ⁅c₀, v⁆) * u⁻¹ := rfl
        _ = (⁅c₀, v⁆ * u) * u⁻¹ := by rw [(coordCenter_comm hvz hu).symm.eq]
        _ = ⁅c₀, v⁆ := by group
    rw [hid, hfix]
  have he3 := (four_hit_norms hT hh).2.2.1
  have hprod4 : ⁅c₀, h 0⁆ * ⁅c₀, h 3⁆ * ⁅c₀, h 1⁆ * ⁅c₀, h 2⁆ = 1 := by
    have h1 : ⁅c₀, h 0 * h 3 * h 1 * h 2⁆ = 1 := by rw [he3]; simp
    have u0 := coord_mem_closure hh 0
    have u3 := coord_mem_closure hh 3
    have u1 := coord_mem_closure hh 1
    rw [hcomm_mul_r (h 0 * h 3 * h 1) (h 2)
      ((coordClosure T).mul_mem ((coordClosure T).mul_mem u0 u3) u1) (stage1_all hT hh hk 0 0 2),
      hcomm_mul_r (h 0 * h 3) (h 1) ((coordClosure T).mul_mem u0 u3) (stage1_all hT hh hk 0 0 1),
      hcomm_mul_r (h 0) (h 3) u0 (stage1_all hT hh hk 0 0 3)] at h1
    exact h1
  rw [stage2_jacobi_symm hT hh hk 0 0 3, stage2_jacobi_symm hT hh hk 0 0 1,
    stage2_jacobi_symm hT hh hk 0 0 2, hB100, mul_one, mul_assoc, hB32_prod, mul_one] at hprod4
  exact hprod4

/-- **Universal 2-Engel Theorem for 4-Hit Wreath Subgroups:** For *any* group `U` (with no
exponent assumption) and any `T ≤ (Fin 5 → U)` satisfying `IsFiveNormWreathBase T`, every
`h, k ∈ fourHitSubgroup T` satisfies `⁅⁅h, k⁆, h⁆ = 1` (equivalently `Commute h ⁅h, k⁆`). -/
theorem wreath_four_hit_two_engel {T : Subgroup (Fin 5 → U)} (hT : IsFiveNormWreathBase T)
    {h k : Fin 5 → U} (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) :
    ⁅⁅h, k⁆, h⁆ = 1 := by
  have hT1 := sigmaSubgroup_isFiveNorm hT
  have hT2 := sigmaSubgroup_isFiveNorm hT1
  have hT3 := sigmaSubgroup_isFiveNorm hT2
  have hh1 := sigma_mem_fourHit hh
  have hk1 := sigma_mem_fourHit hk
  have hh2 := sigma_mem_fourHit hh1
  have hk2 := sigma_mem_fourHit hk1
  have hh3 := sigma_mem_fourHit hh2
  have hk3 := sigma_mem_fourHit hk2
  funext i
  fin_cases i
  · exact stage2_diag_zero hT hh hk
  · exact stage2_diag_zero hT1 hh1 hk1
  · exact stage2_diag_zero hT3 hh3 hk3
  · exact stage2_diag_zero hT2 hh2 hk2
  · change ⁅⁅h 4, k 4⁆, h 4⁆ = 1
    simp [hh.2]

/-- **Universal Nilpotency Class-2 Bound for 4-Hit Wreath Subgroups in Exponent `5`:** Whenever `U`
has exponent dividing `5` and `T ≤ (Fin 5 → U)` satisfies `IsFiveNormWreathBase T`, the `1`-fiber
stabilizer `fourHitSubgroup T` is nilpotent of class at most `2` (`⁅⁅h, k⁆, w⁆ = 1`). -/
theorem wreath_four_hit_class_two (h5 : IsExponentFive U) {T : Subgroup (Fin 5 → U)}
    (hT : IsFiveNormWreathBase T) {h k w : Fin 5 → U}
    (hh : h ∈ fourHitSubgroup T) (hk : k ∈ fourHitSubgroup T) (hw : w ∈ fourHitSubgroup T) :
    ⁅⁅h, k⁆, w⁆ = 1 := by
  have h5H : IsExponentFive ↥(fourHitSubgroup T) := by
    intro a
    apply Subtype.ext
    funext i
    exact h5 (a.1 i)
  have hcH : ∀ a b : ↥(fourHitSubgroup T), Commute a ⁅a, b⁆ := by
    intro a b
    have h1 : ⁅⁅a.1, b.1⁆, a.1⁆ = 1 := wreath_four_hit_two_engel hT a.2 b.2
    have h2 : Commute ⁅a.1, b.1⁆ a.1 := commutatorElement_eq_one_iff_mul_comm.mp h1
    exact Subtype.ext h2.symm.eq
  have hres := two_engel_class_two_of_exp_five h5H hcH ⟨h, hh⟩ ⟨k, hk⟩ ⟨w, hw⟩
  exact congrArg Subtype.val hres

/-- **Triviality of Perfect Subgroups in 4-Hit Wreath Cores:** In exponent `5`, every perfect
subgroup `P ≤ fourHitSubgroup T` (`⁅P, P⁆ = P`) is trivial (`P = ⊥`). -/
theorem wreath_four_hit_perfect_trivial (h5 : IsExponentFive U) {T : Subgroup (Fin 5 → U)}
    (hT : IsFiveNormWreathBase T) (P : Subgroup (Fin 5 → U))
    (hP_le : P ≤ fourHitSubgroup T) (hP_perf : ⁅P, P⁆ = P) :
    P = ⊥ := by
  have hcomm : ∀ z ∈ P, P ≤ centralizerElem z := by
    intro z hz
    rw [← hP_perf, Subgroup.commutator_le]
    intro x hx y hy
    have h1 : ⁅⁅x, y⁆, z⁆ = 1 := wreath_four_hit_class_two h5 hT (hP_le hx) (hP_le hy) (hP_le hz)
    exact (commutatorElement_eq_one_iff_mul_comm.mp h1).symm
  have hbot : P ≤ ⊥ := by
    rw [← hP_perf, Subgroup.commutator_le]
    intro x hx y hy
    change ⁅x, y⁆ = 1
    exact commutatorElement_eq_one_iff_mul_comm.mpr (hcomm x hx hy).eq
  exact le_bot_iff.mp hbot

/-- **Fiberwise Five-Active-Coordinate Theorem for Perfect Subgroups:** In exponent `5`, any
nontrivial perfect subgroup `P ≤ T` (`⁅P, P⁆ = P`, `P ≠ ⊥`) of a `5`-norm wreath base `T` acts
nontrivially on **all five** fibers (`∀ i : Fin 5, ∃ p ∈ P, p i ≠ 1`). -/
theorem wreath_five_fibers_active_of_perfect (h5 : IsExponentFive U) {T : Subgroup (Fin 5 → U)}
    (hT : IsFiveNormWreathBase T) (P : Subgroup (Fin 5 → U))
    (hP_le : P ≤ T) (hP_perf : ⁅P, P⁆ = P) (hP_ne : P ≠ ⊥) (i : Fin 5) :
    ∃ p ∈ P, p i ≠ 1 := by
  by_contra hfix
  have hfix' : ∀ p ∈ P, p i = 1 := fun p hp ↦ not_ne_iff.mp fun hne ↦ hfix ⟨p, hp, hne⟩
  let φ : (Fin 5 → U) →* (Fin 5 → U) :=
    { toFun := rhoPow (i + 1)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    funext j
    have hj := congrFun hab (j - (i + 1))
    change a ((j - (i + 1)) + (i + 1)) = b ((j - (i + 1)) + (i + 1)) at hj
    have heq : (j - (i + 1)) + (i + 1) = j := by fin_cases i <;> fin_cases j <;> rfl
    rwa [heq] at hj
  let P' : Subgroup (Fin 5 → U) := P.map φ
  have hP'_le : P' ≤ fourHitSubgroup T := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨rhoPow_mem hT (i + 1) (hP_le hp), ?_⟩
    change p (4 + (i + 1)) = 1
    have heq : (4 : Fin 5) + (i + 1) = i := by fin_cases i <;> rfl
    rw [heq]
    exact hfix' p hp
  have hP'_perf : ⁅P', P'⁆ = P' := by
    apply le_antisymm (Subgroup.commutator_le.mpr fun a ha b hb ↦ comm_mem P' ha hb)
    rintro _ ⟨p, hp, rfl⟩
    rw [← hP_perf] at hp
    have hmap : (⁅P, P⁆).map φ ≤ ⁅P', P'⁆ := by
      rw [Subgroup.map_le_iff_le_comap, Subgroup.commutator_le]
      intro a ha b hb
      change φ ⁅a, b⁆ ∈ ⁅P', P'⁆
      rw [map_commutatorElement φ a b]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_map_of_mem φ ha)
        (Subgroup.mem_map_of_mem φ hb)
    exact hmap ⟨p, hp, rfl⟩
  have htriv := wreath_four_hit_perfect_trivial h5 hT P' hP'_le hP'_perf
  apply hP_ne
  rw [eq_bot_iff]
  intro p hp
  have hp' : φ p ∈ (⊥ : Subgroup (Fin 5 → U)) := by
    rw [← htriv]
    exact Subgroup.mem_map_of_mem φ hp
  exact hφ_inj (hp'.trans (map_one φ).symm)

end WreathFourHit

/-! ## Section 3: Universal Subnormal Class-2 Core & Coset Five-Hits in Exponent `5` -/

section SubnormalClassTwo

variable {G : Type*} [Group G]

/-- **Universal Subnormal Step Class-2 Core Theorem:** In any group `G` of exponent dividing `5`,
whenever `M ≤ N ≤ G` satisfies `N ◁ G` and `M ◁ N`, every weight-`3` commutator `⁅⁅x, y⁆, z⁆`
(`x, y, z ∈ M`) lies in every `G`-conjugate of `M` (`g * ⁅⁅x, y⁆, z⁆ * g⁻¹ ∈ M` for all `g : G`),
so `⁅⁅M, M⁆, M⁆ ≤ M.normalCore`. -/
theorem subnormal_step_core_class_two (h5 : IsExponentFive G)
    (N : Subgroup G) [hN : N.Normal] (M : Subgroup G) (hMN : M ≤ N)
    (hM_norm : ∀ n ∈ N, ∀ m ∈ M, n * m * n⁻¹ ∈ M) :
    (∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, ∀ g : G, g * ⁅⁅x, y⁆, z⁆ * g⁻¹ ∈ M) ∧
      ⁅⁅M, M⁆, M⁆ ≤ M.normalCore := by
  have helem : ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, ∀ g : G, g * ⁅⁅x, y⁆, z⁆ * g⁻¹ ∈ M := by
    intro x hx y hy z hz g
    let K : Subgroup ↥N := M.subgroupOf N
    have hK_norm : K.Normal := ⟨fun m hm n ↦ show n.1 * m.1 * n.1⁻¹ ∈ M from hM_norm n.1 n.2 m.1 hm⟩
    let q := QuotientGroup.mk' K
    have h5Q : IsExponentFive (↥N ⧸ K) := by
      intro u
      obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective K u
      rw [← map_pow, show v ^ 5 = 1 from Subtype.ext (h5 v.1), map_one]
    let Φ : ↥N →* (Fin 5 → (↥N ⧸ K)) :=
      { toFun := fun n i ↦ q ⟨(g ^ i.1)⁻¹ * n.1 * (g ^ i.1), hN.conj_mem' n.1 n.2 (g ^ i.1)⟩
        map_one' := by
          funext i
          simp only [Pi.one_apply]
          have h1 : (⟨(g ^ i.1)⁻¹ * (1 : ↥N).1 * (g ^ i.1),
              hN.conj_mem' (1 : ↥N).1 (1 : ↥N).2 (g ^ i.1)⟩ : ↥N) = 1 := by
            apply Subtype.ext; simp
          rw [h1, map_one]
        map_mul' := fun a b ↦ by
          funext i
          rw [Pi.mul_apply, ← map_mul]
          congr 1
          apply Subtype.ext
          simp only [Subgroup.coe_mul]
          group }
    have hpow_mod : ∀ m : ℕ, g ^ m = g ^ (m % 5) := by
      intro m
      have hdiv : m = m % 5 + 5 * (m / 5) := (Nat.mod_add_div m 5).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, h5 g, one_pow, mul_one]
    have hT : IsFiveNormWreathBase Φ.range := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨n, rfl⟩
        refine ⟨⟨g⁻¹ * n.1 * g, hN.conj_mem' n.1 n.2 g⟩, ?_⟩
        funext i
        change q ⟨(g ^ i.1)⁻¹ * (g⁻¹ * n.1 * g) * (g ^ i.1), _⟩ =
          q ⟨(g ^ (i + 1).1)⁻¹ * n.1 * (g ^ (i + 1).1), _⟩
        congr 1
        apply Subtype.ext
        fin_cases i
        · change (g ^ 0)⁻¹ * (g⁻¹ * n.1 * g) * (g ^ 0) = (g ^ 1)⁻¹ * n.1 * (g ^ 1); group
        · change (g ^ 1)⁻¹ * (g⁻¹ * n.1 * g) * (g ^ 1) = (g ^ 2)⁻¹ * n.1 * (g ^ 2)
          rw [show (2 : ℕ) = 1 + 1 from rfl, pow_succ']; group
        · change (g ^ 2)⁻¹ * (g⁻¹ * n.1 * g) * (g ^ 2) = (g ^ 3)⁻¹ * n.1 * (g ^ 3)
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ']; group
        · change (g ^ 3)⁻¹ * (g⁻¹ * n.1 * g) * (g ^ 3) = (g ^ 4)⁻¹ * n.1 * (g ^ 4)
          rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ']; group
        · change (g ^ 4)⁻¹ * (g⁻¹ * n.1 * g) * (g ^ 4) = (g ^ 0)⁻¹ * n.1 * (g ^ 0)
          have hg5 : g * g ^ 4 = 1 := by rw [← pow_succ', h5 g]
          have hginv : (g ^ 4)⁻¹ * g⁻¹ = (g * g ^ 4)⁻¹ := by group
          calc (g ^ 4)⁻¹ * (g⁻¹ * n.1 * g) * (g ^ 4)
              = ((g ^ 4)⁻¹ * g⁻¹) * n.1 * (g * g ^ 4) := by group
            _ = 1⁻¹ * n.1 * 1 := by rw [hginv, hg5]
            _ = (g ^ 0)⁻¹ * n.1 * (g ^ 0) := by group
      · rintro _ ⟨n, rfl⟩ s _
        let d := g ^ s.1
        have hstep : ∀ k : ℕ, (g ^ ((k * s.1) % 5))⁻¹ * n.1 * (g ^ ((k * s.1) % 5)) =
            (d ^ k)⁻¹ * n.1 * (d ^ k) := by
          intro k
          rw [← hpow_mod (k * s.1), mul_comm k s.1, pow_mul]
        have he0 : Φ n 0 = q ⟨(d ^ 0)⁻¹ * n.1 * (d ^ 0), hN.conj_mem' n.1 n.2 (d ^ 0)⟩ := by
          change q ⟨(g ^ 0)⁻¹ * n.1 * (g ^ 0), _⟩ = _
          congr 1; apply Subtype.ext; simp
        have he1 : Φ n s = q ⟨(d ^ 1)⁻¹ * n.1 * (d ^ 1), hN.conj_mem' n.1 n.2 (d ^ 1)⟩ := by
          change q ⟨(g ^ s.1)⁻¹ * n.1 * (g ^ s.1), _⟩ = _
          congr 1; apply Subtype.ext; simp only [d, pow_one]
        have he2 : Φ n (2 * s) = q ⟨(d ^ 2)⁻¹ * n.1 * (d ^ 2), hN.conj_mem' n.1 n.2 (d ^ 2)⟩ := by
          change q ⟨(g ^ ((2 * s.1) % 5))⁻¹ * n.1 * (g ^ ((2 * s.1) % 5)), _⟩ = _
          congr 1; apply Subtype.ext; exact hstep 2
        have he3 : Φ n (3 * s) = q ⟨(d ^ 3)⁻¹ * n.1 * (d ^ 3), hN.conj_mem' n.1 n.2 (d ^ 3)⟩ := by
          change q ⟨(g ^ ((3 * s.1) % 5))⁻¹ * n.1 * (g ^ ((3 * s.1) % 5)), _⟩ = _
          congr 1; apply Subtype.ext; exact hstep 3
        have he4 : Φ n (4 * s) = q ⟨(d ^ 4)⁻¹ * n.1 * (d ^ 4), hN.conj_mem' n.1 n.2 (d ^ 4)⟩ := by
          change q ⟨(g ^ ((4 * s.1) % 5))⁻¹ * n.1 * (g ^ ((4 * s.1) % 5)), _⟩ = _
          congr 1; apply Subtype.ext; exact hstep 4
        rw [he0, he1, he2, he3, he4, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
        convert map_one q
        apply Subtype.ext
        simp only [Subgroup.coe_mul, OneMemClass.coe_one]
        calc (d ^ 0)⁻¹ * n.1 * d ^ 0 * ((d ^ 1)⁻¹ * n.1 * d ^ 1) * ((d ^ 2)⁻¹ * n.1 * d ^ 2) *
              ((d ^ 3)⁻¹ * n.1 * d ^ 3) * ((d ^ 4)⁻¹ * n.1 * d ^ 4)
            = (n.1 * d⁻¹) * (n.1 * d⁻¹) * (n.1 * d⁻¹) * (n.1 * d⁻¹) * (n.1 * d⁻¹) *
                (d * d * d * d * d) := by
              rw [pow_zero, pow_one, sq, show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq,
                show (4 : ℕ) = 3 + 1 from rfl, pow_succ, show (3 : ℕ) = 2 + 1 from rfl,
                pow_succ, sq]
              group
          _ = (n.1 * d⁻¹) ^ 5 * d ^ 5 := by
              have p5 : ∀ u : G, u * u * u * u * u = u ^ 5 := fun u ↦ by
                rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ, show (4 : ℕ) = 3 + 1 from rfl,
                  pow_succ, show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]
              rw [p5 (n.1 * d⁻¹), p5 d]
          _ = 1 := by rw [h5 (n.1 * d⁻¹), h5 d, mul_one]
    let liftM : ∀ m ∈ M, ↥N := fun m hm ↦ ⟨g ^ 4 * m * (g ^ 4)⁻¹, hN.conj_mem m (hMN hm) (g ^ 4)⟩
    have hmem4 : ∀ m (hm : m ∈ M), Φ (liftM m hm) ∈ fourHitSubgroup Φ.range := by
      intro m hm
      refine ⟨⟨liftM m hm, rfl⟩, ?_⟩
      change q ⟨(g ^ 4)⁻¹ * (g ^ 4 * m * (g ^ 4)⁻¹) * (g ^ 4), _⟩ = 1
      have heq : (⟨(g ^ 4)⁻¹ * (g ^ 4 * m * (g ^ 4)⁻¹) * (g ^ 4),
          hN.conj_mem' (liftM m hm).1 (liftM m hm).2 (g ^ 4)⟩ : ↥N) = ⟨m, hMN hm⟩ := by
        apply Subtype.ext; group
      rw [heq]
      exact (QuotientGroup.eq_one_iff _).mpr hm
    have htriv := wreath_four_hit_class_two h5Q hT (hmem4 x hx) (hmem4 y hy) (hmem4 z hz)
    have hcomm_eq : ⁅⁅Φ (liftM x hx), Φ (liftM y hy)⁆, Φ (liftM z hz)⁆ =
        Φ ⁅⁅liftM x hx, liftM y hy⁆, liftM z hz⁆ := by
      rw [map_commutatorElement, map_commutatorElement]
    rw [hcomm_eq] at htriv
    have h3 : Φ ⁅⁅liftM x hx, liftM y hy⁆, liftM z hz⁆ 3 = 1 := congrFun htriv 3
    have hval : (⁅⁅liftM x hx, liftM y hy⁆, liftM z hz⁆ : ↥N).1 =
        g ^ 4 * ⁅⁅x, y⁆, z⁆ * (g ^ 4)⁻¹ := by
      simp only [liftM, Subgroup.coe_mul, InvMemClass.coe_inv, commutatorElement_def]
      group
    change q ⟨(g ^ 3)⁻¹ * (⁅⁅liftM x hx, liftM y hy⁆, liftM z hz⁆ : ↥N).1 * (g ^ 3), _⟩ = 1 at h3
    have hm_in := (QuotientGroup.eq_one_iff _).mp h3
    change (g ^ 3)⁻¹ * (⁅⁅liftM x hx, liftM y hy⁆, liftM z hz⁆ : ↥N).1 * (g ^ 3) ∈ M at hm_in
    rw [hval] at hm_in
    have hsimp : (g ^ 3)⁻¹ * (g ^ 4 * ⁅⁅x, y⁆, z⁆ * (g ^ 4)⁻¹) * (g ^ 3) =
        g * ⁅⁅x, y⁆, z⁆ * g⁻¹ := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ]
      group
    rwa [hsimp] at hm_in
  refine ⟨helem, ?_⟩
  let C : Subgroup G :=
    { carrier := {u : G | ∀ g : G, g * u * g⁻¹ ∈ M}
      one_mem' := fun g ↦ by simp
      mul_mem' := fun {a b} ha hb g ↦ by
        have h : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
        rw [h]
        exact M.mul_mem (ha g) (hb g)
      inv_mem' := fun {a} ha g ↦ by
        have h : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
        rw [h]
        exact M.inv_mem (ha g) }
  have hC_norm : C.Normal := ⟨fun u hu k g ↦ by
    have h : g * (k * u * k⁻¹) * g⁻¹ = (g * k) * u * (g * k)⁻¹ := by group
    rw [h]
    exact hu (g * k)⟩
  have hC_le_M : C ≤ M := fun u hu ↦ by simpa using hu 1
  have hC_le_core : C ≤ M.normalCore := Subgroup.normal_le_normalCore.mpr hC_le_M
  refine le_trans ?_ hC_le_core
  rw [Subgroup.commutator_le]
  intro c hc z hz
  let Lz : Subgroup G :=
    { carrier := {u : G | u ∈ N ∧ ⁅u, z⁆ ∈ C}
      one_mem' := ⟨N.one_mem, fun g ↦ by change g * ⁅(1 : G), z⁆ * g⁻¹ ∈ M; simp⟩
      mul_mem' := fun {a b} ha hb ↦ by
        refine ⟨N.mul_mem ha.1 hb.1, fun g ↦ ?_⟩
        have hid : g * ⁅a * b, z⁆ * g⁻¹ =
            ((g * a * g⁻¹) * (g * ⁅b, z⁆ * g⁻¹) * (g * a * g⁻¹)⁻¹) * (g * ⁅a, z⁆ * g⁻¹) := by
          simp only [commutatorElement_def]; group
        rw [hid]
        exact M.mul_mem (hM_norm _ (hN.conj_mem a ha.1 g) _ (hb.2 g)) (ha.2 g)
      inv_mem' := fun {a} ha ↦ by
        refine ⟨N.inv_mem ha.1, fun g ↦ ?_⟩
        have hid : g * ⁅a⁻¹, z⁆ * g⁻¹ =
            (g * a⁻¹ * g⁻¹) * (g * ⁅a, z⁆ * g⁻¹)⁻¹ * (g * a⁻¹ * g⁻¹)⁻¹ := by
          simp only [commutatorElement_def]; group
        rw [hid]
        exact hM_norm _ (hN.conj_mem a⁻¹ (N.inv_mem ha.1) g) _ (M.inv_mem (ha.2 g)) }
  have hMM_le : ⁅M, M⁆ ≤ Lz := by
    rw [Subgroup.commutator_le]
    intro x hx y hy
    exact ⟨comm_mem N (hMN hx) (hMN hy), fun g ↦ helem x hx y hy z hz g⟩
  exact (hMM_le hc).2

/-- **Normality of Perfect Subnormal Steps in Exponent `5`:** In any group `G` of exponent dividing
`5`, every perfect subgroup `P ≤ N` (`⁅P, P⁆ = P`) that is normal in a normal subgroup `N ◁ G` is
normal in `G`. -/
theorem perfect_normal_in_normal_is_normal (h5 : IsExponentFive G)
    (N : Subgroup G) [hN : N.Normal] (P : Subgroup G) (hPN : P ≤ N)
    (hP_norm : ∀ n ∈ N, ∀ p ∈ P, n * p * n⁻¹ ∈ P) (hP_perf : ⁅P, P⁆ = P) :
    P.Normal := by
  have hcore := (subnormal_step_core_class_two h5 N P hPN hP_norm).2
  rw [hP_perf, hP_perf] at hcore
  have heq : P = P.normalCore := le_antisymm hcore (Subgroup.normalCore_le P)
  rw [heq]
  infer_instance

/-- **Subnormal Coset Five-Hits Theorem for Perfect Subgroups:** In any group `G` of exponent
dividing `5`, if `M ◁ N ◁ G` and `P ≤ N` is a perfect subgroup (`⁅P, P⁆ = P`) with `¬ (P ≤ M)`,
then for every `g : G` and every `k : Fin 5`, `P` moves the coset `g ^ k.1 • M` (i.e., there exists
`p ∈ P` with `(g ^ k.1)⁻¹ * p * (g ^ k.1) ∉ M`). -/
theorem subnormal_coset_five_hits_of_perfect (h5 : IsExponentFive G)
    (N : Subgroup G) [hN : N.Normal] (M : Subgroup G) (hMN : M ≤ N)
    (hM_norm : ∀ n ∈ N, ∀ m ∈ M, n * m * n⁻¹ ∈ M)
    (P : Subgroup G) (hP_perf : ⁅P, P⁆ = P) (hP_not_le : ¬ (P ≤ M))
    (g : G) (k : Fin 5) :
    ∃ p ∈ P, (g ^ k.1)⁻¹ * p * (g ^ k.1) ∉ M := by
  by_contra hfix
  have hfix' : ∀ p ∈ P, (g ^ k.1)⁻¹ * p * (g ^ k.1) ∈ M :=
    fun p hp ↦ not_not.mp fun hnm ↦ hfix ⟨p, hp, hnm⟩
  let s := g ^ k.1
  let M' : Subgroup G :=
    { carrier := {u : G | s⁻¹ * u * s ∈ M}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change s⁻¹ * (a * b) * s ∈ M
        have h : s⁻¹ * (a * b) * s = (s⁻¹ * a * s) * (s⁻¹ * b * s) := by group
        rw [h]; exact M.mul_mem ha hb
      inv_mem' := fun {a} ha ↦ by
        change s⁻¹ * a⁻¹ * s ∈ M
        have h : s⁻¹ * a⁻¹ * s = (s⁻¹ * a * s)⁻¹ := by group
        rw [h]; exact M.inv_mem ha }
  have hM'N : M' ≤ N := fun u hu ↦ by
    have h1 : s * (s⁻¹ * u * s) * s⁻¹ ∈ N := hN.conj_mem _ (hMN hu) s
    have heq : s * (s⁻¹ * u * s) * s⁻¹ = u := by group
    rwa [heq] at h1
  have hM'_norm : ∀ n ∈ N, ∀ u ∈ M', n * u * n⁻¹ ∈ M' := by
    intro n hn u hu
    change s⁻¹ * (n * u * n⁻¹) * s ∈ M
    have heq : s⁻¹ * (n * u * n⁻¹) * s = (s⁻¹ * n * s) * (s⁻¹ * u * s) * (s⁻¹ * n * s)⁻¹ := by
      group
    rw [heq]
    exact hM_norm _ (hN.conj_mem' n hn s) _ hu
  have hP_le_M' : P ≤ M' := fun p hp ↦ hfix' p hp
  have hcomm_le : ⁅⁅P, P⁆, P⁆ ≤ ⁅⁅M', M'⁆, M'⁆ :=
    Subgroup.commutator_mono (Subgroup.commutator_mono hP_le_M' hP_le_M') hP_le_M'
  rw [hP_perf, hP_perf] at hcomm_le
  have hcore := (subnormal_step_core_class_two h5 N M' hM'N hM'_norm).2
  have hP_le_core : P ≤ M'.normalCore := le_trans hcomm_le hcore
  apply hP_not_le
  intro p hp
  have hp_core : p ∈ M'.normalCore := hP_le_core hp
  have hs_conj : s * p * s⁻¹ ∈ M' :=
    Subgroup.normalCore_le M' ((inferInstance : M'.normalCore.Normal).conj_mem p hp_core s)
  change s⁻¹ * (s * p * s⁻¹) * s ∈ M at hs_conj
  have heq : s⁻¹ * (s * p * s⁻¹) * s = p := by group
  rwa [heq] at hs_conj

end SubnormalClassTwo

/-! ## Section 4: Four Translates of a Perfect Support (`FourHits.md`, `#287`, §§1–7) -/

section FourHitsFormalization

/-- **Cubic Automorphism Triviality Theorem** (`FourHits.md` §5, `#287`): In any group `M` with an
endomorphism `α : M →* M` satisfying `∀ m, α (α (α m)) = m`, any perfect subgroup `P ≤ M`
(`⁅P, P⁆ = P`) of exponent dividing `5` (`∀ p ∈ P, p ^ 5 = 1`) satisfying the `3`-term norm law
`∀ p ∈ P, p * α p * α (α p) = 1` is trivial (`P = ⊥`). -/
theorem cubic_automorphism_perfect_trivial {M : Type*} [Group M]
    (α : M →* M) (hα3 : ∀ m : M, α (α (α m)) = m)
    (P : Subgroup M) (h5P : ∀ p ∈ P, p ^ 5 = 1) (hP_perf : ⁅P, P⁆ = P)
    (hcubic : ∀ p ∈ P, p * α p * α (α p) = 1) :
    P = ⊥ := by
  let α2 : M →* M := α.comp α
  let X_s : Subgroup M := P
  let Y_s : Subgroup M := P.map α
  let Z_s : Subgroup M := P.map α2
  have hZ_map : Z_s.map α = X_s := by
    ext x
    simp only [Z_s, X_s, α2, Subgroup.mem_map, MonoidHom.comp_apply]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; rw [hα3 p]; exact hp
    · intro hx; exact ⟨α (α x), ⟨x, hx, rfl⟩, hα3 x⟩
  have hX_map : X_s.map α = Y_s := rfl
  have hY_map : Y_s.map α = Z_s := by
    ext z
    simp only [Y_s, Z_s, α2, Subgroup.mem_map, MonoidHom.comp_apply]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨α p, ⟨p, hp, rfl⟩, rfl⟩
  -- Key commutator relation: ⁅(α h)⁻¹, k⁆ = ⁅α² h, (α² k)⁻¹⁆ for h, k ∈ P
  have hkey : ∀ h ∈ P, ∀ k ∈ P, ⁅(α h)⁻¹, k⁆ = ⁅α (α h), (α (α k))⁻¹⁆ := by
    intro h hh k hk
    have eh := hcubic h hh
    have ek := hcubic k hk
    have ehk := hcubic (h * k) (P.mul_mem hh hk)
    rw [map_mul, map_mul] at ehk
    have hinv_h : h⁻¹ = α h * α (α h) := by
      symm; apply eq_inv_of_mul_eq_one_right
      simpa only [mul_assoc] using eh
    have hyk : α k = k⁻¹ * (α (α k))⁻¹ := by
      calc α k = k⁻¹ * (k * α k * α (α k)) * (α (α k))⁻¹ := by group
        _ = k⁻¹ * 1 * (α (α k))⁻¹ := by rw [ek]
        _ = k⁻¹ * (α (α k))⁻¹ := by group
    have hmid : k * α h * α k * α (α h) = α h * α (α h) * (α (α k))⁻¹ := by
      have h1 : h * (k * α h * α k * α (α h)) * α (α k) = 1 := by
        simpa only [mul_assoc] using ehk
      calc k * α h * α k * α (α h)
          = h⁻¹ * (h * (k * α h * α k * α (α h)) * α (α k)) * (α (α k))⁻¹ := by group
        _ = h⁻¹ * 1 * (α (α k))⁻¹ := by rw [h1]
        _ = α h * α (α h) * (α (α k))⁻¹ := by rw [hinv_h]; group
    have hmid2 : k * α h * (k⁻¹ * (α (α k))⁻¹) * α (α h) = α h * α (α h) * (α (α k))⁻¹ := by
      rw [← hyk]
      exact hmid
    calc ⁅(α h)⁻¹, k⁆
        = (α h)⁻¹ * (k * α h * (k⁻¹ * (α (α k))⁻¹) * α (α h)) *
            ((α (α h))⁻¹ * α (α k)) := by
          simp only [commutatorElement_def]; group
      _ = (α h)⁻¹ * (α h * α (α h) * (α (α k))⁻¹) * ((α (α h))⁻¹ * α (α k)) := by rw [hmid2]
      _ = ⁅α (α h), (α (α k))⁻¹⁆ := by simp only [commutatorElement_def]; group
  have hZ_perf : ⁅Z_s, Z_s⁆ = Z_s := by
    apply le_antisymm (Subgroup.commutator_le.mpr fun a ha b hb ↦ comm_mem Z_s ha hb)
    rintro _ ⟨p, hp, rfl⟩
    rw [← hP_perf] at hp
    have hmap : (⁅P, P⁆).map α2 ≤ ⁅Z_s, Z_s⁆ := by
      rw [Subgroup.map_le_iff_le_comap, Subgroup.commutator_le]
      intro a ha b hb
      change α2 ⁅a, b⁆ ∈ ⁅Z_s, Z_s⁆
      rw [map_commutatorElement α2 a b]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_map_of_mem α2 ha)
        (Subgroup.mem_map_of_mem α2 hb)
    exact hmap ⟨p, hp, rfl⟩
  have hYX_eq_Z : ⁅Y_s, X_s⁆ = Z_s := by
    apply le_antisymm
    · rw [Subgroup.commutator_le]
      rintro _ ⟨h', hh', rfl⟩ k hk
      have h1 := hkey h'⁻¹ (P.inv_mem hh') k hk
      simp only [map_inv, inv_inv] at h1
      rw [h1]
      have hz1 : (α (α h'))⁻¹ ∈ Z_s := Z_s.inv_mem ⟨h', hh', rfl⟩
      have hz2 : (α (α k))⁻¹ ∈ Z_s := Z_s.inv_mem ⟨k, hk, rfl⟩
      exact comm_mem Z_s hz1 hz2
    · rw [← hZ_perf, Subgroup.commutator_le]
      rintro _ ⟨h, hh, rfl⟩ _ ⟨k, hk, rfl⟩
      have h1 := hkey h hh k⁻¹ (P.inv_mem hk)
      simp only [α2, MonoidHom.comp_apply, map_inv, inv_inv] at h1 ⊢
      rw [← h1]
      exact Subgroup.commutator_mem_commutator (Y_s.inv_mem ⟨h, hh, rfl⟩) (P.inv_mem hk)
  -- Normalizer of Z_s contains X_s and Y_s:
  have conj_le_Z : ∀ g : M, (∀ y ∈ Y_s, ∀ x ∈ X_s, g * ⁅y, x⁆ * g⁻¹ ∈ Z_s) →
      ∀ z ∈ Z_s, g * z * g⁻¹ ∈ Z_s := by
    intro g hg
    let Cg : Subgroup M :=
      { carrier := {z : M | g * z * g⁻¹ ∈ Z_s}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change g * (a * b) * g⁻¹ ∈ Z_s
          have h : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
          rw [h]; exact Z_s.mul_mem ha hb
        inv_mem' := fun {a} ha ↦ by
          change g * a⁻¹ * g⁻¹ ∈ Z_s
          have h : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
          rw [h]; exact Z_s.inv_mem ha }
    have hle : Z_s ≤ Cg := by
      rw [← hYX_eq_Z, Subgroup.commutator_le]
      exact hg
    exact fun z hz ↦ hle hz
  have hY_norm_Z : ∀ y₀ ∈ Y_s, ∀ z ∈ Z_s, y₀ * z * y₀⁻¹ ∈ Z_s := by
    intro y₀ hy₀
    refine conj_le_Z y₀ fun y hy x hx ↦ ?_
    have hid : y₀ * ⁅y, x⁆ * y₀⁻¹ = ⁅y₀ * y, x⁆ * ⁅y₀, x⁆⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [hid, ← hYX_eq_Z]
    exact (⁅Y_s, X_s⁆).mul_mem (Subgroup.commutator_mem_commutator (Y_s.mul_mem hy₀ hy) hx)
      ((⁅Y_s, X_s⁆).inv_mem (Subgroup.commutator_mem_commutator hy₀ hx))
  have hX_norm_Z : ∀ x₀ ∈ X_s, ∀ z ∈ Z_s, x₀ * z * x₀⁻¹ ∈ Z_s := by
    intro x₀ hx₀
    refine conj_le_Z x₀ fun y hy x hx ↦ ?_
    have hid : x₀ * ⁅y, x⁆ * x₀⁻¹ = ⁅y, x₀⁆⁻¹ * ⁅y, x₀ * x⁆ := by
      simp only [commutatorElement_def]; group
    rw [hid, ← hYX_eq_Z]
    exact (⁅Y_s, X_s⁆).mul_mem ((⁅Y_s, X_s⁆).inv_mem (Subgroup.commutator_mem_commutator hy hx₀))
      (Subgroup.commutator_mem_commutator hy (X_s.mul_mem hx₀ hx))
  have hZ_le_X : Z_s ≤ X_s := by
    rw [← hYX_eq_Z, Subgroup.commutator_le]
    rintro _ ⟨hy, hhy, rfl⟩ x hx
    have hconj_Z : hy * α (α x) * hy⁻¹ ∈ Z_s := hX_norm_Z hy hhy _ ⟨x, hx, rfl⟩
    have hmap_in : α (hy * α (α x) * hy⁻¹) ∈ Z_s.map α := Subgroup.mem_map_of_mem α hconj_Z
    rw [hZ_map, map_mul, map_mul, map_inv, hα3 x] at hmap_in
    have hid : ⁅α hy, x⁆ = (α hy * x * (α hy)⁻¹) * x⁻¹ := rfl
    rw [hid]
    exact X_s.mul_mem hmap_in (X_s.inv_mem hx)
  have hX_le_Y : X_s ≤ Y_s := by
    rw [← hZ_map, ← hX_map]
    exact Subgroup.map_mono hZ_le_X
  have hY_le_Z : Y_s ≤ Z_s := by
    rw [← hX_map, ← hY_map]
    exact Subgroup.map_mono hX_le_Y
  have hXY : Y_s = P := le_antisymm (le_trans hY_le_Z hZ_le_X) hX_le_Y
  have hα_mem : ∀ p ∈ P, α p ∈ P := fun p hp ↦ hXY ▸ ⟨p, hp, rfl⟩
  have hα_surj : ∀ q ∈ P, ∃ p ∈ P, α p = q := fun q hq ↦
    ⟨α (α q), hα_mem _ (hα_mem q hq), hα3 q⟩
  -- Now α restricts to an automorphism of P with p * α p * α² p = 1:
  have hcomm_self : ∀ h ∈ P, Commute h (α h) := by
    intro h hh
    have e1 := hcubic h hh
    have e2 := hcubic h⁻¹ (P.inv_mem hh)
    rw [map_inv, map_inv] at e2
    have hz1 : α (α h) = (α h)⁻¹ * h⁻¹ := by
      have h' : (h * α h) * α (α h) = 1 := e1
      calc α (α h) = (h * α h)⁻¹ := eq_inv_of_mul_eq_one_right h'
        _ = (α h)⁻¹ * h⁻¹ := by group
    have hz2 : α (α h) = h⁻¹ * (α h)⁻¹ := by
      have h' : (α (α h))⁻¹ = (h⁻¹ * (α h)⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right e2
      simpa only [inv_inv] using congrArg Inv.inv h'
    have hinv_eq : (α h)⁻¹ * h⁻¹ = h⁻¹ * (α h)⁻¹ := hz1.symm.trans hz2
    have heq := congrArg Inv.inv hinv_eq
    have hl : ((α h)⁻¹ * h⁻¹)⁻¹ = h * α h := by group
    have hr : (h⁻¹ * (α h)⁻¹)⁻¹ = α h * h := by group
    rw [hl, hr] at heq
    exact heq
  have hcomm_sym : ∀ x ∈ P, ∀ y ∈ P, ⁅α x, y⁆ = ⁅x, α y⁆ := by
    intro x hx y hy
    let h := x⁻¹
    have hh : h ∈ P := P.inv_mem hx
    have hhk : Commute (h * y) (α (h * y)) := hcomm_self (h * y) (P.mul_mem hh hy)
    have ha : Commute h (α h) := hcomm_self h hh
    have hb : Commute y (α y) := hcomm_self y hy
    have heq := hhk.eq
    rw [map_mul] at heq
    have ha_inv : (α h)⁻¹ * h⁻¹ = h⁻¹ * (α h)⁻¹ := ha.inv_left.inv_right.symm.eq
    have hb_inv : y * (α y)⁻¹ = (α y)⁻¹ * y := hb.inv_right.eq
    have hid : ⁅(α h)⁻¹, y⁆ = ⁅h⁻¹, α y⁆ := by
      calc ⁅(α h)⁻¹, y⁆
          = ((α h)⁻¹ * h⁻¹) * ((h * y) * (α h * α y)) * (α y)⁻¹ * y⁻¹ := by
            simp only [commutatorElement_def]; group
        _ = (h⁻¹ * (α h)⁻¹) * ((α h * α y) * (h * y)) * (α y)⁻¹ * y⁻¹ := by
            rw [ha_inv, heq]
        _ = h⁻¹ * α y * h * (y * (α y)⁻¹) * y⁻¹ := by group
        _ = h⁻¹ * α y * h * ((α y)⁻¹ * y) * y⁻¹ := by rw [hb_inv]
        _ = ⁅h⁻¹, α y⁆ := by simp only [commutatorElement_def]; group
    simpa only [h, map_inv, inv_inv] using hid
  -- (α y)⁻¹ * y is central in P for every y ∈ P:
  have hcent_diff : ∀ y ∈ P, ∀ p ∈ P, Commute ((α y)⁻¹ * y) p := by
    intro y hy
    have hle : P ≤ centralizerElem ((α y)⁻¹ * y) := by
      rw [← hP_perf, Subgroup.commutator_le]
      intro u hu z hz
      obtain ⟨x, hx, rfl⟩ := hα_surj u hu
      have hmul := hcomm_sym x hx (y * z) (P.mul_mem hy hz)
      rw [map_mul] at hmul
      have hl : ⁅α x, y * z⁆ = ⁅α x, y⁆ * (y * ⁅α x, z⁆ * y⁻¹) := by
        simp only [commutatorElement_def]; group
      have hr : ⁅x, α y * α z⁆ = ⁅x, α y⁆ * (α y * ⁅x, α z⁆ * (α y)⁻¹) := by
        simp only [commutatorElement_def]; group
      rw [hl, hr, ← hcomm_sym x hx y hy, ← hcomm_sym x hx z hz] at hmul
      have hconj := mul_left_cancel hmul
      change ((α y)⁻¹ * y) * ⁅α x, z⁆ = ⁅α x, z⁆ * ((α y)⁻¹ * y)
      calc ((α y)⁻¹ * y) * ⁅α x, z⁆
          = (α y)⁻¹ * (y * ⁅α x, z⁆ * y⁻¹) * y := by group
        _ = (α y)⁻¹ * (α y * ⁅α x, z⁆ * (α y)⁻¹) * y := by rw [hconj]
        _ = ⁅α x, z⁆ * ((α y)⁻¹ * y) := by group
    exact fun p hp ↦ hle hp
  -- y ^ 3 is central in P, and y ^ 5 = 1 gives y = (y ^ 3) ^ 2 central in P:
  have hP_comm : ∀ y ∈ P, ∀ p ∈ P, Commute y p := by
    intro y hy p hp
    let z₁ := (α y)⁻¹ * y
    let z₂ := (α (α y))⁻¹ * α y
    have hz₁_p : Commute z₁ p := hcent_diff y hy p hp
    have hz₂_p : Commute z₂ p := hcent_diff (α y) (hα_mem y hy) p hp
    have hz₁_y : Commute z₁⁻¹ y := (hcent_diff y hy y hy).inv_left
    have hy1 : α y = y * z₁⁻¹ := by simp only [z₁]; group
    have hy2 : α (α y) = y * z₁⁻¹ * z₂⁻¹ := by
      calc α (α y) = α y * z₂⁻¹ := by simp only [z₂]; group
        _ = y * z₁⁻¹ * z₂⁻¹ := by rw [hy1]
    have hcub := hcubic y hy
    rw [hy2, hy1] at hcub
    have hy3 : y ^ 3 = z₂ * z₁ ^ 2 := by
      have hrearr : (y * y * y) * (z₁⁻¹ * z₁⁻¹ * z₂⁻¹) = 1 := by
        calc (y * y * y) * (z₁⁻¹ * z₁⁻¹ * z₂⁻¹)
            = y * (y * (y * z₁⁻¹)) * z₁⁻¹ * z₂⁻¹ := by group
          _ = y * (y * (z₁⁻¹ * y)) * z₁⁻¹ * z₂⁻¹ := by rw [hz₁_y.symm.eq]
          _ = y * (y * z₁⁻¹) * (y * z₁⁻¹ * z₂⁻¹) := by group
          _ = 1 := hcub
      have hp3 : y ^ 3 = y * y * y := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]
      rw [hp3, eq_inv_of_mul_eq_one_left hrearr]
      group
    have hc_y3 : Commute (y ^ 3) p := by
      rw [hy3, sq]
      exact hz₂_p.mul_left (hz₁_p.mul_left hz₁_p)
    have hy_eq : y = y ^ 3 * y ^ 3 := by
      calc y = y ^ 5 * y := by rw [h5P y hy, one_mul]
        _ = y ^ 6 := (pow_succ y 5).symm
        _ = (y ^ 3) ^ 2 := by rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul]
        _ = y ^ 3 * y ^ 3 := sq (y ^ 3)
    rw [hy_eq]
    exact hc_y3.mul_left hc_y3
  have hbot : P ≤ ⊥ := by
    rw [← hP_perf, Subgroup.commutator_le]
    intro x hx y hy
    change ⁅x, y⁆ = 1
    exact commutatorElement_eq_one_iff_mul_comm.mpr (hP_comm x hx y hy).eq
  exact le_bot_iff.mp hbot

section FourHitsAction

variable {G Ω : Type*} [Group G] [MulAction G Ω]

private lemma not_mem_supp_iff {H : Subgroup G} {x : Ω} :
    x ∉ actSupp G Ω H ↔ ∀ h ∈ H, h • x = x := by
  change (¬ ∃ h ∈ H, h • x ≠ x) ↔ ∀ h ∈ H, h • x = x
  simp only [not_exists, not_and, not_ne_iff]

private lemma fix_inactive {H : Subgroup G} {x : Ω} (hx : x ∉ actSupp G Ω H)
    {h : G} (hh : h ∈ H) : h • x = x :=
  not_mem_supp_iff.mp hx h hh

private lemma mem_supp_smul {H : Subgroup G} {x : Ω} (hx : x ∈ actSupp G Ω H)
    {h : G} (hh : h ∈ H) : h • x ∈ actSupp G Ω H := by
  obtain ⟨k, hk, hne⟩ := hx
  refine ⟨h * k * h⁻¹, H.mul_mem (H.mul_mem hh hk) (H.inv_mem hh), ?_⟩
  intro heq
  rw [mul_smul, mul_smul, inv_smul_smul] at heq
  exact hne (MulAction.injective h heq)

private lemma mem_supp_smul_iff {H : Subgroup G} {x : Ω} {h : G} (hh : h ∈ H) :
    h • x ∈ actSupp G Ω H ↔ x ∈ actSupp G Ω H :=
  ⟨fun hx ↦ by simpa only [inv_smul_smul] using mem_supp_smul hx (H.inv_mem hh),
   fun hx ↦ mem_supp_smul hx hh⟩

private lemma not_supp_of_comm_fix {H : Subgroup G} (hH : ⁅H, H⁆ = H) {y : Ω}
    (hc : ∀ a ∈ H, ∀ b ∈ H, a • (b • y) = b • (a • y)) :
    y ∉ actSupp G Ω H := by
  rw [not_mem_supp_iff]
  have hle : H ≤ MulAction.stabilizer G y := by
    rw [← hH, Subgroup.commutator_le]
    intro a ha b hb
    change ⁅a, b⁆ • y = y
    rw [commutatorElement_def, mul_smul, mul_smul, mul_smul,
      hc a⁻¹ (H.inv_mem ha) b⁻¹ (H.inv_mem hb), smul_inv_smul, smul_inv_smul]
  exact fun h hh ↦ hle hh

private lemma pow5_smul_mod (h5 : IsExponentFive G) (g : G) (n : ℕ) (x : Ω) :
    (g ^ (n % 5)) • x = (g ^ n) • x := by
  have hdiv : n = n % 5 + 5 * (n / 5) := (Nat.mod_add_div n 5).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, h5 g, one_pow, mul_one]

private lemma inv_eq_pow4 (h5 : IsExponentFive G) (g : G) : g⁻¹ = g ^ 4 := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, h5 g]

private lemma five_steps_back (h5 : IsExponentFive G) (u : G) (x₀ x₁ x₂ x₃ x₄ : Ω)
    (s1 : u • x₀ = x₁) (s2 : u • x₁ = x₂) (s3 : u • x₂ = x₃) (s4 : u • x₃ = x₄) :
    u • x₄ = x₀ := by
  have h : (u ^ 5) • x₀ = u • x₄ := by
    have p5 : u ^ 5 = u * (u * (u * (u * u))) := by
      rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ', show (4 : ℕ) = 3 + 1 from rfl, pow_succ',
        show (3 : ℕ) = 2 + 1 from rfl, pow_succ', sq]
    rw [p5, mul_smul u, mul_smul u, mul_smul u, mul_smul u, s1, s2, s3, s4]
  rw [h5 u, one_smul] at h
  exact h.symm

/-- Equation `(1)` & `(4)` of `FourHits.md` §1 in left-action form: if `h` fixes `d = g³ • a` and
`e = g⁴ • a` on `a, b, c, d, e`, then `h • (g • (h • (g • (h • a)))) = c` and
`h • (g • (h • a)) = g⁻¹ • (h⁻¹ • c)`. -/
private lemma fourHits_eq1 (h5 : IsExponentFive G) (g h : G) (a : Ω)
    (hd : h • ((g ^ 3) • a) = (g ^ 3) • a) (he : h • ((g ^ 4) • a) = (g ^ 4) • a) :
    h • (g • (h • (g • (h • a)))) = (g ^ 2) • a ∧
      h • (g • (h • a)) = g⁻¹ • (h⁻¹ • ((g ^ 2) • a)) := by
  let u := g * h
  have s1 : u • ((g ^ 3) • a) = (g ^ 4) • a := by
    dsimp only [u]
    rw [mul_smul, hd, ← mul_smul, ← pow_succ']
  have s2 : u • ((g ^ 4) • a) = a := by
    dsimp only [u]
    rw [mul_smul, he, ← mul_smul, ← pow_succ', h5 g, one_smul]
  have s5 := five_steps_back h5 u ((g ^ 3) • a) ((g ^ 4) • a) a (u • a) (u • (u • a))
    s1 s2 rfl rfl
  dsimp only [u] at s5
  simp only [mul_smul] at s5
  have hrhs : (g ^ 3) • a = g • ((g ^ 2) • a) := by rw [← mul_smul, ← pow_succ']
  rw [hrhs] at s5
  have eq1 : h • (g • (h • (g • (h • a)))) = (g ^ 2) • a := MulAction.injective g s5
  refine ⟨eq1, ?_⟩
  have eq4 := congrArg (fun z ↦ g⁻¹ • (h⁻¹ • z)) eq1
  simpa only [inv_smul_smul] using eq4

/-- Equation `(2)` of `FourHits.md` §1 in left-action form: if `h` fixes `b = g • a`, `d = g³ • a`,
and `e = g⁴ • a`, then `(g ^ 2) • (h • a) = h⁻¹ • ((g ^ 2) • a)`, `h • (g • (h • a)) = g • (h • a)`,
and `(h • a = a ↔ h • ((g ^ 2) • a) = (g ^ 2) • a)`. -/
private lemma fourHits_eq2 (h5 : IsExponentFive G) (g h : G) (a : Ω)
    (hb : h • (g • a) = g • a) (hd : h • ((g ^ 3) • a) = (g ^ 3) • a)
    (he : h • ((g ^ 4) • a) = (g ^ 4) • a) :
    (g ^ 2) • (h • a) = h⁻¹ • ((g ^ 2) • a) ∧
      h • (g • (h • a)) = g • (h • a) ∧
      (h • a = a ↔ h • ((g ^ 2) • a) = (g ^ 2) • a) := by
  let w := g ^ 2 * h
  have s1 : w • ((g ^ 4) • a) = g • a := by
    dsimp only [w]
    rw [mul_smul, he, ← mul_smul, ← pow_add, ← pow5_smul_mod h5 g 6, show 6 % 5 = 1 from rfl,
      pow_one]
  have s2 : w • (g • a) = (g ^ 3) • a := by
    dsimp only [w]
    rw [mul_smul, hb, ← mul_smul, ← pow_succ]
  have s3 : w • ((g ^ 3) • a) = a := by
    dsimp only [w]
    rw [mul_smul, hd, ← mul_smul, ← pow_add, h5 g, one_smul]
  have s5 := five_steps_back h5 w ((g ^ 4) • a) (g • a) ((g ^ 3) • a) a (w • a) s1 s2 s3 rfl
  have he_eq : (g ^ 4) • a = (g ^ 2) • ((g ^ 2) • a) := by rw [← mul_smul, ← pow_add]
  dsimp only [w] at s5
  simp only [mul_smul] at s5
  rw [he_eq] at s5
  have hcancel := MulAction.injective (g ^ 2) s5
  have eq2a : (g ^ 2) • (h • a) = h⁻¹ • ((g ^ 2) • a) := by
    have h' := congrArg (h⁻¹ • ·) hcancel
    simpa only [inv_smul_smul] using h'
  have eq4 := (fourHits_eq1 h5 g h a hd he).2
  have eq2b : h • (g • (h • a)) = g • (h • a) := by
    rw [eq4, ← eq2a, sq, mul_smul, inv_smul_smul]
  refine ⟨eq2a, eq2b, ?_⟩
  constructor
  · intro ha
    have h' := eq2a
    rw [ha] at h'
    exact (inv_smul_eq_iff.mp h'.symm).symm
  · intro hc
    have hinv_c : h⁻¹ • ((g ^ 2) • a) = (g ^ 2) • a := inv_smul_eq_iff.mpr hc.symm
    have h' := eq2a
    rw [hinv_c] at h'
    exact MulAction.injective (g ^ 2) h'

/-- Predicate that every `g`-pentagon has at least two inactive positions (hence at most three
active positions). -/
private def AtMostThreeActive (H : Subgroup G) (g : G) : Prop :=
  ∀ x : Ω, ∃ k₁ k₂ : Fin 5, k₁ ≠ k₂ ∧
    (g ^ k₁.1) • x ∉ actSupp G Ω H ∧ (g ^ k₂.1) • x ∉ actSupp G Ω H

private lemma atMostThree_pow (h5 : IsExponentFive G) {H : Subgroup G} {g : G}
    (h3 : AtMostThreeActive (Ω := Ω) H g) (s : Fin 5) (hs : s ≠ 0) :
    AtMostThreeActive (Ω := Ω) H (g ^ s.1) := by
  intro x
  obtain ⟨k₁, k₂, hne, hk₁, hk₂⟩ := h3 x
  have hinv_ex : ∃ t : Fin 5, s * t = 1 := by
    fin_cases s
    · exact absurd rfl hs
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨4, rfl⟩
  obtain ⟨t, hst⟩ := hinv_ex
  refine ⟨t * k₁, t * k₂, fun heq ↦ hne ?_, ?_, ?_⟩
  · calc k₁ = (s * t) * k₁ := by rw [hst, one_mul]
      _ = s * (t * k₁) := mul_assoc s t k₁
      _ = s * (t * k₂) := by rw [heq]
      _ = (s * t) * k₂ := (mul_assoc s t k₂).symm
      _ = k₂ := by rw [hst, one_mul]
  · rw [← pow_mul, ← pow5_smul_mod h5 g (s.1 * (t * k₁).1)]
    have hm : (s.1 * (t * k₁).1) % 5 = k₁.1 := by
      change (s * (t * k₁)).1 = k₁.1
      rw [← mul_assoc, hst, one_mul]
    rwa [hm]
  · rw [← pow_mul, ← pow5_smul_mod h5 g (s.1 * (t * k₂).1)]
    have hm : (s.1 * (t * k₂).1) % 5 = k₂.1 := by
      change (s * (t * k₂)).1 = k₂.1
      rw [← mul_assoc, hst, one_mul]
    rwa [hm]

/-- Section 1 of `FourHits.md`: under `AtMostThreeActive H g` (`⁅H, H⁆ = H`), no pentagon has
positions `0, 2` active and `1, 3, 4` inactive. -/
private lemma exclude_two_active_02 (h5 : IsExponentFive G) {H : Subgroup G} (hH : ⁅H, H⁆ = H)
    {g : G} (h3 : AtMostThreeActive (Ω := Ω) H g) {a : Ω}
    (ha : a ∈ actSupp G Ω H) (hb : g • a ∉ actSupp G Ω H)
    (hc : (g ^ 2) • a ∈ actSupp G Ω H) (hd : (g ^ 3) • a ∉ actSupp G Ω H)
    (he : (g ^ 4) • a ∉ actSupp G Ω H) : False := by
  let c := (g ^ 2) • a
  have h_eq2_a : ∀ l ∈ H, (g ^ 2) • (l • a) = l⁻¹ • c := fun l hl ↦
    (fourHits_eq2 h5 g l a (fix_inactive hb hl) (fix_inactive hd hl) (fix_inactive he hl)).1
  have h_eq2_c : ∀ l ∈ H, ((g⁻¹) ^ 2) • (l • c) = l⁻¹ • a := by
    intro l hl
    have hb' : g⁻¹ • c ∉ actSupp G Ω H := by
      have heq : g⁻¹ • c = g • a := by
        change g⁻¹ • ((g ^ 2) • a) = _; rw [sq, mul_smul, inv_smul_smul]
      rwa [heq]
    have hd' : (g⁻¹ ^ 3) • c ∉ actSupp G Ω H := by
      have heq : (g⁻¹ ^ 3) • c = (g ^ 4) • a := by
        rw [inv_eq_pow4 h5 g, ← pow_mul, ← mul_smul, ← pow_add,
          ← pow5_smul_mod h5 g 14, show 14 % 5 = 4 from rfl]
      rwa [heq]
    have he' : (g⁻¹ ^ 4) • c ∉ actSupp G Ω H := by
      have heq : (g⁻¹ ^ 4) • c = (g ^ 3) • a := by
        rw [inv_eq_pow4 h5 g, ← pow_mul, ← mul_smul, ← pow_add,
          ← pow5_smul_mod h5 g 18, show 18 % 5 = 3 from rfl]
      rwa [heq]
    have ha_eq : (g⁻¹ ^ 2) • c = a := by
      change (g⁻¹ ^ 2) • ((g ^ 2) • a) = a
      rw [← mul_smul, inv_pow, inv_mul_cancel, one_smul]
    simpa only [ha_eq] using
      (fourHits_eq2 h5 g⁻¹ l c (fix_inactive hb' hl) (fix_inactive hd' hl) (fix_inactive he' hl)).1
  let ξ : G → Ω := fun l ↦ g • (l • a)
  let ρ : G → Ω := fun l ↦ (g ^ 3) • (l • a)
  let σ : G → Ω := fun l ↦ (g ^ 4) • (l • a)
  -- At most one of ξ l, ρ l, σ l lies in actSupp:
  have hatmost1 : ∀ l ∈ H,
      (ξ l ∈ actSupp G Ω H → ρ l ∉ actSupp G Ω H ∧ σ l ∉ actSupp G Ω H) ∧
      (ρ l ∈ actSupp G Ω H → σ l ∉ actSupp G Ω H) := by
    intro l hl
    have h0 : (g ^ 0) • (l • a) ∈ actSupp G Ω H := by simpa using mem_supp_smul ha hl
    have h2 : (g ^ 2) • (l • a) ∈ actSupp G Ω H := by
      rw [h_eq2_a l hl]; exact mem_supp_smul hc (H.inv_mem hl)
    obtain ⟨k₁, k₂, hne, hk₁, hk₂⟩ := h3 (l • a)
    have hk₁_ne0 : k₁ ≠ 0 := fun h0' ↦ hk₁ (h0' ▸ h0)
    have hk₁_ne2 : k₁ ≠ 2 := fun h2' ↦ hk₁ (h2' ▸ h2)
    have hk₂_ne0 : k₂ ≠ 0 := fun h0' ↦ hk₂ (h0' ▸ h0)
    have hk₂_ne2 : k₂ ≠ 2 := fun h2' ↦ hk₂ (h2' ▸ h2)
    refine ⟨fun hξ ↦ ?_, fun hρ ↦ ?_⟩
    · have hk₁_ne1 : k₁ ≠ 1 := fun h1' ↦ hk₁ (by simpa [h1', pow_one] using hξ)
      have hk₂_ne1 : k₂ ≠ 1 := fun h1' ↦ hk₂ (by simpa [h1', pow_one] using hξ)
      fin_cases k₁ <;> fin_cases k₂ <;>
        first
        | exact absurd rfl hne
        | exact absurd rfl hk₁_ne0
        | exact absurd rfl hk₁_ne1
        | exact absurd rfl hk₁_ne2
        | exact absurd rfl hk₂_ne0
        | exact absurd rfl hk₂_ne1
        | exact absurd rfl hk₂_ne2
        | exact ⟨hk₁, hk₂⟩
        | exact ⟨hk₂, hk₁⟩
    · have hk₁_ne3 : k₁ ≠ 3 := fun h3' ↦ hk₁ (h3' ▸ hρ)
      have hk₂_ne3 : k₂ ≠ 3 := fun h3' ↦ hk₂ (h3' ▸ hρ)
      by_contra hσ
      have hk₁_ne4 : k₁ ≠ 4 := fun h4' ↦ hk₁ (h4' ▸ hσ)
      fin_cases k₁
      · exact hk₁_ne0 rfl
      · fin_cases k₂
        · exact hk₂_ne0 rfl
        · exact hne rfl
        · exact hk₂_ne2 rfl
        · exact hk₂_ne3 rfl
        · exact hk₂ hσ
      · exact hk₁_ne2 rfl
      · exact hk₁_ne3 rfl
      · exact hk₁_ne4 rfl
  -- Core hg² cycle calculation when ξ l ∈ A and σ m ∉ A:
  have hξ_step_of_σ_inact : ∀ (g₀ : G) (a₀ c₀ : Ω),
      (∀ l ∈ H, (g₀ ^ 2) • (l • a₀) = l⁻¹ • c₀) →
      ∀ l ∈ H, ∀ h ∈ H,
        (g₀ ^ 3) • (l • a₀) ∉ actSupp G Ω H →
        (g₀ ^ 4) • ((h * l * h⁻¹) • a₀) ∉ actSupp G Ω H →
        g₀ • ((h * l * h⁻¹) • a₀) = h⁻¹ • (g₀ • (l • a₀)) := by
    intro g₀ a₀ c₀ heq2 l hl h hh hρ_l hσ_m
    let m := h * l * h⁻¹
    have hm : m ∈ H := H.mul_mem (H.mul_mem hh hl) (H.inv_mem hh)
    let u := g₀ ^ 2 * h
    have s1 : u • (l • a₀) = (h * l)⁻¹ • c₀ := by
      dsimp only [u]
      rw [mul_smul, ← mul_smul h l, heq2 (h * l) (H.mul_mem hh hl)]
    have s2 : u • ((h * l)⁻¹ • c₀) = (g₀ ^ 4) • (m • a₀) := by
      dsimp only [u]
      have hm_inv : h * (h * l)⁻¹ = m⁻¹ := by simp only [m]; group
      rw [mul_smul, ← mul_smul h (h * l)⁻¹, hm_inv, ← heq2 m hm, ← mul_smul, ← pow_add]
    have s3 : u • ((g₀ ^ 4) • (m • a₀)) = g₀ • (m • a₀) := by
      dsimp only [u]
      rw [mul_smul, fix_inactive hσ_m hh, ← mul_smul, ← pow_add,
        ← pow5_smul_mod h5 g₀ 6, show 6 % 5 = 1 from rfl, pow_one]
    have s0 : u • ((g₀ ^ 3) • (l • a₀)) = l • a₀ := by
      dsimp only [u]
      rw [mul_smul, fix_inactive hρ_l hh, ← mul_smul, ← pow_add, h5 g₀, one_smul]
    have s5 := five_steps_back h5 u ((g₀ ^ 3) • (l • a₀)) (l • a₀) ((h * l)⁻¹ • c₀)
      ((g₀ ^ 4) • (m • a₀)) (g₀ • (m • a₀)) s0 s1 s2 s3
    dsimp only [u] at s5
    rw [mul_smul] at s5
    have hrhs : (g₀ ^ 3) • (l • a₀) = (g₀ ^ 2) • (g₀ • (l • a₀)) := by
      rw [← mul_smul (g₀ ^ 2) g₀, ← pow_succ]
    rw [hrhs] at s5
    have hcancel := MulAction.injective (g₀ ^ 2) s5
    exact (inv_smul_eq_iff.mpr hcancel.symm).symm
  -- Equation (3): if ξ l ∈ A, then ξ (h * l * h⁻¹) = h⁻¹ • ξ l for ALL h ∈ H:
  have hξ_inact : ∀ l ∈ H, ξ l ∉ actSupp G Ω H := by
    intro l₀ hl₀ hξ₀
    have heq3 : ∀ l ∈ H, ξ l ∈ actSupp G Ω H → ∀ h ∈ H, ξ (h * l * h⁻¹) = h⁻¹ • ξ l := by
      intro l hl hξl h hh
      let m := h * l * h⁻¹
      have hm : m ∈ H := H.mul_mem (H.mul_mem hh hl) (H.inv_mem hh)
      have hρ_l : ρ l ∉ actSupp G Ω H := (hatmost1 l hl).1 hξl |>.1
      by_cases hσ_m : σ m ∉ actSupp G Ω H
      · exact hξ_step_of_σ_inact g a c h_eq2_a l hl h hh hρ_l hσ_m
      · have hσ_m_in : σ m ∈ actSupp G Ω H := not_not.mp hσ_m
        have hρ_m : ρ m ∉ actSupp G Ω H := by
          by_contra hρ_in
          exact ((hatmost1 m hm).2 hρ_in) hσ_m_in
        -- Reverse cycle: step g⁻¹, endpoints c and a, element l⁻¹ (with m' = h * l⁻¹ * h⁻¹ = m⁻¹)
        have hξ_rev : ∀ u ∈ H, g⁻¹ • (u⁻¹ • c) = ξ u := by
          intro u hu
          rw [← h_eq2_a u hu, sq, mul_smul, inv_smul_smul]
        have hρ'_l : (g⁻¹ ^ 3) • (l⁻¹ • c) ∉ actSupp G Ω H := by
          have heq : (g⁻¹ ^ 3) • (l⁻¹ • c) = σ l := by
            rw [← h_eq2_a l hl, inv_eq_pow4 h5 g, ← pow_mul, ← mul_smul, ← pow_add,
              ← pow5_smul_mod h5 g 14, show 14 % 5 = 4 from rfl]
          rw [heq]
          exact (hatmost1 l hl).1 hξl |>.2
        have hm_inv_eq : h * l⁻¹ * h⁻¹ = m⁻¹ := by simp only [m]; group
        have hσ'_m : (g⁻¹ ^ 4) • ((h * l⁻¹ * h⁻¹) • c) ∉ actSupp G Ω H := by
          rw [hm_inv_eq, ← h_eq2_a m hm]
          have heq : (g⁻¹ ^ 4) • ((g ^ 2) • (m • a)) = ρ m := by
            rw [inv_eq_pow4 h5 g, ← pow_mul, ← mul_smul, ← pow_add,
              ← pow5_smul_mod h5 g 18, show 18 % 5 = 3 from rfl]
          rwa [heq]
        have hres := hξ_step_of_σ_inact g⁻¹ c a h_eq2_c l⁻¹ (H.inv_mem hl) h hh hρ'_l hσ'_m
        rw [hm_inv_eq, hξ_rev m hm, hξ_rev l hl] at hres
        exact hres
    have hcomm_ξ : ∀ u ∈ H, ∀ v ∈ H, u • (v • ξ l₀) = v • (u • ξ l₀) := by
      intro u hu v hv
      have hu' := H.inv_mem hu
      have hv' := H.inv_mem hv
      let m₁ := v⁻¹ * l₀ * v
      have hm₁ : m₁ ∈ H := H.mul_mem (H.mul_mem hv' hl₀) (by simpa using hv)
      have he1 : ξ m₁ = v • ξ l₀ := by
        simpa only [inv_inv] using heq3 l₀ hl₀ hξ₀ v⁻¹ hv'
      have hξ_m₁ : ξ m₁ ∈ actSupp G Ω H := by rw [he1]; exact mem_supp_smul hξ₀ hv
      have he2 : ξ (u⁻¹ * m₁ * u) = u • (v • ξ l₀) := by
        rw [← he1]
        simpa only [inv_inv] using heq3 m₁ hm₁ hξ_m₁ u⁻¹ hu'
      have he3 : ξ (u⁻¹ * m₁ * u) = (v * u) • ξ l₀ := by
        have huv : u⁻¹ * v⁻¹ ∈ H := H.mul_mem hu' hv'
        have h' := heq3 l₀ hl₀ hξ₀ (u⁻¹ * v⁻¹) huv
        have hm_eq : (u⁻¹ * v⁻¹) * l₀ * (u⁻¹ * v⁻¹)⁻¹ = u⁻¹ * m₁ * u := by simp only [m₁]; group
        have hi : (u⁻¹ * v⁻¹)⁻¹ = v * u := by group
        rw [hm_eq, hi] at h'
        exact h'
      rw [← he2, he3, mul_smul]
    exact not_supp_of_comm_fix hH hcomm_ξ hξ₀
  -- Now all ξ l are inactive; exclude active ρ l via the g * h cycle:
  have hρ_step : ∀ (g₀ : G) (a₀ c₀ : Ω),
      (∀ l ∈ H, (g₀ ^ 2) • (l • a₀) = l⁻¹ • c₀) →
      (∀ l ∈ H, g₀ • (l • a₀) ∉ actSupp G Ω H) →
      ∀ l ∈ H, ∀ h ∈ H,
        (g₀ ^ 4) • (l • a₀) ∉ actSupp G Ω H →
        (g₀ ^ 3) • ((h * l * h⁻¹) • a₀) = h⁻¹ • ((g₀ ^ 3) • (l • a₀)) := by
    intro g₀ a₀ c₀ heq2 hξ_all l hl h hh hσ_l
    let m := h * l * h⁻¹
    have hm : m ∈ H := H.mul_mem (H.mul_mem hh hl) (H.inv_mem hh)
    let v := g₀ * h
    have s0 : v • ((g₀ ^ 4) • (l • a₀)) = l • a₀ := by
      dsimp only [v]
      rw [mul_smul, fix_inactive hσ_l hh, ← mul_smul, ← pow_succ', h5 g₀, one_smul]
    have s1 : v • (l • a₀) = g₀ • ((h * l) • a₀) := by
      dsimp only [v]; rw [mul_smul, mul_smul]
    have s2 : v • (g₀ • ((h * l) • a₀)) = (h * l)⁻¹ • c₀ := by
      dsimp only [v]
      rw [mul_smul, fix_inactive (hξ_all (h * l) (H.mul_mem hh hl)) hh, ← mul_smul, ← sq,
        heq2 (h * l) (H.mul_mem hh hl)]
    have s3 : v • ((h * l)⁻¹ • c₀) = (g₀ ^ 3) • (m • a₀) := by
      dsimp only [v]
      have hm_inv : h * (h * l)⁻¹ = m⁻¹ := by simp only [m]; group
      rw [mul_smul, ← mul_smul h (h * l)⁻¹, hm_inv, ← heq2 m hm, ← mul_smul, ← pow_succ']
    have s5 := five_steps_back h5 v ((g₀ ^ 4) • (l • a₀)) (l • a₀) (g₀ • ((h * l) • a₀))
      ((h * l)⁻¹ • c₀) ((g₀ ^ 3) • (m • a₀)) s0 s1 s2 s3
    dsimp only [v] at s5
    rw [mul_smul] at s5
    have hrhs : (g₀ ^ 4) • (l • a₀) = g₀ • ((g₀ ^ 3) • (l • a₀)) := by
      rw [← mul_smul g₀ (g₀ ^ 3), ← pow_succ']
    rw [hrhs] at s5
    exact (inv_smul_eq_iff.mpr (MulAction.injective g₀ s5).symm).symm
  have hρ_inact : ∀ l ∈ H, ρ l ∉ actSupp G Ω H := by
    intro l₀ hl₀ hρ₀
    have heq_ρ : ∀ l ∈ H, ρ l ∈ actSupp G Ω H → ∀ h ∈ H, ρ (h * l * h⁻¹) = h⁻¹ • ρ l :=
      fun l hl hρl h hh ↦ hρ_step g a c h_eq2_a hξ_inact l hl h hh ((hatmost1 l hl).2 hρl)
    have hcomm_ρ : ∀ u ∈ H, ∀ v ∈ H, u • (v • ρ l₀) = v • (u • ρ l₀) := by
      intro u hu v hv
      have hu' := H.inv_mem hu
      have hv' := H.inv_mem hv
      let m₁ := v⁻¹ * l₀ * v
      have hm₁ : m₁ ∈ H := H.mul_mem (H.mul_mem hv' hl₀) (by simpa using hv)
      have he1 : ρ m₁ = v • ρ l₀ := by simpa only [inv_inv] using heq_ρ l₀ hl₀ hρ₀ v⁻¹ hv'
      have hρ_m₁ : ρ m₁ ∈ actSupp G Ω H := by rw [he1]; exact mem_supp_smul hρ₀ hv
      have he2 : ρ (u⁻¹ * m₁ * u) = u • (v • ρ l₀) := by
        rw [← he1]; simpa only [inv_inv] using heq_ρ m₁ hm₁ hρ_m₁ u⁻¹ hu'
      have he3 : ρ (u⁻¹ * m₁ * u) = (v * u) • ρ l₀ := by
        have h' := heq_ρ l₀ hl₀ hρ₀ (u⁻¹ * v⁻¹) (H.mul_mem hu' hv')
        have hm_eq : (u⁻¹ * v⁻¹) * l₀ * (u⁻¹ * v⁻¹)⁻¹ = u⁻¹ * m₁ * u := by simp only [m₁]; group
        have hi : (u⁻¹ * v⁻¹)⁻¹ = v * u := by group
        rw [hm_eq, hi] at h'
        exact h'
      rw [← he2, he3, mul_smul]
    exact not_supp_of_comm_fix hH hcomm_ρ hρ₀
  have hσ_inact : ∀ l ∈ H, σ l ∉ actSupp G Ω H := by
    intro l₀ hl₀ hσ₀
    have hξ'_all : ∀ u ∈ H, g⁻¹ • (u • c) ∉ actSupp G Ω H := by
      intro u hu
      have heq : g⁻¹ • (u • c) = ξ u⁻¹ := by
        have h1 := h_eq2_a u⁻¹ (H.inv_mem hu)
        rw [inv_inv] at h1
        rw [← h1, sq, mul_smul, inv_smul_smul]
      rw [heq]
      exact hξ_inact u⁻¹ (H.inv_mem hu)
    have hρ'_eq_σ : ∀ u ∈ H, (g⁻¹ ^ 3) • (u • c) = σ u⁻¹ := by
      intro u hu
      have h1 := h_eq2_a u⁻¹ (H.inv_mem hu)
      rw [inv_inv] at h1
      rw [← h1, inv_eq_pow4 h5 g, ← pow_mul, ← mul_smul, ← pow_add,
        ← pow5_smul_mod h5 g 14, show 14 % 5 = 4 from rfl]
    have hσ'_eq_ρ : ∀ u ∈ H, (g⁻¹ ^ 4) • (u • c) = ρ u⁻¹ := by
      intro u hu
      have h1 := h_eq2_a u⁻¹ (H.inv_mem hu)
      rw [inv_inv] at h1
      rw [← h1, inv_eq_pow4 h5 g, ← pow_mul, ← mul_smul, ← pow_add,
        ← pow5_smul_mod h5 g 18, show 18 % 5 = 3 from rfl]
    have heq_σ : ∀ u ∈ H, ∀ h ∈ H, σ ((h * u * h⁻¹)⁻¹) = h⁻¹ • σ u⁻¹ := by
      intro u hu h hh
      rw [← hρ'_eq_σ (h * u * h⁻¹) (H.mul_mem (H.mul_mem hh hu) (H.inv_mem hh)),
        ← hρ'_eq_σ u hu]
      refine hρ_step g⁻¹ c a h_eq2_c hξ'_all u hu h hh ?_
      rw [hσ'_eq_ρ u hu]
      exact hρ_inact u⁻¹ (H.inv_mem hu)
    have hcomm_σ : ∀ u ∈ H, ∀ v ∈ H, u • (v • σ l₀) = v • (u • σ l₀) := by
      intro u hu v hv
      have hu' := H.inv_mem hu
      have hv' := H.inv_mem hv
      have he1 : σ (v⁻¹ * l₀ * v) = v • σ l₀ := by
        have h' := heq_σ l₀⁻¹ (H.inv_mem hl₀) v⁻¹ hv'
        have hi : (v⁻¹ * l₀⁻¹ * (v⁻¹)⁻¹)⁻¹ = v⁻¹ * l₀ * v := by group
        rw [hi, inv_inv, inv_inv] at h'
        exact h'
      let m₁ := v⁻¹ * l₀ * v
      have hm₁ : m₁ ∈ H := H.mul_mem (H.mul_mem hv' hl₀) (by simpa using hv)
      have he2 : σ (u⁻¹ * m₁ * u) = u • (v • σ l₀) := by
        rw [← he1]
        have h' := heq_σ m₁⁻¹ (H.inv_mem hm₁) u⁻¹ hu'
        have hi : (u⁻¹ * m₁⁻¹ * (u⁻¹)⁻¹)⁻¹ = u⁻¹ * m₁ * u := by group
        rw [hi, inv_inv, inv_inv] at h'
        exact h'
      have he3 : σ (u⁻¹ * m₁ * u) = (v * u) • σ l₀ := by
        have h' := heq_σ l₀⁻¹ (H.inv_mem hl₀) (u⁻¹ * v⁻¹) (H.mul_mem hu' hv')
        have hi1 : ((u⁻¹ * v⁻¹) * l₀⁻¹ * (u⁻¹ * v⁻¹)⁻¹)⁻¹ = u⁻¹ * m₁ * u := by
          simp only [m₁]; group
        have hi2 : (u⁻¹ * v⁻¹)⁻¹ = v * u := by group
        rw [hi1, hi2, inv_inv] at h'
        exact h'
      rw [← he2, he3, mul_smul]
    exact not_supp_of_comm_fix hH hcomm_σ hσ₀
  -- Now ξ l, ρ l, σ l are all inactive for every l ∈ H; apply (2) at l • a:
  have hcomm_c : ∀ u ∈ H, ∀ v ∈ H, u • (v • c) = v • (u • c) := by
    intro u hu v hv
    have hu' := H.inv_mem hu
    have hv' := H.inv_mem hv
    have h1 : (g ^ 2) • (u⁻¹ • (v⁻¹ • a)) = u • (v • c) := by
      have h_la := (fourHits_eq2 h5 g u⁻¹ (v⁻¹ • a)
        (fix_inactive (hξ_inact v⁻¹ hv') hu')
        (fix_inactive (hρ_inact v⁻¹ hv') hu')
        (fix_inactive (hσ_inact v⁻¹ hv') hu')).1
      rw [h_eq2_a v⁻¹ hv', inv_inv, inv_inv] at h_la
      exact h_la
    have h2 : (g ^ 2) • ((u⁻¹ * v⁻¹) • a) = v • (u • c) := by
      rw [h_eq2_a (u⁻¹ * v⁻¹) (H.mul_mem hu' hv')]
      have hi : (u⁻¹ * v⁻¹)⁻¹ = v * u := by group
      rw [hi, mul_smul]
    rw [← h1, ← mul_smul u⁻¹ v⁻¹, h2]
  exact not_supp_of_comm_fix hH hcomm_c hc

/-- Under `AtMostThreeActive H g` (`⁅H, H⁆ = H`), every active point has **exact** active count `3`
on its `g`-pentagon (no `1`-active or `2`-active pentagon meets `actSupp G Ω H`). -/
private lemma exact_three_of_atMostThree (h5 : IsExponentFive G) {H : Subgroup G} (hH : ⁅H, H⁆ = H)
    {g : G} (h3 : AtMostThreeActive (Ω := Ω) H g) {x : Ω} (hx : x ∈ actSupp G Ω H) :
    ¬ (∃ k₁ k₂ k₃ : Fin 5, k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ ∧
        (g ^ k₁.1) • x ∉ actSupp G Ω H ∧ (g ^ k₂.1) • x ∉ actSupp G Ω H ∧
        (g ^ k₃.1) • x ∉ actSupp G Ω H) := by
  rintro ⟨k₁, k₂, k₃, h12, h13, h23, hk₁, hk₂, hk₃⟩
  -- First, no pentagon has 4 inactive positions (1 active position):
  have hno1 : ∀ g' : G, AtMostThreeActive (Ω := Ω) H g' →
      ¬ (g' • x ∉ actSupp G Ω H ∧ (g' ^ 2) • x ∉ actSupp G Ω H ∧
          (g' ^ 3) • x ∉ actSupp G Ω H ∧ (g' ^ 4) • x ∉ actSupp G Ω H) := by
    intro g' _ ⟨i1, i2, i3, i4⟩
    obtain ⟨h, hh, hne⟩ := hx
    apply hne
    let u := h * g'
    have s1 : u • x = g' • x := by
      dsimp only [u]; rw [mul_smul]; exact fix_inactive i1 hh
    have s2 : u • (g' • x) = (g' ^ 2) • x := by
      dsimp only [u]; rw [mul_smul, ← mul_smul g' g', ← sq]; exact fix_inactive i2 hh
    have s3 : u • ((g' ^ 2) • x) = (g' ^ 3) • x := by
      dsimp only [u]; rw [mul_smul, ← mul_smul g' (g' ^ 2), ← pow_succ']; exact fix_inactive i3 hh
    have s4 : u • ((g' ^ 3) • x) = (g' ^ 4) • x := by
      dsimp only [u]; rw [mul_smul, ← mul_smul g' (g' ^ 3), ← pow_succ']; exact fix_inactive i4 hh
    have s5 := five_steps_back h5 u x (g' • x) ((g' ^ 2) • x) ((g' ^ 3) • x) ((g' ^ 4) • x)
      s1 s2 s3 s4
    dsimp only [u] at s5
    rw [mul_smul, ← mul_smul g' (g' ^ 4), ← pow_succ', h5 g', one_smul] at s5
    exact s5
  have hk₁_0 : k₁ ≠ 0 := fun h0 ↦ hk₁ (by simpa [h0] using hx)
  have hk₂_0 : k₂ ≠ 0 := fun h0 ↦ hk₂ (by simpa [h0] using hx)
  have hk₃_0 : k₃ ≠ 0 := fun h0 ↦ hk₃ (by simpa [h0] using hx)
  obtain ⟨s, hs0, hrs_all⟩ := fin5_missing_step k₁ k₂ k₃ hk₁_0 hk₂_0 hk₃_0 h12 h13 h23
  let g' := g ^ s.1
  have h3' := atMostThree_pow h5 h3 s hs0
  have hinact' : ∀ r : Fin 5, r ≠ 0 → r ≠ 2 → (g' ^ r.1) • x ∉ actSupp G Ω H := by
    intro r hr0 hr2
    rw [show (g' ^ r.1) • x = (g ^ (r * s).1) • x by
      dsimp only [g']
      rw [← pow_mul, ← pow5_smul_mod h5 g (s.1 * r.1), mul_comm s.1 r.1]
      rfl]
    rcases hrs_all r hr0 hr2 with e1 | e2 | e3
    · rwa [e1]
    · rwa [e2]
    · rwa [e3]
  have hb' : g' • x ∉ actSupp G Ω H := by
    simpa only [Fin.val_one, pow_one] using hinact' 1 (by decide) (by decide)
  have hd' := hinact' 3 (by decide) (by decide)
  have he' := hinact' 4 (by decide) (by decide)
  have hc' : (g' ^ 2) • x ∈ actSupp G Ω H := by
    by_contra hnc'
    exact hno1 g' h3' ⟨hb', hnc', hd', he'⟩
  exact exclude_two_active_02 h5 hH h3' hx hb' hc' hd' he'

/-- The six exact-`3` position types `(a, b, c, U, V, Z)` of `FourHits.md` §2. -/
private def isTypeIa (H : Subgroup G) (g : G) (x : Ω) : Prop :=
  x ∈ actSupp G Ω H ∧ g • x ∈ actSupp G Ω H ∧ (g ^ 2) • x ∈ actSupp G Ω H ∧
    (g ^ 3) • x ∉ actSupp G Ω H ∧ (g ^ 4) • x ∉ actSupp G Ω H

private def isTypeIb (H : Subgroup G) (g : G) (x : Ω) : Prop :=
  x ∈ actSupp G Ω H ∧ g • x ∈ actSupp G Ω H ∧ (g ^ 2) • x ∉ actSupp G Ω H ∧
    (g ^ 3) • x ∉ actSupp G Ω H ∧ (g ^ 4) • x ∈ actSupp G Ω H

private def isTypeIc (H : Subgroup G) (g : G) (x : Ω) : Prop :=
  x ∈ actSupp G Ω H ∧ g • x ∉ actSupp G Ω H ∧ (g ^ 2) • x ∉ actSupp G Ω H ∧
    (g ^ 3) • x ∈ actSupp G Ω H ∧ (g ^ 4) • x ∈ actSupp G Ω H

private def isTypeIIU (H : Subgroup G) (g : G) (x : Ω) : Prop :=
  x ∈ actSupp G Ω H ∧ g • x ∉ actSupp G Ω H ∧ (g ^ 2) • x ∈ actSupp G Ω H ∧
    (g ^ 3) • x ∉ actSupp G Ω H ∧ (g ^ 4) • x ∈ actSupp G Ω H

private def isTypeIIV (H : Subgroup G) (g : G) (x : Ω) : Prop :=
  x ∈ actSupp G Ω H ∧ g • x ∉ actSupp G Ω H ∧ (g ^ 2) • x ∈ actSupp G Ω H ∧
    (g ^ 3) • x ∈ actSupp G Ω H ∧ (g ^ 4) • x ∉ actSupp G Ω H

private def isTypeIIZ (H : Subgroup G) (g : G) (x : Ω) : Prop :=
  x ∈ actSupp G Ω H ∧ g • x ∈ actSupp G Ω H ∧ (g ^ 2) • x ∉ actSupp G Ω H ∧
    (g ^ 3) • x ∈ actSupp G Ω H ∧ (g ^ 4) • x ∉ actSupp G Ω H

private def isTypeI (H : Subgroup G) (g : G) (x : Ω) : Prop :=
  isTypeIa H g x ∨ isTypeIb H g x ∨ isTypeIc H g x

private lemma smul_g_pow (h5 : IsExponentFive G) (g : G) (b : ℕ) (w : Ω) :
    g • ((g ^ b) • w) = (g ^ ((b + 1) % 5)) • w := by
  rw [← mul_smul, ← pow_succ', ← pow5_smul_mod h5 g (b + 1)]

private lemma smul_pow_g (h5 : IsExponentFive G) (g : G) (a : ℕ) (w : Ω) :
    (g ^ a) • (g • w) = (g ^ ((a + 1) % 5)) • w := by
  rw [← mul_smul, ← pow_succ, ← pow5_smul_mod h5 g (a + 1)]

private lemma smul_pow_pow (h5 : IsExponentFive G) (g : G) (a b : ℕ) (w : Ω) :
    (g ^ a) • ((g ^ b) • w) = (g ^ ((a + b) % 5)) • w := by
  rw [← mul_smul, ← pow_add, ← pow5_smul_mod h5 g (a + b)]

private lemma shift_Ia_g (h5 : IsExponentFive G) {H : Subgroup G} {g : G} {w : Ω}
    (hw : isTypeIa H g w) : isTypeIb H g (g • w) :=
  ⟨hw.2.1, by rw [← mul_smul, ← sq]; exact hw.2.2.1,
   by rw [smul_pow_g h5 g 2 w]; exact hw.2.2.2.1,
   by rw [smul_pow_g h5 g 3 w]; exact hw.2.2.2.2,
   by rw [smul_pow_g h5 g 4 w, show (4 + 1) % 5 = 0 from rfl, pow_zero, one_smul]; exact hw.1⟩

private lemma shift_Ia_g2 (h5 : IsExponentFive G) {H : Subgroup G} {g : G} {w : Ω}
    (hw : isTypeIa H g w) : isTypeIc H g ((g ^ 2) • w) :=
  ⟨hw.2.2.1, by rw [smul_g_pow h5 g 2 w]; exact hw.2.2.2.1,
   by rw [smul_pow_pow h5 g 2 2 w]; exact hw.2.2.2.2,
   by rw [smul_pow_pow h5 g 3 2 w, show (3 + 2) % 5 = 0 from rfl, pow_zero, one_smul]; exact hw.1,
   by rw [smul_pow_pow h5 g 4 2 w, show (4 + 2) % 5 = 1 from rfl, pow_one]; exact hw.2.1⟩

private lemma shift_Ib_g (h5 : IsExponentFive G) {H : Subgroup G} {g : G} {w : Ω}
    (hw : isTypeIb H g w) : isTypeIc H g (g • w) :=
  ⟨hw.2.1, by rw [← mul_smul, ← sq]; exact hw.2.2.1,
   by rw [smul_pow_g h5 g 2 w]; exact hw.2.2.2.1,
   by rw [smul_pow_g h5 g 3 w]; exact hw.2.2.2.2,
   by rw [smul_pow_g h5 g 4 w, show (4 + 1) % 5 = 0 from rfl, pow_zero, one_smul]; exact hw.1⟩

private lemma shift_Ib_g4 (h5 : IsExponentFive G) {H : Subgroup G} {g : G} {w : Ω}
    (hw : isTypeIb H g w) : isTypeIa H g ((g ^ 4) • w) :=
  ⟨hw.2.2.2.2,
   by rw [smul_g_pow h5 g 4 w, show (4 + 1) % 5 = 0 from rfl, pow_zero, one_smul]; exact hw.1,
   by rw [smul_pow_pow h5 g 2 4 w, show (2 + 4) % 5 = 1 from rfl, pow_one]; exact hw.2.1,
   by rw [smul_pow_pow h5 g 3 4 w]; exact hw.2.2.1,
   by rw [smul_pow_pow h5 g 4 4 w]; exact hw.2.2.2.1⟩

private lemma shift_Ic_g3 (h5 : IsExponentFive G) {H : Subgroup G} {g : G} {w : Ω}
    (hw : isTypeIc H g w) : isTypeIa H g ((g ^ 3) • w) :=
  ⟨hw.2.2.2.1, by rw [smul_g_pow h5 g 3 w]; exact hw.2.2.2.2,
   by rw [smul_pow_pow h5 g 2 3 w, show (2 + 3) % 5 = 0 from rfl, pow_zero, one_smul]; exact hw.1,
   by rw [smul_pow_pow h5 g 3 3 w, show (3 + 3) % 5 = 1 from rfl, pow_one]; exact hw.2.1,
   by rw [smul_pow_pow h5 g 4 3 w]; exact hw.2.2.1⟩

private lemma shift_Ic_g4 (h5 : IsExponentFive G) {H : Subgroup G} {g : G} {w : Ω}
    (hw : isTypeIc H g w) : isTypeIb H g ((g ^ 4) • w) :=
  ⟨hw.2.2.2.2,
   by rw [smul_g_pow h5 g 4 w, show (4 + 1) % 5 = 0 from rfl, pow_zero, one_smul]; exact hw.1,
   by rw [smul_pow_pow h5 g 2 4 w, show (2 + 4) % 5 = 1 from rfl, pow_one]; exact hw.2.1,
   by rw [smul_pow_pow h5 g 3 4 w]; exact hw.2.2.1,
   by rw [smul_pow_pow h5 g 4 4 w]; exact hw.2.2.2.1⟩

private lemma classify_six_types (h5 : IsExponentFive G) {H : Subgroup G} (hH : ⁅H, H⁆ = H)
    {g : G} (h3 : AtMostThreeActive (Ω := Ω) H g) {x : Ω} (hx : x ∈ actSupp G Ω H) :
    isTypeIa H g x ∨ isTypeIb H g x ∨ isTypeIc H g x ∨
      isTypeIIU H g x ∨ isTypeIIV H g x ∨ isTypeIIZ H g x := by
  have hno3 := exact_three_of_atMostThree h5 hH h3 hx
  obtain ⟨k₁, k₂, hne, hk₁, hk₂⟩ := h3 x
  by_cases p1 : g • x ∈ actSupp G Ω H <;>
  by_cases p2 : (g ^ 2) • x ∈ actSupp G Ω H <;>
  by_cases p3 : (g ^ 3) • x ∈ actSupp G Ω H <;>
  by_cases p4 : (g ^ 4) • x ∈ actSupp G Ω H
  · exfalso; fin_cases k₁
    · exact hk₁ (by simpa using hx)
    · exact hk₁ (by simpa only [Fin.val_one, pow_one] using p1)
    · exact hk₁ p2
    · exact hk₁ p3
    · exact hk₁ p4
  · exfalso; fin_cases k₁ <;> fin_cases k₂ <;>
      first | exact hne rfl | exact hk₁ (by simpa using hx) | exact hk₂ (by simpa using hx)
            | exact hk₁ (by simpa only [pow_one] using p1)
            | exact hk₂ (by simpa only [pow_one] using p1)
            | exact hk₁ p2 | exact hk₂ p2 | exact hk₁ p3 | exact hk₂ p3
  · exfalso; fin_cases k₁ <;> fin_cases k₂ <;>
      first | exact hne rfl | exact hk₁ (by simpa using hx) | exact hk₂ (by simpa using hx)
            | exact hk₁ (by simpa only [pow_one] using p1)
            | exact hk₂ (by simpa only [pow_one] using p1)
            | exact hk₁ p2 | exact hk₂ p2 | exact hk₁ p4 | exact hk₂ p4
  · exact Or.inl ⟨hx, p1, p2, p3, p4⟩
  · exfalso; fin_cases k₁ <;> fin_cases k₂ <;>
      first | exact hne rfl | exact hk₁ (by simpa using hx) | exact hk₂ (by simpa using hx)
            | exact hk₁ (by simpa only [pow_one] using p1)
            | exact hk₂ (by simpa only [pow_one] using p1)
            | exact hk₁ p3 | exact hk₂ p3 | exact hk₁ p4 | exact hk₂ p4
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, p1, p2, p3, p4⟩))))
  · exact Or.inr (Or.inl ⟨hx, p1, p2, p3, p4⟩)
  · exfalso; exact hno3 ⟨2, 3, 4, by decide, by decide, by decide, p2, p3, p4⟩
  · exfalso; fin_cases k₁ <;> fin_cases k₂ <;>
      first | exact hne rfl | exact hk₁ (by simpa using hx) | exact hk₂ (by simpa using hx)
            | exact hk₁ p2 | exact hk₂ p2 | exact hk₁ p3 | exact hk₂ p3
            | exact hk₁ p4 | exact hk₂ p4
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, p1, p2, p3, p4⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, p1, p2, p3, p4⟩)))
  · exfalso
    exact hno3 ⟨1, 3, 4, by decide, by decide, by decide,
      by simpa only [Fin.val_one, pow_one] using p1, p3, p4⟩
  · exact Or.inr (Or.inr (Or.inl ⟨hx, p1, p2, p3, p4⟩))
  · exfalso
    exact hno3 ⟨1, 2, 4, by decide, by decide, by decide,
      by simpa only [Fin.val_one, pow_one] using p1, p2, p4⟩
  · exfalso
    exact hno3 ⟨1, 2, 3, by decide, by decide, by decide,
      by simpa only [Fin.val_one, pow_one] using p1, p2, p3⟩
  · exfalso
    exact hno3 ⟨1, 2, 3, by decide, by decide, by decide,
      by simpa only [Fin.val_one, pow_one] using p1, p2, p3⟩

private lemma type_shifts (h5 : IsExponentFive G) {H : Subgroup G} {g : G} {x : Ω} :
    (isTypeIa H (g ^ 4) x ↔ isTypeIc H g x) ∧
    (isTypeIb H (g ^ 4) x ↔ isTypeIb H g x) ∧
    (isTypeIc H (g ^ 4) x ↔ isTypeIa H g x) ∧
    (isTypeIIU H (g ^ 4) x ↔ isTypeIIZ H g x) ∧
    (isTypeIIV H (g ^ 4) x ↔ isTypeIIV H g x) ∧
    (isTypeIa H (g ^ 2) x ↔ isTypeIIU H g x) ∧
    (isTypeIb H (g ^ 2) x ↔ isTypeIIV H g x) ∧
    (isTypeIc H (g ^ 2) x ↔ isTypeIIZ H g x) ∧
    (isTypeIIV H (g ^ 2) x ↔ isTypeIb H g x) ∧
    (isTypeIa H (g ^ 3) x ↔ isTypeIIZ H g x) ∧
    (isTypeIIU H (g ^ 3) x ↔ isTypeIa H g x) ∧
    (isTypeIIV H (g ^ 3) x ↔ isTypeIb H g x) := by
  have p : ∀ a b c : ℕ, (a * b) % 5 = c → ((g ^ a) ^ b) • x = (g ^ c) • x := fun a b c hc ↦ by
    rw [← pow_mul, ← pow5_smul_mod h5 g (a * b), hc]
  simp only [isTypeIa, isTypeIb, isTypeIc, isTypeIIU, isTypeIIV, isTypeIIZ,
    p 4 2 3 rfl, p 4 3 2 rfl, p 4 4 1 rfl,
    p 2 2 4 rfl, p 2 3 1 rfl, p 2 4 3 rfl,
    p 3 2 1 rfl, p 3 3 4 rfl, p 3 4 2 rfl, pow_one]
  tauto

/-- Section 2 of `FourHits.md`: `a` cannot be carried by `H` to `c`, and every crossing `a → U`
or `a → V` is impossible. -/
private lemma no_a_to_c (h5 : IsExponentFive G) {H : Subgroup G} {g : G} {a : Ω}
    (ha : isTypeIa H g a) {h : G} (hh : h ∈ H) : ¬ isTypeIc H g (h • a) := by
  intro hc'
  have eq4 := (fourHits_eq1 h5 g h a (fix_inactive ha.2.2.2.1 hh) (fix_inactive ha.2.2.2.2 hh)).2
  rw [fix_inactive hc'.2.1 hh] at eq4
  have hc_eq : h⁻¹ • ((g ^ 2) • a) = (g ^ 2) • (h • a) := by
    have h' := congrArg (g • ·) eq4
    simpa only [sq, mul_smul, smul_inv_smul] using h'.symm
  have hc_act : h⁻¹ • ((g ^ 2) • a) ∈ actSupp G Ω H := mem_supp_smul ha.2.2.1 (H.inv_mem hh)
  rw [hc_eq] at hc_act
  exact hc'.2.2.1 hc_act

private lemma crossing_UV_props (h5 : IsExponentFive G) {H : Subgroup G} {g : G} {a U : Ω}
    (ha : isTypeIa H g a) (hU : isTypeIIU H g U) :
    (∀ k ∈ H, k • a = U ↔ k⁻¹ • ((g ^ 2) • a) = (g ^ 2) • U) ∧
    (∀ k ∈ H, k • a = U → k • ((g ^ 4) • U) = (g ^ 4) • U ∧ k • (g • a) = g • a) := by
  have hiff : ∀ k ∈ H, k • a = U ↔ k⁻¹ • ((g ^ 2) • a) = (g ^ 2) • U := by
    intro k hk
    have eq4 := (fourHits_eq1 h5 g k a (fix_inactive ha.2.2.2.1 hk) (fix_inactive ha.2.2.2.2 hk)).2
    constructor
    · intro hka
      have hgk_inact : g • (k • a) ∉ actSupp G Ω H := hka ▸ hU.2.1
      rw [fix_inactive hgk_inact hk] at eq4
      have h' := congrArg (g • ·) eq4
      rw [hka] at h'
      simpa only [sq, mul_smul, smul_inv_smul] using h'.symm
    · intro hkc
      have hprev_inact : g⁻¹ • (k⁻¹ • ((g ^ 2) • a)) ∉ actSupp G Ω H := by
        rw [hkc, sq, mul_smul, inv_smul_smul]; exact hU.2.1
      rw [← eq4] at hprev_inact
      have hgk_inact : g • (k • a) ∉ actSupp G Ω H := fun h_in ↦
        hprev_inact (mem_supp_smul h_in hk)
      rw [fix_inactive hgk_inact hk] at eq4
      have h' := congrArg (g • ·) eq4
      rw [hkc] at h'
      simp only [sq, mul_smul, smul_inv_smul] at h'
      exact MulAction.injective g (MulAction.injective g h')
  refine ⟨hiff, fun k hk hka ↦ ?_⟩
  have hkc : k⁻¹ • ((g ^ 2) • a) = (g ^ 2) • U := (hiff k hk).mp hka
  have hU_g2 : isTypeIa H (g ^ 2) U := (type_shifts h5).2.2.2.2.2.1.mpr hU
  have eq1_g2 := (fourHits_eq1 h5 (g ^ 2) k⁻¹ U
    (fix_inactive hU_g2.2.2.2.1 (H.inv_mem hk))
    (fix_inactive hU_g2.2.2.2.2 (H.inv_mem hk))).1
  have hka_inv : k⁻¹ • U = a := inv_smul_eq_iff.mpr hka.symm
  have hZ_lhs : (g ^ 2) • ((g ^ 2) • U) = (g ^ 4) • U := by rw [← mul_smul, ← pow_add]
  have hZ_rhs : ((g ^ 2) ^ 2) • U = (g ^ 4) • U := by rw [← pow_mul]
  rw [hka_inv] at eq1_g2
  rw [hkc] at eq1_g2
  rw [hZ_lhs, hZ_rhs] at eq1_g2
  have hkZ : k • ((g ^ 4) • U) = (g ^ 4) • U := (inv_smul_eq_iff.mp eq1_g2).symm
  have hkZ_inv : k⁻¹ • ((g ^ 4) • U) = (g ^ 4) • U := eq1_g2
  have eq2_U := (fourHits_eq2 h5 g k⁻¹ U
    (fix_inactive hU.2.1 (H.inv_mem hk))
    (fix_inactive hU.2.2.2.1 (H.inv_mem hk))
    hkZ_inv).2.1
  rw [hka_inv] at eq2_U
  exact ⟨hkZ, (inv_smul_eq_iff.mp eq2_U).symm⟩

private lemma crossing_AV_to_AU (h5 : IsExponentFive G) {H : Subgroup G} {g : G} {a : Ω}
    (ha : isTypeIa H g a) {h : G} (hh : h ∈ H) (hV : isTypeIIV H g (h • a)) :
    h⁻¹ • ((g ^ 2) • a) = (g ^ 2) • (h • a) ∧
      isTypeIa H (g ^ 4) ((g ^ 2) • a) ∧ isTypeIIU H (g ^ 4) ((g ^ 2) • (h • a)) := by
  have eq4 := (fourHits_eq1 h5 g h a (fix_inactive ha.2.2.2.1 hh) (fix_inactive ha.2.2.2.2 hh)).2
  rw [fix_inactive hV.2.1 hh] at eq4
  have h' := congrArg (g • ·) eq4
  rw [← mul_smul g g, ← sq, smul_inv_smul] at h'
  have hc_g4 : isTypeIa H (g ^ 4) ((g ^ 2) • a) :=
    ((type_shifts h5).1).mpr (shift_Ia_g2 h5 ha)
  have hZ_g4 : isTypeIIU H (g ^ 4) ((g ^ 2) • (h • a)) := by
    rw [(type_shifts h5).2.2.2.1]
    refine ⟨hV.2.2.1, by rw [← mul_smul, ← pow_succ']; exact hV.2.2.2.1,
      by rw [← mul_smul, ← pow_add]; exact hV.2.2.2.2, ?_, ?_⟩
    · rw [← mul_smul, ← pow_add, h5 g, one_smul]; exact hV.1
    · rw [← mul_smul, ← pow_add, ← pow5_smul_mod h5 g 6, show 6 % 5 = 1 from rfl, pow_one]
      exact hV.2.1
  exact ⟨h'.symm, hc_g4, hZ_g4⟩

private lemma crossing_stab_eq (h5 : IsExponentFive G) {H : Subgroup G} {g : G} {a U : Ω}
    (ha : isTypeIa H g a) (hU : isTypeIIU H g U) {h : G} (hh : h ∈ H) (hha : h • a = U) :
    (∀ s ∈ H, s • a = a ↔ s • ((g ^ 2) • a) = (g ^ 2) • a) ∧
    (∀ s ∈ H, s • U = U ↔ s • ((g ^ 2) • a) = (g ^ 2) • a) ∧
    h • ((g ^ 4) • U) = (g ^ 4) • U ∧ h • U ≠ U := by
  obtain ⟨hiff, hfix⟩ := crossing_UV_props h5 ha hU
  let V := (g ^ 2) • U
  let Z := (g ^ 4) • U
  let c := (g ^ 2) • a
  have hhc : h⁻¹ • c = V := (hiff h hh).mp hha
  have hhZ : h • Z = Z := (hfix h hh hha).1
  have ha_iff_V : ∀ s ∈ H, s • a = a ↔ s • V = V := by
    intro s hs
    have hhs : h * s ∈ H := H.mul_mem hh hs
    have h1 := hiff (h * s) hhs
    have hl : (h * s) • a = U ↔ s • a = a := by
      rw [mul_smul, ← hha]
      exact ⟨fun e ↦ MulAction.injective h e, fun e ↦ congrArg (h • ·) e⟩
    have hr : (h * s)⁻¹ • c = V ↔ s • V = V := by
      have hi : (h * s)⁻¹ = s⁻¹ * h⁻¹ := by group
      rw [hi, mul_smul, hhc, inv_smul_eq_iff, eq_comm]
    exact hl.symm.trans (h1.trans hr)
  have hU_iff_c : ∀ s ∈ H, s • U = U ↔ s • c = c := by
    intro s hs
    have hsh : s * h ∈ H := H.mul_mem hs hh
    have h1 := hiff (s * h) hsh
    have hl : (s * h) • a = U ↔ s • U = U := by rw [mul_smul, hha]
    have hr : (s * h)⁻¹ • c = V ↔ s • c = c := by
      have hi : (s * h)⁻¹ = h⁻¹ * s⁻¹ := by group
      rw [hi, mul_smul, ← hhc]
      constructor
      · intro e
        exact (inv_smul_eq_iff.mp (MulAction.injective h⁻¹ e)).symm
      · intro e
        rw [inv_smul_eq_iff.mpr e.symm]
    exact hl.symm.trans (h1.trans hr)
  have ha_le_Z : ∀ s ∈ H, s • a = a → s • Z = Z := by
    intro s hs hsa
    have hhs : h * s ∈ H := H.mul_mem hh hs
    have hkU : (h * s) • a = U := by rw [mul_smul, hsa, hha]
    have hkZ := (hfix (h * s) hhs hkU).1
    rw [mul_smul] at hkZ
    have h' := congrArg (h⁻¹ • ·) hkZ
    rw [inv_smul_smul, inv_smul_eq_iff.mpr hhZ.symm] at h'
    exact h'
  have hU_iff_V : ∀ s ∈ H, s • Z = Z → (s • U = U ↔ s • V = V) := fun s hs hsZ ↦
    (fourHits_eq2 h5 g s U (fix_inactive hU.2.1 hs) (fix_inactive hU.2.2.2.1 hs) hsZ).2.2
  have ha_iff_c : ∀ s ∈ H, s • a = a ↔ s • c = c := by
    intro s hs
    constructor
    · intro hsa
      have hsZ := ha_le_Z s hs hsa
      have hsV := (ha_iff_V s hs).mp hsa
      have hsU := (hU_iff_V s hs hsZ).mpr hsV
      exact (hU_iff_c s hs).mp hsU
    · intro hsc
      have hsU := (hU_iff_c s hs).mpr hsc
      -- Also s ∈ H_c: take k = s * h, k • a = U so k • Z = Z, hence s • Z = Z:
      have hsh : s * h ∈ H := H.mul_mem hs hh
      have hkU : (s * h) • a = U := by rw [mul_smul, hha, hsU]
      have hkZ := (hfix (s * h) hsh hkU).1
      rw [mul_smul, hhZ] at hkZ
      have hsV := (hU_iff_V s hs hkZ).mp hsU
      exact (ha_iff_V s hs).mpr hsV
  have hhU_ne : h • U ≠ U := by
    intro hhU
    have haU : a = U := MulAction.injective h (hha.trans hhU.symm)
    rw [haU] at ha
    exact hU.2.1 ha.2.1
  exact ⟨ha_iff_c, fun s hs ↦ hU_iff_c s hs, hhZ, hhU_ne⟩

private lemma no_crossing_AU (h5 : IsExponentFive G) {H : Subgroup G} (hH : ⁅H, H⁆ = H)
    {g : G} (h3 : AtMostThreeActive (Ω := Ω) H g) {a U : Ω}
    (ha : isTypeIa H g a) (hU : isTypeIIU H g U) {h : G} (hh : h ∈ H) :
    h • a ≠ U := by
  intro hha
  obtain ⟨_, _, hhZ, hhU_ne⟩ := crossing_stab_eq h5 ha hU hh hha
  let b := g • a
  let Z := (g ^ 4) • U
  -- Every k ∈ H fixes b or fixes Z:
  have hunion : ∀ k ∈ H, k • b = b ∨ k • Z = Z := by
    intro k hk
    have hka_act : k • a ∈ actSupp G Ω H := mem_supp_smul ha.1 hk
    rcases classify_six_types h5 hH h3 hka_act with tIa | tIb | tIc | tIIU | tIIV | tIIZ
    · -- k • a is Type Ia: h * k⁻¹ carries (k • a) to U, hence fixes Z
      have hhk : h * k⁻¹ ∈ H := H.mul_mem hh (H.inv_mem hk)
      have hcross : (h * k⁻¹) • (k • a) = U := by rw [mul_smul, inv_smul_smul, hha]
      have hZ_hk := ((crossing_UV_props h5 tIa hU).2 (h * k⁻¹) hhk hcross).1
      rw [mul_smul] at hZ_hk
      have h' := congrArg (h⁻¹ • ·) hZ_hk
      rw [inv_smul_smul, inv_smul_eq_iff.mpr hhZ.symm] at h'
      exact Or.inr (inv_smul_eq_iff.mp h').symm
    · -- k • a is Type Ib: (k * h⁻¹) • U = k • a is Type IIV for g², contradicting H_U ≠ H_Z!
      exfalso
      have hkh : k * h⁻¹ ∈ H := H.mul_mem hk (H.inv_mem hh)
      have hU_g2 : isTypeIa H (g ^ 2) U := (type_shifts h5).2.2.2.2.2.1.mpr hU
      have hV_g2 : isTypeIIV H (g ^ 2) ((k * h⁻¹) • U) := by
        have heq : (k * h⁻¹) • U = k • a := by rw [mul_smul, inv_smul_eq_iff.mpr hha.symm]
        rw [heq, (type_shifts h5).2.2.2.2.2.2.2.2.1]
        exact tIb
      obtain ⟨hrev_eq, ha_rev, hU_rev⟩ := crossing_AV_to_AU h5 hU_g2 hkh hV_g2
      have hstab_eq := (crossing_stab_eq h5 ha_rev hU_rev (H.inv_mem hkh) hrev_eq).1
      have hZ_eq_g2 : ((g ^ 2) ^ 2) • U = Z := by
        change ((g ^ 2) ^ 2) • U = (g ^ 4) • U; rw [← pow_mul]
      have hU_eq_g24 : (((g ^ 2) ^ 4) ^ 2) • (((g ^ 2) ^ 2) • U) = U := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← mul_smul, ← pow_add,
          ← pow5_smul_mod h5 g 20, show 20 % 5 = 0 from rfl, pow_zero, one_smul]
      have hh_st := hstab_eq h hh
      rw [hU_eq_g24, hZ_eq_g2] at hh_st
      exact hhU_ne (hh_st.mp hhZ)
    · exfalso; exact no_a_to_c h5 ha hk tIc
    · exact Or.inl (((crossing_UV_props h5 ha tIIU).2 k hk rfl).2)
    · -- k • a is Type IIV: reversed crossing in g⁴ fixes middle point (g⁴ • c = b)
      obtain ⟨hrev_eq, ha_rev, hU_rev⟩ := crossing_AV_to_AU h5 ha hk tIIV
      have hfix_b := ((crossing_UV_props h5 ha_rev hU_rev).2 k⁻¹ (H.inv_mem hk) hrev_eq).2
      have hb_eq : (g ^ 4) • ((g ^ 2) • a) = b := by
        rw [← mul_smul, ← pow_add, ← pow5_smul_mod h5 g 6, show 6 % 5 = 1 from rfl, pow_one]
      rw [hb_eq] at hfix_b
      exact Or.inl (inv_smul_eq_iff.mp hfix_b).symm
    · -- k • a is Type IIZ: (k * h⁻¹) • U = k • a is Type Ic for g², impossible by no_a_to_c!
      exfalso
      have hkh : k * h⁻¹ ∈ H := H.mul_mem hk (H.inv_mem hh)
      have hU_g2 : isTypeIa H (g ^ 2) U := (type_shifts h5).2.2.2.2.2.1.mpr hU
      have hc_g2 : isTypeIc H (g ^ 2) ((k * h⁻¹) • U) := by
        have heq : (k * h⁻¹) • U = k • a := by rw [mul_smul, inv_smul_eq_iff.mpr hha.symm]
        rw [heq, (type_shifts h5).2.2.2.2.2.2.2.1]
        exact tIIZ
      exact no_a_to_c h5 hU_g2 hkh hc_g2
  -- H cannot be the union of proper stabilizers H_b and H_Z since b ∈ A and Z ∈ A:
  obtain ⟨u, hu, hub⟩ := ha.2.1
  obtain ⟨v, hv, hvZ⟩ := hU.2.2.2.2
  have huZ : u • Z = Z := (hunion u hu).resolve_left hub
  have hvb : v • b = b := (hunion v hv).resolve_right hvZ
  rcases hunion (u * v) (H.mul_mem hu hv) with huv_b | huv_Z
  · rw [mul_smul, hvb] at huv_b
    exact hub huv_b
  · rw [mul_smul] at huv_Z
    have h' := congrArg (u⁻¹ • ·) huv_Z
    rw [inv_smul_smul, inv_smul_eq_iff.mpr huZ.symm] at h'
    exact hvZ h'

/-- Section 3 of `FourHits.md`: Type-I active points form an `H`-invariant subset. -/
private lemma typeI_invariant (h5 : IsExponentFive G) {H : Subgroup G} (hH : ⁅H, H⁆ = H)
    {g : G} (h3 : AtMostThreeActive (Ω := Ω) H g) {y : Ω} (hy : isTypeI H g y)
    {h : G} (hh : h ∈ H) : isTypeI H g (h • y) := by
  have ha_dest : ∀ {g₀ : G}, AtMostThreeActive (Ω := Ω) H g₀ →
      ∀ x : Ω, isTypeIa H g₀ x → ∀ k ∈ H, isTypeIa H g₀ (k • x) ∨ isTypeIb H g₀ (k • x) := by
    intro g₀ h3₀ x hx k hk
    have h3₀_3 := atMostThree_pow h5 h3₀ 3 (by decide)
    have h3₀_4 := atMostThree_pow h5 h3₀ 4 (by decide)
    rcases classify_six_types h5 hH h3₀ (mem_supp_smul hx.1 hk) with tIa | tIb | tIc | tU | tV | tZ
    · exact Or.inl tIa
    · exact Or.inr tIb
    · exfalso; exact no_a_to_c h5 hx hk tIc
    · exfalso; exact no_crossing_AU h5 hH h3₀ hx tU hk rfl
    · exfalso
      obtain ⟨hrev, ha', hU'⟩ := crossing_AV_to_AU h5 hx hk tV
      exact no_crossing_AU h5 hH h3₀_4 ha' hU' (H.inv_mem hk) hrev
    · exfalso
      have ha_g3 : isTypeIa H (g₀ ^ 3) (k • x) := (type_shifts h5).2.2.2.2.2.2.2.2.2.1.mpr tZ
      have hU_g3 : isTypeIIU H (g₀ ^ 3) x := (type_shifts h5).2.2.2.2.2.2.2.2.2.2.1.mpr hx
      exact no_crossing_AU h5 hH h3₀_3 ha_g3 hU_g3 (H.inv_mem hk) (inv_smul_smul k x)
  have hc_dest : ∀ {g₀ : G}, AtMostThreeActive (Ω := Ω) H g₀ →
      ∀ z : Ω, isTypeIc H g₀ z → ∀ k ∈ H, isTypeIc H g₀ (k • z) ∨ isTypeIb H g₀ (k • z) := by
    intro g₀ h3₀ z hz k hk
    have h3₀_4 := atMostThree_pow h5 h3₀ 4 (by decide)
    have ha4 : isTypeIa H (g₀ ^ 4) z := (type_shifts h5).1.mpr hz
    rcases ha_dest h3₀_4 z ha4 k hk with tIa4 | tIb4
    · exact Or.inl ((type_shifts h5).1.mp tIa4)
    · exact Or.inr ((type_shifts h5).2.1.mp tIb4)
  -- One iteration step of §3: if a₀ is Ia and k • a₀ is Ib, then k⁻¹ • c₀ is Ic and its partner
  -- a_k = g³ • (k⁻¹ • c₀) also has k • a_k of type Ib:
  have hab_step : ∀ {a₀ : Ω} {k : G}, k ∈ H → isTypeIa H g a₀ → isTypeIb H g (k • a₀) →
      ∃ a_k : Ω, (g ^ 2) • a_k = k⁻¹ • ((g ^ 2) • a₀) ∧
        isTypeIa H g a_k ∧ isTypeIb H g (k • a_k) := by
    intro a₀ k hk ha₀ hIb₀
    let c_j := g • (k • a₀)
    have hcj : isTypeIc H g c_j := shift_Ib_g h5 hIb₀
    have eq1_0 := (fourHits_eq1 h5 g k a₀ (fix_inactive ha₀.2.2.2.1 hk)
      (fix_inactive ha₀.2.2.2.2 hk)).1
    change k • (g • (k • c_j)) = (g ^ 2) • a₀ at eq1_0
    have hkcj_Ib : isTypeIb H g (k • c_j) := by
      rcases hc_dest h3 c_j hcj k hk with tIc | tIb
      · exfalso
        have hfix : k • (g • (k • c_j)) = g • (k • c_j) := fix_inactive tIc.2.1 hk
        have eq1_copy := eq1_0
        rw [hfix] at eq1_copy
        exact tIc.2.1 (eq1_copy.symm ▸ ha₀.2.2.1)
      · exact tIb
    let a_k := (g ^ 4) • (k • c_j)
    have hak_Ia : isTypeIa H g a_k := shift_Ib_g4 h5 hkcj_Ib
    have hck_eq : (g ^ 2) • a_k = k⁻¹ • ((g ^ 2) • a₀) := by
      have h1 : (g ^ 2) • a_k = g • (k • c_j) := by
        dsimp only [a_k]
        rw [← mul_smul, ← pow_add, ← pow5_smul_mod h5 g 6, show 6 % 5 = 1 from rfl, pow_one]
      rw [h1]
      exact (inv_smul_eq_iff.mpr eq1_0.symm).symm
    -- Reversed eq1 on c_j in g⁴ forces k • a_k to be Ib:
    have hcj_Ia4 : isTypeIa H (g ^ 4) c_j := (type_shifts h5).1.mpr hcj
    have eq1_rev := (fourHits_eq1 h5 (g ^ 4) k c_j (fix_inactive hcj_Ia4.2.2.2.1 hk)
      (fix_inactive hcj_Ia4.2.2.2.2 hk)).1
    have haj_act : ((g ^ 4) ^ 2) • c_j ∈ actSupp G Ω H := hcj_Ia4.2.2.1
    change k • ((g ^ 4) • (k • a_k)) = ((g ^ 4) ^ 2) • c_j at eq1_rev
    have hkak_Ib : isTypeIb H g (k • a_k) := by
      rcases ha_dest h3 a_k hak_Ia k hk with tIa | tIb
      · exfalso
        have hfix : k • ((g ^ 4) • (k • a_k)) = (g ^ 4) • (k • a_k) :=
          fix_inactive tIa.2.2.2.2 hk
        rw [hfix] at eq1_rev
        exact tIa.2.2.2.2 (eq1_rev.symm ▸ haj_act)
      · exact tIb
    exact ⟨a_k, hck_eq, hak_Ia, hkak_Ib⟩
  -- Four iterations give: if a₀ is Ia and k • a₀ is Ib, then k • ((g ^ 2) • a₀) is Ic:
  have hab_gives_c : ∀ {a₀ : Ω} {k : G}, k ∈ H → isTypeIa H g a₀ → isTypeIb H g (k • a₀) →
      isTypeIc H g (k • ((g ^ 2) • a₀)) := by
    intro a₀ k hk ha₀ hIb₀
    obtain ⟨a₁, hc₁, ha₁, hIb₁⟩ := hab_step hk ha₀ hIb₀
    obtain ⟨a₂, hc₂, ha₂, hIb₂⟩ := hab_step hk ha₁ hIb₁
    obtain ⟨a₃, hc₃, ha₃, hIb₃⟩ := hab_step hk ha₂ hIb₂
    obtain ⟨a₄, hc₄, ha₄, _⟩ := hab_step hk ha₃ hIb₃
    have hc₄_Ic : isTypeIc H g ((g ^ 2) • a₄) := shift_Ia_g2 h5 ha₄
    have heq4 : (g ^ 2) • a₄ = k • ((g ^ 2) • a₀) := by
      rw [hc₄, hc₃, hc₂, hc₁, ← mul_smul, ← mul_smul, ← mul_smul]
      have hk4 : k⁻¹ * k⁻¹ * k⁻¹ * k⁻¹ = k := by
        apply mul_left_cancel (a := k ^ 4)
        have h1 : k ^ 4 * (k⁻¹ * k⁻¹ * k⁻¹ * k⁻¹) = 1 := by
          rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, show (3 : ℕ) = 2 + 1 from rfl,
            pow_succ, sq]
          group
        have h2 : k ^ 4 * k = 1 := by rw [← pow_succ, h5 k]
        exact h1.trans h2.symm
      rw [hk4]
    rwa [heq4] at hc₄_Ic
  -- Now dispatch the 3 Type-I cases for y:
  rcases hy with hy_a | hy_b | hy_c
  · rcases ha_dest h3 y hy_a h hh with tIa | tIb
    · exact Or.inl tIa
    · exact Or.inr (Or.inl tIb)
  · by_contra hnotI
    let a_i := (g ^ 4) • y
    let c_i := g • y
    have hai_Ia : isTypeIa H g a_i := shift_Ib_g4 h5 hy_b
    have hci_Ic : isTypeIc H g c_i := shift_Ib_g h5 hy_b
    have hci_eq : (g ^ 2) • a_i = c_i := by
      dsimp only [a_i, c_i]
      rw [← mul_smul, ← pow_add, ← pow5_smul_mod h5 g 6, show 6 % 5 = 1 from rfl, pow_one]
    have hhi : h⁻¹ ∈ H := H.inv_mem hh
    -- h⁻¹ • a_i cannot be Ia (else eq4 gives h • y = g⁴ • (h⁻¹ • c_j) ∈ TypeI):
    have hai_Ib : isTypeIb H g (h⁻¹ • a_i) := by
      rcases ha_dest h3 a_i hai_Ia h⁻¹ hhi with tIa | tIb
      · exfalso
        let a_j := h⁻¹ • a_i
        have hha_j : h • a_j = a_i := smul_inv_smul h a_i
        have hg_ai : g • a_i = y := by
          dsimp only [a_i]; rw [← mul_smul, ← pow_succ', h5 g, one_smul]
        have eq4_j := (fourHits_eq1 h5 g h a_j (fix_inactive tIa.2.2.2.1 hh)
          (fix_inactive tIa.2.2.2.2 hh)).2
        rw [hha_j, hg_ai, inv_eq_pow4 h5 g] at eq4_j
        have hcj_Ic : isTypeIc H g ((g ^ 2) • a_j) := shift_Ia_g2 h5 tIa
        rcases hc_dest h3 ((g ^ 2) • a_j) hcj_Ic h⁻¹ hhi with zIc | zIb
        · exact hnotI (eq4_j ▸ Or.inr (Or.inl (shift_Ic_g4 h5 zIc)))
        · exact hnotI (eq4_j ▸ Or.inl (shift_Ib_g4 h5 zIb))
      · exact tIb
    -- Symmetrically, h⁻¹ • c_i cannot be Ic (else reversed eq4 gives h • y = g • (h⁻¹ • a_j)):
    have hci_Ib : isTypeIb H g (h⁻¹ • c_i) := by
      rcases hc_dest h3 c_i hci_Ic h⁻¹ hhi with tIc | tIb
      · exfalso
        let c_j := h⁻¹ • c_i
        have hhc_j : h • c_j = c_i := smul_inv_smul h c_i
        have hg4_ci : (g ^ 4) • c_i = y := by
          dsimp only [c_i]; rw [← mul_smul, ← pow_succ, h5 g, one_smul]
        have hcj_Ia4 : isTypeIa H (g ^ 4) c_j := (type_shifts h5).1.mpr tIc
        have eq4_rev := (fourHits_eq1 h5 (g ^ 4) h c_j (fix_inactive hcj_Ia4.2.2.2.1 hh)
          (fix_inactive hcj_Ia4.2.2.2.2 hh)).2
        have hg4_inv : (g ^ 4)⁻¹ = g := by
          symm; apply eq_inv_of_mul_eq_one_right; rw [← pow_succ, h5 g]
        have haj_eq : ((g ^ 4) ^ 2) • c_j = (g ^ 3) • c_j := by
          rw [← pow_mul, ← pow5_smul_mod h5 g 8, show 8 % 5 = 3 from rfl]
        rw [hhc_j, hg4_ci, hg4_inv, haj_eq] at eq4_rev
        have haj_Ia : isTypeIa H g ((g ^ 3) • c_j) := shift_Ic_g3 h5 tIc
        rcases ha_dest h3 ((g ^ 3) • c_j) haj_Ia h⁻¹ hhi with wIa | wIb
        · exact hnotI (eq4_rev ▸ Or.inr (Or.inl (shift_Ia_g h5 wIa)))
        · exact hnotI (eq4_rev ▸ Or.inr (Or.inr (shift_Ib_g h5 wIb)))
      · exact tIb
    -- Contradiction: hab_gives_c forces h⁻¹ • c_i to be Ic, which is disjoint from Ib!
    have hci_Ic' : isTypeIc H g (h⁻¹ • c_i) := by
      rw [← hci_eq]
      exact hab_gives_c hhi hai_Ia hai_Ib
    exact hci_Ic'.2.1 hci_Ib.2.1
  · rcases hc_dest h3 y hy_c h hh with tIc | tIb
    · exact Or.inr (Or.inr tIc)
    · exact Or.inr (Or.inl tIb)

/-- Sections 4–5 of `FourHits.md`: under `AtMostThreeActive H g` (`⁅H, H⁆ = H`), the Type-I set is
empty. -/
private lemma typeI_empty (h5 : IsExponentFive G) {H : Subgroup G} (hH : ⁅H, H⁆ = H)
    {g : G} (h3 : AtMostThreeActive (Ω := Ω) H g) {y_star : Ω} (hy_star : isTypeI H g y_star) :
    False := by
  classical
  let Y : Set Ω := {y : Ω | isTypeI H g y}
  let tRaw : Ω → Ω := fun y ↦ if isTypeIc H g y then (g ^ 3) • y else g • y
  have ht_step : ∀ y : Ω, y ∈ Y →
      tRaw y ∈ Y ∧ tRaw (tRaw (tRaw y)) = y := by
    intro y hy
    rcases hy with ha | hb | hc
    · have hnc : ¬ isTypeIc H g y := fun hc ↦ hc.2.1 ha.2.1
      have h1 : tRaw y = g • y := by simp only [tRaw, hnc, ↓reduceIte]
      have hIb : isTypeIb H g (g • y) := shift_Ia_g h5 ha
      have hnc2 : ¬ isTypeIc H g (g • y) := fun hc ↦ hc.2.1 hIb.2.1
      have h2 : tRaw (g • y) = (g ^ 2) • y := by
        simp only [tRaw, hnc2, ↓reduceIte]; rw [← mul_smul, ← sq]
      have hIc : isTypeIc H g ((g ^ 2) • y) := shift_Ia_g2 h5 ha
      have h3' : tRaw ((g ^ 2) • y) = y := by
        simp only [tRaw, hIc, ↓reduceIte]
        rw [smul_pow_pow h5 g 3 2 y, show (3 + 2) % 5 = 0 from rfl, pow_zero, one_smul]
      refine ⟨h1 ▸ Or.inr (Or.inl hIb), ?_⟩
      rw [h1, h2, h3']
    · have hnc : ¬ isTypeIc H g y := fun hc ↦ hc.2.1 hb.2.1
      have h1 : tRaw y = g • y := by simp only [tRaw, hnc, ↓reduceIte]
      have hIc : isTypeIc H g (g • y) := shift_Ib_g h5 hb
      have h2 : tRaw (g • y) = (g ^ 4) • y := by
        simp only [tRaw, hIc, ↓reduceIte]; rw [← mul_smul, ← pow_succ]
      have hIa : isTypeIa H g ((g ^ 4) • y) := shift_Ib_g4 h5 hb
      have hnc2 : ¬ isTypeIc H g ((g ^ 4) • y) := fun hc ↦ hc.2.1 hIa.2.1
      have h3' : tRaw ((g ^ 4) • y) = y := by
        simp only [tRaw, hnc2, ↓reduceIte]
        rw [smul_g_pow h5 g 4 y, show (4 + 1) % 5 = 0 from rfl, pow_zero, one_smul]
      refine ⟨h1 ▸ Or.inr (Or.inr hIc), ?_⟩
      rw [h1, h2, h3']
    · have h1 : tRaw y = (g ^ 3) • y := by simp only [tRaw, hc, ↓reduceIte]
      have hIa : isTypeIa H g ((g ^ 3) • y) := shift_Ic_g3 h5 hc
      have hnc1 : ¬ isTypeIc H g ((g ^ 3) • y) := fun hc' ↦ hc'.2.1 hIa.2.1
      have h2 : tRaw ((g ^ 3) • y) = (g ^ 4) • y := by
        simp only [tRaw, hnc1, ↓reduceIte]; rw [smul_g_pow h5 g 3 y]
      have hIb : isTypeIb H g ((g ^ 4) • y) := shift_Ic_g4 h5 hc
      have hnc2 : ¬ isTypeIc H g ((g ^ 4) • y) := fun hc' ↦ hc'.2.1 hIb.2.1
      have h3' : tRaw ((g ^ 4) • y) = y := by
        simp only [tRaw, hnc2, ↓reduceIte]
        rw [smul_g_pow h5 g 4 y, show (4 + 1) % 5 = 0 from rfl, pow_zero, one_smul]
      refine ⟨h1 ▸ Or.inl hIa, ?_⟩
      rw [h1, h2, h3']
  let T_perm : Equiv.Perm ↥Y :=
    { toFun := fun y ↦ ⟨tRaw y.1, (ht_step y.1 y.2).1⟩
      invFun := fun y ↦ ⟨tRaw (tRaw y.1), (ht_step (tRaw y.1) (ht_step y.1 y.2).1).1⟩
      left_inv := fun y ↦ Subtype.ext (ht_step y.1 y.2).2
      right_inv := fun y ↦ Subtype.ext (ht_step y.1 y.2).2 }
  have hT3 : T_perm * T_perm * T_perm = 1 := by
    ext y
    exact (ht_step y.1 y.2).2
  let φ : ↥H →* Equiv.Perm ↥Y :=
    { toFun := fun h ↦
        { toFun := fun y ↦ ⟨h.1 • y.1, typeI_invariant h5 hH h3 y.2 h.2⟩
          invFun := fun y ↦ ⟨h.1⁻¹ • y.1, typeI_invariant h5 hH h3 y.2 (H.inv_mem h.2)⟩
          left_inv := fun y ↦ Subtype.ext (inv_smul_smul h.1 y.1)
          right_inv := fun y ↦ Subtype.ext (smul_inv_smul h.1 y.1) }
      map_one' := by ext y; exact one_smul G y.1
      map_mul' := fun a b ↦ by ext y; exact mul_smul a.1 b.1 y.1 }
  -- Equation (7) of §4: (T_perm * φ h) ^ 3 = 1 via 8-case boolean return-time check:
  have heq7 : ∀ h : ↥H, (T_perm * φ h) * (T_perm * φ h) * (T_perm * φ h) = 1 := by
    intro h
    ext y₀
    let u := g * h.1
    let v := g ^ 3 * h.1
    have hu_pow5 : ∀ w : Ω, u • (u • (u • (u • (u • w)))) = w := fun w ↦ by
      have p5 : u ^ 5 = u * (u * (u * (u * u))) := by
        rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ', show (4 : ℕ) = 3 + 1 from rfl, pow_succ',
          show (3 : ℕ) = 2 + 1 from rfl, pow_succ', sq]
      have h1 : (u ^ 5) • w = w := by rw [h5 u, one_smul]
      rwa [p5, mul_smul u, mul_smul u, mul_smul u, mul_smul u] at h1
    have hv_pow5 : ∀ w : Ω, v • (v • (v • (v • (v • w)))) = w := fun w ↦ by
      have p5 : v ^ 5 = v * (v * (v * (v * v))) := by
        rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ', show (4 : ℕ) = 3 + 1 from rfl, pow_succ',
          show (3 : ℕ) = 2 + 1 from rfl, pow_succ', sq]
      have h1 : (v ^ 5) • w = w := by rw [h5 v, one_smul]
      rwa [p5, mul_smul v, mul_smul v, mul_smul v, mul_smul v] at h1
    have hy₀_act : y₀.1 ∈ actSupp G Ω H := by
      rcases y₀.2 with h1 | h2 | h3'
      · exact h1.1
      · exact h2.1
      · exact h3'.1
    have u_of_not_c : ∀ {w : Ω}, ¬ isTypeIc H g (h.1 • w) → u • w = tRaw (h.1 • w) :=
      fun hnc ↦ by simp only [u, tRaw, mul_smul, hnc, ↓reduceIte]
    have u_of_c : ∀ {w : Ω}, isTypeIc H g (h.1 • w) →
        u • w ∉ actSupp G Ω H ∧ u • (u • w) ∉ actSupp G Ω H ∧
          u • (u • (u • w)) = tRaw (h.1 • w) := by
      intro w hc
      have s1 : u • w = g • (h.1 • w) := mul_smul g h.1 w
      have s2 : u • (u • w) = (g ^ 2) • (h.1 • w) := by
        rw [s1]; dsimp only [u]
        rw [mul_smul, fix_inactive hc.2.1 h.2, ← mul_smul, ← sq]
      have s3 : u • (u • (u • w)) = tRaw (h.1 • w) := by
        rw [s2]; dsimp only [u]
        rw [mul_smul, fix_inactive hc.2.2.1 h.2, ← mul_smul, ← pow_succ']
        simp only [tRaw, hc, ↓reduceIte]
      exact ⟨s1 ▸ hc.2.1, s2 ▸ hc.2.2.1, s3⟩
    have v_of_not_c : ∀ {w : Ω}, w ∈ Y → ¬ isTypeIc H g (h.1 • w) →
        v • w ∉ actSupp G Ω H ∧ v • (v • w) = tRaw (h.1 • w) := by
      intro w hw hnc
      have hhw : h.1 • w ∈ Y := typeI_invariant h5 hH h3 hw h.2
      have hg3_inact : (g ^ 3) • (h.1 • w) ∉ actSupp G Ω H := by
        rcases hhw with ha | hb | hc
        · exact ha.2.2.2.1
        · exact hb.2.2.2.1
        · exact absurd hc hnc
      have s1 : v • w = (g ^ 3) • (h.1 • w) := mul_smul (g ^ 3) h.1 w
      have s2 : v • (v • w) = tRaw (h.1 • w) := by
        rw [s1]; dsimp only [v]
        rw [mul_smul, fix_inactive hg3_inact h.2, ← mul_smul, ← pow_add,
          ← pow5_smul_mod h5 g 6, show 6 % 5 = 1 from rfl, pow_one]
        simp only [tRaw, hnc, ↓reduceIte]
      exact ⟨s1 ▸ hg3_inact, s2⟩
    let y₁ := (T_perm * φ h) y₀
    let y₂ := (T_perm * φ h) y₁
    let y₃ := (T_perm * φ h) y₂
    change y₃.1 = y₀.1
    have hy1_eq : y₁.1 = tRaw (h.1 • y₀.1) := rfl
    have hy2_eq : y₂.1 = tRaw (h.1 • y₁.1) := rfl
    have hy3_eq : y₃.1 = tRaw (h.1 • y₂.1) := rfl
    by_cases c0 : isTypeIc H g (h.1 • y₀.1) <;>
    by_cases c1 : isTypeIc H g (h.1 • y₁.1) <;>
    by_cases c2 : isTypeIc H g (h.1 • y₂.1)
    · -- (T, T, T): 3 + 2 steps of u lands outside actSupp
      exfalso
      have e1 := (u_of_c c0).2.2; rw [← hy1_eq] at e1
      have e2 := (u_of_c c1).2.1
      have h5u := hu_pow5 y₀.1; rw [e1] at h5u
      exact e2 (h5u ▸ hy₀_act)
    · -- (T, T, F): 3 + 2 steps of u lands outside actSupp
      exfalso
      have e1 := (u_of_c c0).2.2; rw [← hy1_eq] at e1
      have e2 := (u_of_c c1).2.1
      have h5u := hu_pow5 y₀.1; rw [e1] at h5u
      exact e2 (h5u ▸ hy₀_act)
    · -- (T, F, T): 3 + 1 + 1 steps of u lands outside actSupp
      exfalso
      have e1 := (u_of_c c0).2.2; rw [← hy1_eq] at e1
      have e2 := u_of_not_c c1; rw [← hy2_eq] at e2
      have e3 := (u_of_c c2).1
      have h5u := hu_pow5 y₀.1; rw [e1, e2] at h5u
      exact e3 (h5u ▸ hy₀_act)
    · -- (T, F, F): 3 + 1 + 1 = 5 steps of u gives y₃ = y₀
      have e1 := (u_of_c c0).2.2; rw [← hy1_eq] at e1
      have e2 := u_of_not_c c1; rw [← hy2_eq] at e2
      have e3 := u_of_not_c c2; rw [← hy3_eq] at e3
      have h5u := hu_pow5 y₀.1; rw [e1, e2, e3] at h5u
      exact h5u
    · -- (F, T, T): 1 + 3 + 1 steps of u lands outside actSupp
      exfalso
      have e1 := u_of_not_c c0; rw [← hy1_eq] at e1
      have e2 := (u_of_c c1).2.2; rw [← hy2_eq] at e2
      have e3 := (u_of_c c2).1
      have h5u := hu_pow5 y₀.1; rw [e1, e2] at h5u
      exact e3 (h5u ▸ hy₀_act)
    · -- (F, T, F): 1 + 3 + 1 = 5 steps of u gives y₃ = y₀
      have e1 := u_of_not_c c0; rw [← hy1_eq] at e1
      have e2 := (u_of_c c1).2.2; rw [← hy2_eq] at e2
      have e3 := u_of_not_c c2; rw [← hy3_eq] at e3
      have h5u := hu_pow5 y₀.1; rw [e1, e2, e3] at h5u
      exact h5u
    · -- (F, F, T): 1 + 1 + 3 = 5 steps of u gives y₃ = y₀
      have e1 := u_of_not_c c0; rw [← hy1_eq] at e1
      have e2 := u_of_not_c c1; rw [← hy2_eq] at e2
      have e3 := (u_of_c c2).2.2; rw [← hy3_eq] at e3
      have h5u := hu_pow5 y₀.1; rw [e1, e2, e3] at h5u
      exact h5u
    · -- (F, F, F): 2 + 2 + 1 steps of v lands outside actSupp
      exfalso
      have e1 := (v_of_not_c y₀.2 c0).2; rw [← hy1_eq] at e1
      have e2 := (v_of_not_c y₁.2 c1).2; rw [← hy2_eq] at e2
      have e3 := (v_of_not_c y₂.2 c2).1
      have h5v := hv_pow5 y₀.1; rw [e1, e2] at h5v
      exact e3 (h5v ▸ hy₀_act)
  -- Apply cubic_automorphism_perfect_trivial to P = φ.range with α(m) = T_perm * m * T_perm⁻¹:
  let α : Equiv.Perm ↥Y →* Equiv.Perm ↥Y :=
    { toFun := fun m ↦ T_perm * m * T_perm⁻¹
      map_one' := by group
      map_mul' := fun a b ↦ by group }
  have hα3 : ∀ m : Equiv.Perm ↥Y, α (α (α m)) = m := by
    intro m
    dsimp only [α]
    have hT3_inv : T_perm⁻¹ * T_perm⁻¹ * T_perm⁻¹ = 1 := by
      have h' : (T_perm * T_perm * T_perm)⁻¹ = 1⁻¹ := congrArg Inv.inv hT3
      calc T_perm⁻¹ * T_perm⁻¹ * T_perm⁻¹ = (T_perm * T_perm * T_perm)⁻¹ := by group
        _ = 1 := by rw [h', inv_one]
    calc T_perm * (T_perm * (T_perm * m * T_perm⁻¹) * T_perm⁻¹) * T_perm⁻¹
        = (T_perm * T_perm * T_perm) * m * (T_perm⁻¹ * T_perm⁻¹ * T_perm⁻¹) := by group
      _ = m := by rw [hT3, hT3_inv]; group
  let P := φ.range
  have h5P : ∀ p ∈ P, p ^ 5 = 1 := by
    rintro _ ⟨h, rfl⟩
    rw [← map_pow, show h ^ 5 = 1 from Subtype.ext (h5 h.1), map_one]
  have hH_sub_perf : ⁅(⊤ : Subgroup ↥H), (⊤ : Subgroup ↥H)⁆ = ⊤ := by
    apply le_antisymm le_top
    rintro ⟨h, hh⟩ _
    rw [← hH] at hh
    have hle : ⁅H, H⁆ ≤ (⁅(⊤ : Subgroup ↥H), (⊤ : Subgroup ↥H)⁆).map H.subtype := by
      rw [Subgroup.commutator_le]
      intro a ha b hb
      refine ⟨⁅(⟨a, ha⟩ : ↥H), ⟨b, hb⟩⁆,
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩
    obtain ⟨u, hu, heq⟩ := hle hh
    have hu_eq : u = ⟨h, by rw [← hH]; exact hh⟩ := Subtype.ext heq
    rwa [← hu_eq]
  have hP_perf : ⁅P, P⁆ = P := by
    apply le_antisymm (Subgroup.commutator_le.mpr fun a ha b hb ↦ comm_mem P ha hb)
    rintro _ ⟨h, rfl⟩
    have hm : h ∈ ⁅(⊤ : Subgroup ↥H), (⊤ : Subgroup ↥H)⁆ := by rw [hH_sub_perf]; trivial
    have hmap : (⁅(⊤ : Subgroup ↥H), (⊤ : Subgroup ↥H)⁆).map φ ≤ ⁅P, P⁆ := by
      rw [Subgroup.map_le_iff_le_comap, Subgroup.commutator_le]
      intro a _ b _
      change φ ⁅a, b⁆ ∈ ⁅P, P⁆
      rw [map_commutatorElement φ a b]
      exact Subgroup.commutator_mem_commutator ⟨a, rfl⟩ ⟨b, rfl⟩
    exact hmap ⟨h, hm, rfl⟩
  have hcubic : ∀ p ∈ P, p * α p * α (α p) = 1 := by
    rintro _ ⟨h, rfl⟩
    dsimp only [α]
    have hT2_inv : T_perm * T_perm = T_perm⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      simpa only [mul_assoc] using hT3
    calc φ h * (T_perm * φ h * T_perm⁻¹) * (T_perm * (T_perm * φ h * T_perm⁻¹) * T_perm⁻¹)
        = φ h * T_perm * φ h * T_perm * φ h * ((T_perm * T_perm)⁻¹) := by group
      _ = T_perm⁻¹ * ((T_perm * φ h) * (T_perm * φ h) * (T_perm * φ h)) * T_perm := by
          rw [hT2_inv, inv_inv]; group
      _ = 1 := by rw [heq7 h]; group
  have hP_triv := cubic_automorphism_perfect_trivial α hα3 P h5P hP_perf hcubic
  have hy_star_act : y_star ∈ actSupp G Ω H := by
    rcases hy_star with h1 | h2 | h3'
    · exact h1.1
    · exact h2.1
    · exact h3'.1
  obtain ⟨h₀, hh₀, hmov⟩ := hy_star_act
  have hφ_one : φ ⟨h₀, hh₀⟩ = 1 := by
    have hmem : φ ⟨h₀, hh₀⟩ ∈ (⊥ : Subgroup (Equiv.Perm ↥Y)) := by
      rw [← hP_triv]; exact ⟨⟨h₀, hh₀⟩, rfl⟩
    exact hmem
  have hfix := congrArg (fun f : Equiv.Perm ↥Y ↦ (f ⟨y_star, hy_star⟩).1) hφ_one
  exact hmov hfix

/-- **Four Translates of a Perfect Support (`FourHits.md`, `#287`, Main Theorem §§1–5):**
For any action of a group `G` of exponent dividing `5` on `Ω` (with no transitivity, faithfulness,
or finite-generation assumption) and any perfect subgroup `H ≤ G` (`⁅H, H⁆ = H`) with nonempty
active support `actSupp G Ω H`, every `g ∈ G` admits:
1. A `g`-pentagon with at least `4` active positions (`∃ x : Ω, ∃ k₀ : Fin 5, ∀ k ≠ k₀,
   (g ^ k.1) • x ∈ actSupp G Ω H`); and
2. A common point in every `4`-element (or `≤ 4`-element) family of `g`-translates
   `((g ^ i.1) • ·) '' actSupp G Ω H` (`i ∈ I`, `I.card ≤ 4`). -/
theorem exponent_five_four_translates_perfect_support (h5 : IsExponentFive G)
    (H : Subgroup G) (hH : ⁅H, H⁆ = H) (hA : (actSupp G Ω H).Nonempty) (g : G) :
    (∃ x : Ω, ∃ k₀ : Fin 5, ∀ k : Fin 5, k ≠ k₀ → (g ^ k.1) • x ∈ actSupp G Ω H) ∧
      (∀ I : Finset (Fin 5), I.card ≤ 4 →
        ∃ y : Ω, ∀ i ∈ I, y ∈ (fun a : Ω ↦ (g ^ i.1) • a) '' actSupp G Ω H) := by
  have hnot3 : ¬ AtMostThreeActive (Ω := Ω) H g := by
    intro h3
    obtain ⟨x₀, hx₀⟩ := hA
    rcases classify_six_types h5 hH h3 hx₀ with tIa | tIb | tIc | tU | tV | tZ
    · exact typeI_empty h5 hH h3 (Or.inl tIa)
    · exact typeI_empty h5 hH h3 (Or.inr (Or.inl tIb))
    · exact typeI_empty h5 hH h3 (Or.inr (Or.inr tIc))
    · exact typeI_empty h5 hH (atMostThree_pow h5 h3 2 (by decide))
        (Or.inl ((type_shifts h5).2.2.2.2.2.1.mpr tU))
    · exact typeI_empty h5 hH (atMostThree_pow h5 h3 2 (by decide))
        (Or.inr (Or.inl ((type_shifts h5).2.2.2.2.2.2.1.mpr tV)))
    · exact typeI_empty h5 hH (atMostThree_pow h5 h3 2 (by decide))
        (Or.inr (Or.inr ((type_shifts h5).2.2.2.2.2.2.2.1.mpr tZ)))
  have hpent : ∃ x : Ω, ∃ k₀ : Fin 5, ∀ k : Fin 5, k ≠ k₀ → (g ^ k.1) • x ∈ actSupp G Ω H := by
    by_contra hall
    apply hnot3
    intro x
    have hx1 : ∃ k₁ : Fin 5, (g ^ k₁.1) • x ∉ actSupp G Ω H := by
      by_contra hnone
      exact hall ⟨x, 0, fun k _ ↦ not_not.mp fun hk ↦ hnone ⟨k, hk⟩⟩
    obtain ⟨k₁, hk₁⟩ := hx1
    have hx2 : ∃ k₂ : Fin 5, k₂ ≠ k₁ ∧ (g ^ k₂.1) • x ∉ actSupp G Ω H := by
      by_contra hnone2
      exact hall ⟨x, k₁, fun k hne ↦ not_not.mp fun hk ↦ hnone2 ⟨k, hne, hk⟩⟩
    obtain ⟨k₂, hne, hk₂⟩ := hx2
    exact ⟨k₁, k₂, hne.symm, hk₁, hk₂⟩
  refine ⟨hpent, fun I hI ↦ ?_⟩
  obtain ⟨x, k₀, hx⟩ := hpent
  have hmiss : ∃ j₀ : Fin 5, j₀ ∉ I := by
    by_contra hall_in
    have huniv : I = Finset.univ := by
      ext j
      exact ⟨fun _ ↦ Finset.mem_univ j, fun _ ↦ not_not.mp fun hj ↦ hall_in ⟨j, hj⟩⟩
    rw [huniv] at hI
    exact absurd hI (by decide)
  obtain ⟨j₀, hj₀⟩ := hmiss
  let s := k₀ + j₀
  refine ⟨(g ^ s.1) • x, fun i hi ↦ ?_⟩
  have hne : s - i ≠ k₀ := by
    intro heq
    have hij : i = j₀ := by
      have h' : (s - i) + i = k₀ + i := congrArg (· + i) heq
      have hs_eq : (k₀ + j₀ - i) + i = k₀ + j₀ := by
        fin_cases k₀ <;> fin_cases j₀ <;> fin_cases i <;> rfl
      dsimp only [s] at h'
      rw [hs_eq] at h'
      exact add_left_cancel h' |>.symm
    exact hj₀ (hij ▸ hi)
  refine ⟨(g ^ (s - i).1) • x, hx (s - i) hne, ?_⟩
  dsimp only
  rw [← mul_smul, ← pow_add, ← pow5_smul_mod h5 g (i.1 + (s - i).1)]
  have hmod : (i.1 + (s - i).1) % 5 = s.1 := by
    change (i + (s - i)).1 = s.1
    congr 1
    generalize s = s₀
    fin_cases s₀ <;> fin_cases i <;> rfl
  rw [hmod]

end FourHitsAction

section FourHitsCorollaries

/-- **Perfectness of Finite-Index Finite Residuals in Finitely Generated Exponent-`5` Groups**
(`FourTower.md` §1 & `FourHits.md` §6): If `D` is a finitely generated group of exponent dividing
`5` whose `finiteResidual D` has finite index, then `⁅finiteResidual D, finiteResidual D⁆ =
finiteResidual D`. -/
theorem exponent_five_finiteResidual_perfect {D : Type*} [Group D] [Group.FG D]
    (h5 : IsExponentFive D) [hfi : (finiteResidual D).FiniteIndex] :
    ⁅finiteResidual D, finiteResidual D⁆ = finiteResidual D := by
  let K := finiteResidual D
  let K' := ⁅K, K⁆
  have hK'_le_K : K' ≤ K := Subgroup.commutator_le.mpr fun a ha b hb ↦ comm_mem K ha hb
  apply le_antisymm hK'_le_K
  -- K' is normal in D:
  have hK'_norm : K'.Normal := by
    refine ⟨fun u hu g ↦ ?_⟩
    let Cg : Subgroup D :=
      { carrier := {w : D | g * w * g⁻¹ ∈ K'}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change g * (a * b) * g⁻¹ ∈ K'
          have h : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
          rw [h]; exact K'.mul_mem ha hb
        inv_mem' := fun {a} ha ↦ by
          change g * a⁻¹ * g⁻¹ ∈ K'
          have h : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
          rw [h]; exact K'.inv_mem ha }
    have hle : K' ≤ Cg := by
      rw [Subgroup.commutator_le]
      intro a ha b hb
      change g * ⁅a, b⁆ * g⁻¹ ∈ K'
      have hid : g * ⁅a, b⁆ * g⁻¹ = ⁅g * a * g⁻¹, g * b * g⁻¹⁆ := by
        simp only [commutatorElement_def]; group
      rw [hid]
      exact Subgroup.commutator_mem_commutator
        ((inferInstance : K.Normal).conj_mem a ha g)
        ((inferInstance : K.Normal).conj_mem b hb g)
    exact hle hu
  -- By Schreier's lemma, ↥K is finitely generated; its abelian exp-5 quotient K ⧸ K' is finite:
  have hK_fg : Group.FG ↥K := inferInstance
  obtain ⟨S, hS⟩ := Group.fg_iff.mp hK_fg
  have hS_fin : S.Finite := hS.2
  let L_S : List ↥K := hS_fin.toFinset.toList
  let π : D →* D ⧸ K' := QuotientGroup.mk' K'
  let M_ab : Subgroup (D ⧸ K') := K.map π
  have hM_comm : ∀ x ∈ M_ab, ∀ y ∈ M_ab, x * y = y * x := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement π a b]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.commutator_mem_commutator ha hb)
  have hM_exp5 : ∀ x ∈ M_ab, x ^ 5 = 1 := by
    rintro _ ⟨a, _, rfl⟩
    rw [← map_pow, h5 a, map_one]
  -- Evaluate exponent tuples (Fin n → Fin 5) into M_ab:
  have hfin_list : ∀ (L : List (D ⧸ K')), (∀ a ∈ L, a ∈ M_ab) →
      ∃ H_L : Subgroup (D ⧸ K'), H_L ≤ M_ab ∧ (∀ a ∈ L, a ∈ H_L) ∧ Finite ↥H_L := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨⊥, bot_le, fun _ h ↦ absurd h List.not_mem_nil, ?_⟩
      infer_instance
    | cons a tl ih =>
      intro hmem_L
      have ha_M : a ∈ M_ab := hmem_L a List.mem_cons_self
      obtain ⟨H_tl, hH_le, htl_in, hH_fin⟩ :=
        ih (fun b hb ↦ hmem_L b (List.mem_cons_of_mem a hb))
      have ha5 : a ^ 5 = 1 := hM_exp5 a ha_M
      have hapow_mod : ∀ n : ℕ, a ^ n = a ^ (n % 5) := by
        intro n
        have hdiv : n = n % 5 + 5 * (n / 5) := (Nat.mod_add_div n 5).symm
        conv_lhs => rw [hdiv, pow_add, pow_mul, ha5, one_pow, mul_one]
      let H_next : Subgroup (D ⧸ K') :=
        { carrier := {z | ∃ (e : Fin 5) (u : ↥H_tl), z = a ^ e.1 * u.1}
          one_mem' := ⟨0, 1, by simp⟩
          mul_mem' := fun {z₁ z₂} ⟨e₁, u₁, he₁⟩ ⟨e₂, u₂, he₂⟩ ↦ by
            subst he₁ he₂
            refine ⟨e₁ + e₂, u₁ * u₂, ?_⟩
            have hc : u₁.1 * a ^ e₂.1 = a ^ e₂.1 * u₁.1 := by
              have hae2 : a ^ e₂.1 ∈ M_ab := M_ab.pow_mem ha_M e₂.1
              exact hM_comm u₁.1 (hH_le u₁.2) (a ^ e₂.1) hae2
            calc (a ^ e₁.1 * u₁.1) * (a ^ e₂.1 * u₂.1)
                = a ^ e₁.1 * (u₁.1 * a ^ e₂.1) * u₂.1 := by group
              _ = (a ^ e₁.1 * a ^ e₂.1) * (u₁.1 * u₂.1) := by rw [hc]; group
              _ = a ^ (e₁ + e₂).1 * (u₁ * u₂).1 := by
                  rw [← pow_add, hapow_mod (e₁.1 + e₂.1)]; rfl
          inv_mem' := fun {z} ⟨e, u, he⟩ ↦ by
            subst he
            refine ⟨-e, u⁻¹, ?_⟩
            have hc : u.1⁻¹ * (a ^ e.1)⁻¹ = (a ^ e.1)⁻¹ * u.1⁻¹ :=
              hM_comm _ (M_ab.inv_mem (hH_le u.2)) _ (M_ab.inv_mem (M_ab.pow_mem ha_M e.1))
            have hainv : (a ^ e.1)⁻¹ = a ^ (-e).1 := by
              symm; apply eq_inv_of_mul_eq_one_right
              rw [← pow_add, hapow_mod (e.1 + (-e).1)]
              have hz : (e.1 + (-e).1) % 5 = 0 := by
                change (e + -e).1 = 0
                fin_cases e <;> rfl
              rw [hz, pow_zero]
            calc (a ^ e.1 * u.1)⁻¹ = u.1⁻¹ * (a ^ e.1)⁻¹ := by group
              _ = (a ^ e.1)⁻¹ * u.1⁻¹ := hc
              _ = a ^ (-e).1 * (u⁻¹).1 := by rw [hainv]; rfl }
      have hnext_le : H_next ≤ M_ab := by
        rintro _ ⟨e, u, rfl⟩
        exact M_ab.mul_mem (M_ab.pow_mem ha_M e.1) (hH_le u.2)
      have hnext_mem : ∀ b ∈ a :: tl, b ∈ H_next := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hbtl
        · exact ⟨1, 1, by simp⟩
        · exact ⟨0, ⟨b, htl_in b hbtl⟩, by simp⟩
      have hnext_fin : Finite ↥H_next := by
        let f : Fin 5 × ↥H_tl → ↥H_next := fun p ↦ ⟨a ^ p.1.1 * p.2.1, ⟨p.1, p.2, rfl⟩⟩
        have hf_surj : Function.Surjective f := by
          rintro ⟨z, e, u, rfl⟩
          exact ⟨(e, u), rfl⟩
        exact Finite.of_surjective f hf_surj
      exact ⟨H_next, hnext_le, hnext_mem, hnext_fin⟩
  let L_Q : List (D ⧸ K') := L_S.map (fun k ↦ π k.1)
  have hLQ_mem : ∀ x ∈ L_Q, x ∈ M_ab := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨k.1, k.2, rfl⟩
  obtain ⟨H_L, hHL_le, hLQ_in, hHL_fin⟩ := hfin_list L_Q hLQ_mem
  have hM_le_HL : M_ab ≤ H_L := by
    rintro _ ⟨k, hk, rfl⟩
    let Pre : Subgroup ↥K := H_L.comap (π.comp K.subtype)
    have hS_sub : S ⊆ (Pre : Set ↥K) := by
      intro s hs
      have hs_list : s ∈ L_S := Finset.mem_toList.mpr (hS_fin.mem_toFinset.mpr hs)
      exact hLQ_in (π s.1) (List.mem_map_of_mem hs_list)
    have hPre_top : Pre = ⊤ := top_unique (hS.1 ▸ (Subgroup.closure_le Pre).mpr hS_sub)
    have hk_pre : (⟨k, hk⟩ : ↥K) ∈ Pre := by rw [hPre_top]; trivial
    exact hk_pre
  have hM_eq : M_ab = H_L := le_antisymm hM_le_HL hHL_le
  have hM_fin : Finite ↥M_ab := hM_eq ▸ hHL_fin
  have hM_fi : M_ab.FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective K (QuotientGroup.mk'_surjective K')
  have hQ_fin : Finite (D ⧸ K') :=
    (Subgroup.finite_iff_finite_and_finiteIndex M_ab).mpr (And.intro hM_fin hM_fi)
  have hK'_fi : K'.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hQ_fin
  exact sInf_le ⟨hK'_norm, hK'_fi⟩

/-- **Fifth-Position Consequence: Triviality of Perfect Subgroups and Local Finiteness on
`A ∩ g⁻ⁱ • A`** (`FourHits.md` §6, `#287`): If `A : Set Ω` contains no full `g`-pentagon
(`∀ x : Ω, ∃ k : Fin 5, (g ^ k.1) • x ∉ A`) and `i : Fin 5` (`i ≠ 0`), then for any subgroup
`L ≤ G` whose support lies in `{y ∈ A | (g ^ i.1) • y ∈ A}`:
1. Every perfect subgroup `P ≤ L` acts trivially on `Ω` (`actSupp G Ω P = ∅`, and `P = ⊥` when
   `[FaithfulSMul G Ω]`); and
2. Under `[FaithfulSMul G Ω]`, every finitely generated subgroup `F ≤ L` whose `finiteResidual ↥F`
   has finite index is **finite**. -/
theorem exponent_five_inter_translate_locallyFinite {G Ω : Type*} [Group G] [MulAction G Ω]
    (h5 : IsExponentFive G) (A : Set Ω) (g : G)
    (hno5 : ∀ x : Ω, ∃ k : Fin 5, (g ^ k.1) • x ∉ A)
    (i : Fin 5) (hi : i ≠ 0) (L : Subgroup G)
    (hsupp : actSupp G Ω L ⊆ {y : Ω | y ∈ A ∧ (g ^ i.1) • y ∈ A}) :
    (∀ P : Subgroup G, P ≤ L → ⁅P, P⁆ = P → actSupp G Ω P = ∅) ∧
      (FaithfulSMul G Ω → ∀ F : Subgroup G, F ≤ L → Group.FG ↥F →
        (finiteResidual ↥F).FiniteIndex → Finite ↥F) := by
  have hP_empty : ∀ P : Subgroup G, P ≤ L → ⁅P, P⁆ = P → actSupp G Ω P = ∅ := by
    intro P hPL hP_perf
    by_contra hne
    have hnonempty : (actSupp G Ω P).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨x, k₀, hx⟩ := (exponent_five_four_translates_perfect_support h5 P hP_perf hnonempty g).1
    obtain ⟨k, hk_notA⟩ := hno5 x
    have hPL_supp : actSupp G Ω P ⊆ {y : Ω | y ∈ A ∧ (g ^ i.1) • y ∈ A} := fun y ⟨p, hp, hpy⟩ ↦
      hsupp ⟨p, hPL hp, hpy⟩
    -- Both k and k - i lie outside actSupp G Ω P, yet k ≠ k - i:
    have hk1_out : (g ^ k.1) • x ∉ actSupp G Ω P := fun hin ↦ hk_notA (hPL_supp hin).1
    have hk2_out : (g ^ (k - i).1) • x ∉ actSupp G Ω P := by
      intro hin
      have hgi : (g ^ i.1) • ((g ^ (k - i).1) • x) ∈ A := (hPL_supp hin).2
      rw [← mul_smul, ← pow_add] at hgi
      have div_eq : i.1 + (k - i).1 = (i.1 + (k - i).1) % 5 + 5 * ((i.1 + (k - i).1) / 5) :=
        (Nat.mod_add_div _ 5).symm
      rw [div_eq, pow_add, pow_mul, h5 g, one_pow, mul_one] at hgi
      have hmod : (i.1 + (k - i).1) % 5 = k.1 := by
        change (i + (k - i)).1 = k.1
        congr 1; fin_cases k <;> fin_cases i <;> rfl
      rw [hmod] at hgi
      exact hk_notA hgi
    have hk1_eq : k = k₀ := not_not.mp fun hne1 ↦ hk1_out (hx k hne1)
    have hk2_eq : k - i = k₀ := not_not.mp fun hne2 ↦ hk2_out (hx (k - i) hne2)
    have hki : k - i = k := hk2_eq.trans hk1_eq.symm
    have hi0 : i = 0 := by
      fin_cases k <;> fin_cases i <;> first | rfl | exact absurd hki (by decide)
    exact hi hi0
  refine ⟨hP_empty, fun hfaith F hFL hFG hfi ↦ ?_⟩
  have h5F : IsExponentFive ↥F := fun u ↦ Subtype.ext (h5 u.1)
  have hK_perf : ⁅finiteResidual ↥F, finiteResidual ↥F⁆ = finiteResidual ↥F :=
    @exponent_five_finiteResidual_perfect ↥F _ hFG h5F hfi
  let P : Subgroup G := (finiteResidual ↥F).map F.subtype
  have hPL : P ≤ L := by
    rintro _ ⟨u, _, rfl⟩
    exact hFL u.2
  have hP_perf : ⁅P, P⁆ = P := by
    apply le_antisymm (Subgroup.commutator_le.mpr fun a ha b hb ↦ comm_mem P ha hb)
    rintro _ ⟨u, hu, rfl⟩
    rw [← hK_perf] at hu
    have hmap : (⁅finiteResidual ↥F, finiteResidual ↥F⁆).map F.subtype ≤ ⁅P, P⁆ := by
      rw [Subgroup.map_le_iff_le_comap, Subgroup.commutator_le]
      intro a ha b hb
      change F.subtype ⁅a, b⁆ ∈ ⁅P, P⁆
      rw [map_commutatorElement F.subtype a b]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_map_of_mem F.subtype ha)
        (Subgroup.mem_map_of_mem F.subtype hb)
    exact hmap ⟨u, hu, rfl⟩
  have hemp := hP_empty P hPL hP_perf
  have hK_bot : finiteResidual ↥F = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    apply Subtype.ext
    apply hfaith.eq_of_smul_eq_smul
    intro y
    rw [OneMemClass.coe_one, one_smul]
    by_contra hmov
    have hy_in : y ∈ actSupp G Ω P := ⟨u.1, ⟨u, hu, rfl⟩, hmov⟩
    rw [hemp] at hy_in
    exact hy_in
  rw [hK_bot] at hfi
  exact Subgroup.finiteIndex_bot_iff.mp hfi

/-- **Split / Fixed-Point-Free Three-Translate Five-Hits Theorem** (`FourHits.md` §6 second
paragraph, `#287`): In a faithful action of an exponent-`5` group `G` on `Ω` with `N ◁ G` and
`g ∈ G` acting fixed-point-freely by conjugation on `N \ {1}` (`∀ n ∈ N, g * n * g⁻¹ = n → n = 1`),
for any `1 ≠ n ∈ N`:
1. Unconditionally (with zero restricted Burnside input), `D = ⟨g⁻¹ n g, g⁻² n g²⟩` is **infinite**;
2. If `H ≤ G` is perfect (`⁅H, H⁆ = H`), the supports of `n`, `g⁻¹ n g`, and `g⁻² n g²` all lie in
   `actSupp G Ω H`, and `(finiteResidual ↥D).FiniteIndex` holds, then **some `g`-pentagon of
   `actSupp G Ω H` has all five positions active** (`∃ x : Ω, ∀ k : Fin 5, (g ^ k.1) • x ∈
   actSupp G Ω H`). -/
theorem exponent_five_fpf_three_translates_five_hits {G Ω : Type*} [Group G] [MulAction G Ω]
    [hfaith : FaithfulSMul G Ω] (h5 : IsExponentFive G)
    (N : Subgroup G) [hN : N.Normal] (g : G)
    (hfpf : ∀ n ∈ N, g * n * g⁻¹ = n → n = 1)
    {n : G} (hn : n ∈ N) (hne : n ≠ 1) :
    let n₁ := g⁻¹ * n * g
    let n₂ := (g ^ 2)⁻¹ * n * (g ^ 2)
    let D := Subgroup.closure ({n₁, n₂} : Set G)
    Infinite ↥D ∧
      (∀ H : Subgroup G, ⁅H, H⁆ = H →
        (∀ y : Ω, n • y ≠ y → y ∈ actSupp G Ω H) →
        (∀ y : Ω, n₁ • y ≠ y → y ∈ actSupp G Ω H) →
        (∀ y : Ω, n₂ • y ≠ y → y ∈ actSupp G Ω H) →
        (finiteResidual ↥D).FiniteIndex →
        ∃ x : Ω, ∀ k : Fin 5, (g ^ k.1) • x ∈ actSupp G Ω H) := by
  intro n₁ n₂ D
  have hnot_fin : ¬ Finite ↥D := by
    intro hD_fin
    -- D is conjugate by g to D₀ = ⟨n, g⁻¹ * n * g⟩:
    let D₀ := Subgroup.closure ({n, n₁} : Set G)
    let conjG : G →* G :=
      { toFun := fun u ↦ g * u * g⁻¹
        map_one' := by group
        map_mul' := fun a b ↦ by group }
    have hmap_D : D.map conjG = D₀ := by
      simp only [D, D₀, MonoidHom.map_closure]
      congr 1
      ext u
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, rfl | rfl, rfl⟩
        · left; change g * (g⁻¹ * n * g) * g⁻¹ = n; group
        · right; change g * ((g ^ 2)⁻¹ * n * (g ^ 2)) * g⁻¹ = g⁻¹ * n * g; rw [sq]; group
      · rintro (h_eq | h_eq)
        · rw [h_eq]; exact ⟨n₁, Or.inl rfl, by change g * (g⁻¹ * n * g) * g⁻¹ = n; group⟩
        · rw [h_eq]
          refine ⟨n₂, Or.inr rfl, ?_⟩
          change g * ((g ^ 2)⁻¹ * n * (g ^ 2)) * g⁻¹ = g⁻¹ * n * g
          rw [sq]; group
    have hD₀_fin : Finite ↥D₀ := by
      rw [← hmap_D]
      let f : ↥D → ↥(D.map conjG) := fun u ↦ ⟨conjG u.1, ⟨u.1, u.2, rfl⟩⟩
      have hf_surj : Function.Surjective f := by
        rintro ⟨w, u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
      exact Finite.of_surjective f hf_surj
    have hE_fin : Finite ↥(Subgroup.closure ({n, g} : Set G)) :=
      (exponent_five_adjacent_finite_iff h5 n g).mp hD₀_fin
    let E := Subgroup.closure ({n, g} : Set G)
    let N_E : Subgroup ↥E := N.subgroupOf E
    have hNE_fin : Finite ↥N_E :=
      @Finite.of_injective ↥N_E ↥E hE_fin Subtype.val Subtype.coe_injective
    have h5_NE : IsExponentFive ↥N_E := fun u ↦ Subtype.ext (Subgroup.coe_pow N_E u 5 ▸
      Subtype.ext (h5 u.1.1))
    let g_E : ↥E := ⟨g, Subgroup.subset_closure (Set.mem_insert_of_mem n rfl)⟩
    let φ_aut : ↥N_E ≃* ↥N_E :=
      { toFun := fun u ↦ ⟨g_E * u.1 * g_E⁻¹, hN.conj_mem u.1.1 u.2 g⟩
        invFun := fun u ↦ ⟨g_E⁻¹ * u.1 * g_E, hN.conj_mem' u.1.1 u.2 g⟩
        left_inv := fun u ↦ by apply Subtype.ext; apply Subtype.ext; dsimp only [g_E]; group
        right_inv := fun u ↦ by apply Subtype.ext; apply Subtype.ext; dsimp only [g_E]; group
        map_mul' := fun a b ↦ by
          apply Subtype.ext; apply Subtype.ext
          simp only [g_E, Subgroup.coe_mul, InvMemClass.coe_inv]; group }
    have hφ5 : φ_aut ^ 5 = 1 := by
      have hp5 : φ_aut ^ 5 = φ_aut * (φ_aut * (φ_aut * (φ_aut * φ_aut))) := by
        rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ', show (4 : ℕ) = 3 + 1 from rfl, pow_succ',
          show (3 : ℕ) = 2 + 1 from rfl, pow_succ', sq]
      refine MulEquiv.ext fun u ↦ ?_
      rw [hp5]
      apply Subtype.ext; apply Subtype.ext
      change g * (g * (g * (g * (g * u.1.1 * g⁻¹) * g⁻¹) * g⁻¹) * g⁻¹) * g⁻¹ = u.1.1
      have heq : g * (g * (g * (g * (g * u.1.1 * g⁻¹) * g⁻¹) * g⁻¹) * g⁻¹) * g⁻¹ =
          (g ^ 5) * u.1.1 * (g ^ 5)⁻¹ := by
        rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ, show (4 : ℕ) = 3 + 1 from rfl,
          pow_succ, show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]
        group
      rw [heq, h5 g]; group
    have hφ_fpf : ∀ u : ↥N_E, φ_aut u = u → u = 1 := by
      intro u hu
      have h1 : g * u.1.1 * g⁻¹ = u.1.1 := congrArg (fun w : ↥N_E ↦ w.1.1) hu
      apply Subtype.ext; apply Subtype.ext
      exact hfpf u.1.1 u.2 h1
    let hn_E : ↥N_E := ⟨⟨n, Subgroup.subset_closure (Set.mem_insert n {g})⟩, hn⟩
    have htriv : hn_E = 1 :=
      @exponent_five_fpf_aut_trivial_of_finite ↥N_E _ hNE_fin h5_NE φ_aut hφ5 hφ_fpf hn_E
    have hn1 : ((hn_E : ↥E) : G) = (((1 : ↥N_E) : ↥E) : G) :=
      congrArg (fun w : ↥N_E ↦ ((w : ↥E) : G)) htriv
    rw [OneMemClass.coe_one, OneMemClass.coe_one] at hn1
    exact hne hn1
  refine ⟨⟨hnot_fin⟩, fun H hH hs0 hs1 hs2 hfi ↦ ?_⟩
  by_contra hno5
  have hno5' : ∀ x : Ω, ∃ k : Fin 5, (g ^ k.1) • x ∉ actSupp G Ω H := fun x ↦ by
    by_contra hall
    exact hno5 ⟨x, fun k ↦ not_not.mp fun hk ↦ hall ⟨k, hk⟩⟩
  -- Both n₁ and n₂ are supported on {y ∈ actSupp H | g • y ∈ actSupp H}:
  have hD_supp : actSupp G Ω D ⊆
      {y : Ω | y ∈ actSupp G Ω H ∧ (g ^ (1 : Fin 5).1) • y ∈ actSupp G Ω H} := by
    rintro y ⟨d, hd, hdy⟩
    let S_good : Set Ω := {y : Ω | y ∈ actSupp G Ω H ∧ g • y ∈ actSupp G Ω H}
    change y ∈ actSupp G Ω H ∧ (g ^ (1 : Fin 5).1) • y ∈ actSupp G Ω H
    rw [show (1 : Fin 5).1 = 1 from rfl, pow_one]
    have hfix_compl : ∀ z : Ω, z ∉ S_good → d • z = z := by
      intro z hz
      have hle : D ≤ MulAction.stabilizer G z := by
        refine (Subgroup.closure_le (MulAction.stabilizer G z)).mpr ?_
        rintro u (rfl | rfl)
        · change n₁ • z = z
          by_contra hmov1
          have hz1 : z ∈ actSupp G Ω H := hs1 z hmov1
          have hmov0 : n • (g • z) ≠ g • z := by
            intro heq
            have h' : g⁻¹ • (n • (g • z)) = g⁻¹ • (g • z) := congrArg (g⁻¹ • ·) heq
            rw [← mul_smul, ← mul_smul, inv_smul_smul] at h'
            exact hmov1 h'
          exact hz ⟨hz1, hs0 (g • z) hmov0⟩
        · change n₂ • z = z
          by_contra hmov2
          have hz1 : z ∈ actSupp G Ω H := hs2 z hmov2
          have hmov1' : n₁ • (g • z) ≠ g • z := by
            intro heq
            have h' : g⁻¹ • (n₁ • (g • z)) = g⁻¹ • (g • z) := congrArg (g⁻¹ • ·) heq
            rw [inv_smul_smul] at h'
            have hn2_eq : g⁻¹ * n₁ * g = n₂ := by dsimp only [n₁, n₂]; rw [sq]; group
            rw [← mul_smul, ← mul_smul, hn2_eq] at h'
            exact hmov2 h'
          exact hz ⟨hz1, hs1 (g • z) hmov1'⟩
      exact hle hd
    by_contra hy_not
    exact hdy (hfix_compl y hy_not)
  have hD_fg : Group.FG ↥D := by
    rw [Group.fg_iff]
    refine ⟨{⟨n₁, Subgroup.subset_closure (Set.mem_insert n₁ {n₂})⟩,
             ⟨n₂, Subgroup.subset_closure (Set.mem_insert_of_mem n₁ rfl)⟩}, ?_,
            Set.toFinite _⟩
    apply top_unique
    rintro ⟨u, hu⟩ _
    let L_top : Subgroup G :=
      (Subgroup.closure ({⟨n₁, Subgroup.subset_closure (Set.mem_insert n₁ {n₂})⟩,
        ⟨n₂, Subgroup.subset_closure (Set.mem_insert_of_mem n₁ rfl)⟩} : Set ↥D)).map D.subtype
    have hD_le : D ≤ L_top := by
      refine (Subgroup.closure_le L_top).mpr ?_
      rintro w (rfl | rfl)
      · exact ⟨⟨n₁, _⟩, Subgroup.subset_closure (Set.mem_insert _ _), rfl⟩
      · exact ⟨⟨n₂, _⟩, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), rfl⟩
    obtain ⟨v, hv, heq⟩ := hD_le hu
    have hv_eq : v = ⟨u, hu⟩ := Subtype.ext heq
    rwa [← hv_eq]
  have hfin := (exponent_five_inter_translate_locallyFinite h5 (actSupp G Ω H) g hno5' 1
    (by decide) D hD_supp).2 hfaith D le_rfl hD_fg hfi
  exact hnot_fin hfin

/-- **Simultaneous Four-Choice Generation Test** (`FourHits.md` §7, `#287`, arbitrary group `G`):
If `G` has exponent dividing `5`, `H ≤ G` is perfect (`⁅H, H⁆ = H`), and `H` normally generates
`G` (`Subgroup.normalClosure (H : Set G) = ⊤`), then for every `g : G`, every `I : Finset (Fin 5)`
with `I.card ≤ 4`, and **every** choice function `choice : G → Fin 5` (`∀ u, choice u ∈ I`),
the conjugates `u⁻¹ * (g ^ (choice u).1) * h * (g ^ (choice u).1)⁻¹ * u` (`u : G`, `h ∈ H`)
generate `G`. -/
theorem exponent_five_four_choices_simultaneous_generation {G : Type*} [Group G]
    (h5 : IsExponentFive G) (H : Subgroup G) (hH : ⁅H, H⁆ = H)
    (hnorm : Subgroup.normalClosure (H : Set G) = ⊤)
    (g : G) (I : Finset (Fin 5)) (hI : I.card ≤ 4)
    (choice : G → Fin 5) (hchoice : ∀ u : G, choice u ∈ I) :
    Subgroup.closure {v : G | ∃ u : G, ∃ h ∈ H,
      v = u⁻¹ * (g ^ (choice u).1) * h * (g ^ (choice u).1)⁻¹ * u} = ⊤ := by
  let Q := Subgroup.closure {v : G | ∃ u : G, ∃ h ∈ H,
    v = u⁻¹ * (g ^ (choice u).1) * h * (g ^ (choice u).1)⁻¹ * u}
  have hemp : ¬ (actSupp G (G ⧸ Q) H).Nonempty := by
    intro hne
    obtain ⟨y, hy⟩ := (exponent_five_four_translates_perfect_support h5 H hH hne g).2 I hI
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨a, ha, ha_eq⟩ := hy (choice u) (hchoice u)
    have ha_val : a = QuotientGroup.mk ((g ^ (choice u).1)⁻¹ * u) := by
      have h' := congrArg ((g ^ (choice u).1)⁻¹ • ·) ha_eq
      rw [inv_smul_smul] at h'
      exact h'
    rw [ha_val] at ha
    obtain ⟨h, hh, hmov⟩ := ha
    apply hmov
    change QuotientGroup.mk (h * ((g ^ (choice u).1)⁻¹ * u)) =
      QuotientGroup.mk ((g ^ (choice u).1)⁻¹ * u)
    apply QuotientGroup.eq.mpr
    have heq : (h * ((g ^ (choice u).1)⁻¹ * u))⁻¹ * ((g ^ (choice u).1)⁻¹ * u) =
        u⁻¹ * (g ^ (choice u).1) * h⁻¹ * (g ^ (choice u).1)⁻¹ * u := by group
    rw [heq]
    exact Subgroup.subset_closure ⟨u, h⁻¹, H.inv_mem hh, rfl⟩
  let C : Subgroup G :=
    { carrier := {x : G | ∀ u : G, u * x * u⁻¹ ∈ Q}
      one_mem' := fun _ ↦ by simp
      mul_mem' := fun {a b} ha hb u ↦ by
        have h : u * (a * b) * u⁻¹ = (u * a * u⁻¹) * (u * b * u⁻¹) := by group
        rw [h]; exact Q.mul_mem (ha u) (hb u)
      inv_mem' := fun {a} ha u ↦ by
        have h : u * a⁻¹ * u⁻¹ = (u * a * u⁻¹)⁻¹ := by group
        rw [h]; exact Q.inv_mem (ha u) }
  have hC_norm : C.Normal := ⟨fun x hx k u ↦ by
    have h : u * (k * x * k⁻¹) * u⁻¹ = (u * k) * x * (u * k)⁻¹ := by group
    rw [h]; exact hx (u * k)⟩
  have hH_le_C : (H : Set G) ⊆ C := by
    intro h hh u
    have hfix : (QuotientGroup.mk (h⁻¹ * u⁻¹) : G ⧸ Q) = QuotientGroup.mk u⁻¹ := by
      change h⁻¹ • (QuotientGroup.mk u⁻¹ : G ⧸ Q) = QuotientGroup.mk u⁻¹
      by_contra hmov
      exact hemp ⟨QuotientGroup.mk u⁻¹, h⁻¹, H.inv_mem hh, hmov⟩
    have hrel : (h⁻¹ * u⁻¹)⁻¹ * u⁻¹ ∈ Q := QuotientGroup.eq.mp hfix
    have heq : (h⁻¹ * u⁻¹)⁻¹ * u⁻¹ = u * h * u⁻¹ := by group
    rwa [heq] at hrel
  have hC_le_Q : C ≤ Q := fun x hx ↦ by simpa using hx 1
  have htop_le : (⊤ : Subgroup G) ≤ Q := by
    rw [← hnorm]
    exact le_trans (Subgroup.normalClosure_le_normal hH_le_C) hC_le_Q
  exact top_unique htop_le

/-- **Finitely-Generated Simultaneous Finite-List Four-Choice Theorem** (`FourHits.md` §7 second
paragraph, `#287`): When `[Group.FG G]` holds (requiring no separate countability assumption),
there exists a **single finite subset `F : Finset G`** such that for **every** choice function
`choice : G → Fin 5` (`∀ u, choice u ∈ I`, `I.card ≤ 4`), the conjugates indexed by `u ∈ F`
already generate `G`. -/
theorem exponent_five_four_choices_fg_finite_list {G : Type*} [Group G] [hFG : Group.FG G]
    (h5 : IsExponentFive G) (H : Subgroup G) (hH : ⁅H, H⁆ = H)
    (hnorm : Subgroup.normalClosure (H : Set G) = ⊤)
    (g : G) (I : Finset (Fin 5)) (hI : I.card ≤ 4) :
    ∃ F : Finset G, ∀ choice : G → Fin 5, (∀ u : G, choice u ∈ I) →
      Subgroup.closure {v : G | ∃ u ∈ F, ∃ h ∈ H,
        v = u⁻¹ * (g ^ (choice u).1) * h * (g ^ (choice u).1)⁻¹ * u} = ⊤ := by
  classical
  by_contra hbad
  have hbad_F : ∀ F : Finset G, ∃ c : G → Fin 5, (∀ u : G, c u ∈ I) ∧
      Subgroup.closure {v : G | ∃ u ∈ F, ∃ h ∈ H,
        v = u⁻¹ * (g ^ (c u).1) * h * (g ^ (c u).1)⁻¹ * u} ≠ ⊤ := by
    intro F
    by_contra hgood
    exact hbad ⟨F, fun c hc ↦ not_not.mp fun hne ↦ hgood ⟨c, hc, hne⟩⟩
  choose cF hcF_in hcF_ne using hbad_F
  let 𝓤 : Ultrafilter (Finset G) := Ultrafilter.of Filter.atTop
  have h𝓤_le : (𝓤 : Filter (Finset G)) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
  -- Ultrafilter finite-union pigeonhole on I:
  have hfin_union : ∀ (u : G) (J : Finset (Fin 5)),
      {F : Finset G | cF F u ∈ J} ∈ (𝓤 : Filter (Finset G)) →
      ∃ i ∈ J, {F : Finset G | cF F u = i} ∈ (𝓤 : Filter (Finset G)) := by
    intro u J
    induction J using Finset.induction_on with
    | empty =>
      intro hemp_in
      have hemp_eq : {F : Finset G | cF F u ∈ (∅ : Finset (Fin 5))} = ∅ := by
        ext F; simp
      rw [hemp_eq] at hemp_in
      exact False.elim (Filter.empty_notMem (𝓤 : Filter (Finset G)) hemp_in)
    | insert a J' ha ih =>
      intro hins_in
      by_cases ha_in : {F : Finset G | cF F u = a} ∈ (𝓤 : Filter (Finset G))
      · exact ⟨a, Finset.mem_insert_self a J', ha_in⟩
      · have hcompl : {F : Finset G | cF F u ≠ a} ∈ (𝓤 : Filter (Finset G)) :=
          Ultrafilter.compl_mem_iff_notMem.mpr ha_in
        have hJ'_in : {F : Finset G | cF F u ∈ J'} ∈ (𝓤 : Filter (Finset G)) := by
          refine Filter.mem_of_superset (Filter.inter_mem hins_in hcompl) ?_
          intro F ⟨h1, h2⟩
          rcases Finset.mem_insert.mp h1 with h_eq | h_in
          · exact absurd h_eq h2
          · exact h_in
        obtain ⟨i, hi, hi_mem⟩ := ih hJ'_in
        exact ⟨i, Finset.mem_insert_of_mem hi, hi_mem⟩
  have hpick : ∀ u : G, ∃ i ∈ I, {F : Finset G | cF F u = i} ∈ (𝓤 : Filter (Finset G)) := by
    intro u
    refine hfin_union u I ?_
    have huniv : {F : Finset G | cF F u ∈ I} = Set.univ :=
      Set.eq_univ_of_forall fun F ↦ hcF_in F u
    rw [huniv]
    exact Filter.univ_mem
  choose choice hchoice_in hchoice_mem using hpick
  have hfull_top :=
    exponent_five_four_choices_simultaneous_generation h5 H hH hnorm g I hI choice hchoice_in
  -- Every element of Subgroup.closure (full set) uses only a finite subset of u's:
  let genAt : G → Fin 5 → Set G := fun u i ↦
    {v : G | ∃ h ∈ H, v = u⁻¹ * (g ^ i.1) * h * (g ^ i.1)⁻¹ * u}
  let subFin : Finset G → Subgroup G := fun E ↦
    Subgroup.closure {v : G | ∃ u ∈ E, v ∈ genAt u (choice u)}
  have hfin_supp : ∀ w ∈ Subgroup.closure {v : G | ∃ u : G, ∃ h ∈ H,
      v = u⁻¹ * (g ^ (choice u).1) * h * (g ^ (choice u).1)⁻¹ * u},
      ∃ E : Finset G, w ∈ subFin E := by
    intro w hw
    refine Subgroup.closure_induction
      (fun v hv ↦ ?_)
      ⟨∅, (subFin ∅).one_mem⟩
      (fun x y _ _ ⟨Ex, hEx⟩ ⟨Ey, hEy⟩ ↦ by
        refine ⟨Ex ∪ Ey, (subFin (Ex ∪ Ey)).mul_mem ?_ ?_⟩
        · refine Subgroup.closure_mono ?_ hEx
          rintro z ⟨u, hu, hz⟩
          exact ⟨u, Finset.mem_union_left Ey hu, hz⟩
        · refine Subgroup.closure_mono ?_ hEy
          rintro z ⟨u, hu, hz⟩
          exact ⟨u, Finset.mem_union_right Ex hu, hz⟩)
      (fun x _ ⟨Ex, hEx⟩ ↦ ⟨Ex, (subFin Ex).inv_mem hEx⟩)
      hw
    obtain ⟨u, h, hh, rfl⟩ := hv
    exact ⟨{u}, Subgroup.subset_closure ⟨u, Finset.mem_singleton_self u, h, hh, rfl⟩⟩
  obtain ⟨S_gen, hS_gen⟩ := Group.fg_iff.mp hFG
  have hS_fin : S_gen.Finite := hS_gen.2
  have hfin_set : ∀ K : Finset G, ∃ E : Finset G, (K : Set G) ⊆ (subFin E : Set G) := by
    intro K
    induction K using Finset.induction_on with
    | empty => exact ⟨∅, by simp⟩
    | insert x K' _ ih =>
      obtain ⟨E', hE'⟩ := ih
      have hx_in : x ∈ Subgroup.closure {v : G | ∃ u : G, ∃ h ∈ H,
          v = u⁻¹ * (g ^ (choice u).1) * h * (g ^ (choice u).1)⁻¹ * u} := by
        rw [hfull_top]; trivial
      obtain ⟨Ex, hEx⟩ := hfin_supp x hx_in
      refine ⟨Ex ∪ E', fun z hz ↦ ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · refine Subgroup.closure_mono ?_ hEx
        rintro v ⟨u, hu, hv⟩
        exact ⟨u, Finset.mem_union_left E' hu, hv⟩
      · refine Subgroup.closure_mono ?_ (hE' hz')
        rintro v ⟨u, hu, hv⟩
        exact ⟨u, Finset.mem_union_right Ex hu, hv⟩
  obtain ⟨F₀, hF₀_sub⟩ := hfin_set hS_fin.toFinset
  have hS_le_F₀ : S_gen ⊆ (subFin F₀ : Set G) := fun z hz ↦
    hF₀_sub (hS_fin.mem_toFinset.mpr hz)
  have hF₀_top : subFin F₀ = ⊤ :=
    top_unique (hS_gen.1 ▸ (Subgroup.closure_le (subFin F₀)).mpr hS_le_F₀)
  -- Intersect {F | F₀ ⊆ F} with ⋂ u ∈ F₀, {F | cF F u = choice u} in 𝓤:
  have hagree_mem : ∀ E : Finset G,
      {F : Finset G | ∀ u ∈ E, cF F u = choice u} ∈ (𝓤 : Filter (Finset G)) := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      have heq : {F : Finset G | ∀ u ∈ (∅ : Finset G), cF F u = choice u} = Set.univ := by
        ext F; simp
      rw [heq]; exact Filter.univ_mem
    | insert a E' _ ih =>
      refine Filter.mem_of_superset (Filter.inter_mem (hchoice_mem a) ih) ?_
      intro F ⟨h1, h2⟩ u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact h1
      · exact h2 u hu'
  have hsup_mem : {F : Finset G | F₀ ⊆ F} ∈ (𝓤 : Filter (Finset G)) :=
    h𝓤_le (Filter.mem_atTop F₀)
  have hboth := Filter.inter_mem hsup_mem (hagree_mem F₀)
  obtain ⟨F_star, hF₀_le_star, hagree_star⟩ := Filter.nonempty_of_mem hboth
  apply hcF_ne F_star
  apply top_unique
  rw [← hF₀_top]
  refine Subgroup.closure_mono ?_
  rintro v ⟨u, hu, h, hh, rfl⟩
  exact ⟨u, hF₀_le_star hu, h, hh, by rw [hagree_star u hu]⟩

end FourHitsCorollaries

end FourHitsFormalization

/-! ## Axiom Audit -/

section AxiomAudit

#print axioms BurnsideFrontier.two_engel_triple_comm_pow_three
#print axioms BurnsideFrontier.two_engel_class_two_of_exp_five
#print axioms BurnsideFrontier.wreath_four_hit_two_engel
#print axioms BurnsideFrontier.wreath_four_hit_class_two
#print axioms BurnsideFrontier.wreath_four_hit_perfect_trivial
#print axioms BurnsideFrontier.wreath_five_fibers_active_of_perfect
#print axioms BurnsideFrontier.subnormal_step_core_class_two
#print axioms BurnsideFrontier.perfect_normal_in_normal_is_normal
#print axioms BurnsideFrontier.subnormal_coset_five_hits_of_perfect
#print axioms BurnsideFrontier.cubic_automorphism_perfect_trivial
#print axioms BurnsideFrontier.exponent_five_four_translates_perfect_support
#print axioms BurnsideFrontier.exponent_five_finiteResidual_perfect
#print axioms BurnsideFrontier.exponent_five_inter_translate_locallyFinite
#print axioms BurnsideFrontier.exponent_five_fpf_three_translates_five_hits
#print axioms BurnsideFrontier.exponent_five_four_choices_simultaneous_generation
#print axioms BurnsideFrontier.exponent_five_four_choices_fg_finite_list

end AxiomAudit

end BurnsideFrontier
