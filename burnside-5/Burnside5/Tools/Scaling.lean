-- Burnside5/Tools/Scaling.lean
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring
open scoped Pointwise

/-! Augmentation scaling for an elementary abelian group of exponent five.
For the application take R = ℤ[A] and z i = gᵢ − 1. -/
namespace Burnside.Scaling

variable {R : Type*} [CommRing R] {r n : ℕ}

private theorem five_step (z : R) (h : (1+z)^5 = 1) :
    5*z = z^5 * (z^3 + 3*z^2 + 2*z - 1) := by
  calc
    5*z = z^5 * (z^3 + 3*z^2 + 2*z - 1) +
        ((1+z)^5-1)*(-z^3+2*z^2-2*z+1) := by ring
    _ = _ := by rw [h, sub_self, zero_mul, add_zero]

private theorem fifth (z : R) (h : (1+z)^5 = 1) :
    z^5 = 5 * (z * (-1 - 2*z - 2*z^2 - z^3)) := by
  calc
    z^5 = 5 * (z * (-1 - 2*z - 2*z^2 - z^3)) + ((1+z)^5-1) := by ring
    _ = _ := by rw [h, sub_self, add_zero]

private theorem generator_powers (s : Set R) (k : ℕ) :
    Ideal.span s ^ k = Ideal.span (s ^ k) := by
  induction k with
  | zero => simp [Ideal.one_eq_top, ← Set.singleton_one]
  | succ k ih => rw [pow_succ, ih, Ideal.span_mul_span, pow_succ]

private theorem product_mem (I : Ideal R) {α : Type*}
    (f : α → R) (hf : ∀ i, f i ∈ I) (s : Finset α) :
    ∏ i ∈ s, f i ∈ I ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact Ideal.mul_mem_mul (hf a) ih

theorem lower (z : Fin r → R) (h : ∀ i, (1+z i)^5 = 1) (hn : 1 ≤ n) :
    Ideal.span {(5:R)} * Ideal.span (Set.range z) ^ n ≤
      Ideal.span (Set.range z) ^ (n + 4) := by
  have step : Ideal.span {(5:R)} * Ideal.span (Set.range z) ≤
      Ideal.span (Set.range z) ^ 5 := by
    rw [Ideal.span_mul_span, Ideal.span_le]
    rintro x ⟨a, ha, b, ⟨i,rfl⟩, rfl⟩
    have e : a = 5 := ha
    change a * z i ∈ Ideal.span (Set.range z) ^ 5
    rw [e, five_step (z i) (h i)]
    exact Ideal.mul_mem_right _ _
      (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) 5)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, pow_one, ← mul_assoc, show 1+k+4 = 5+k by omega, pow_add]
  exact Ideal.mul_le.mpr fun _ h₁ _ h₂ => Ideal.mul_mem_mul (step h₁) h₂

theorem upper (z : Fin r → R) (h : ∀ i, (1+z i)^5 = 1) (hn : 4*r < n+4) :
    Ideal.span (Set.range z) ^ (n+4) ≤
      Ideal.span {(5:R)} * Ideal.span (Set.range z) ^ n := by
  rw [generator_powers, Ideal.span_le]
  intro x hx
  change x ∈ Ideal.span {(5:R)} * Ideal.span (Set.range z) ^ n
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.mp hx
  choose g hg using hf
  obtain ⟨j,hj⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := g) (n := 4)
      (by simp only [Fintype.card_fin]; omega)
  obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq (n := 5) hj
  let t := (Finset.univ : Finset (Fin (n+4))) \ s
  have card : t.card + 1 = n := by
    unfold t
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ,
        Fintype.card_fin, hc]
    have hsize := Finset.card_le_card (Finset.subset_univ s)
    rw [hc, Finset.card_univ, Fintype.card_fin] at hsize
    omega
  have prod : ∏ i ∈ s, f i = z j ^ 5 := by
    calc
      _ = ∏ _i ∈ s, z j := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [← hg i, (Finset.mem_filter.mp (hs hi)).2]
      _ = _ := by rw [Finset.prod_const, hc]
  rw [← Finset.prod_sdiff (Finset.subset_univ s), prod, fifth (z j) (h j),
      mul_left_comm, Ideal.mem_span_singleton_mul]
  refine ⟨_, ?_, rfl⟩
  have poweq : Ideal.span (Set.range z) ^ n = Ideal.span (Set.range z) ^ t.card * Ideal.span (Set.range z) := by
    rw [← pow_succ, card]
  rw [poweq]
  exact Ideal.mul_mem_mul
      (product_mem (Ideal.span (Set.range z)) f 
        (fun i => Ideal.subset_span (show f i ∈ Set.range z from ⟨g i,hg i⟩)) t)
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self j)))

theorem scaling (z : Fin r → R) (h : ∀ i, (1+z i)^5 = 1)
    (hn : 1 ≤ n) (hr : 4*r < n+4) :
    Ideal.span (Set.range z) ^ (n+4) =
      Ideal.span {(5:R)} * Ideal.span (Set.range z) ^ n :=
  le_antisymm (upper z h hr) (lower z h hn)

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Every submodule recurrence C(d+1) = I C(d), starting at d = 1,
scales by exactly 5 every four steps once d ≥ 2 and d + 3 > 4 r. -/
theorem relative_scaling (z : Fin r → R) (h : ∀ i, (1+z i)^5 = 1)
    (C : ℕ → Submodule R M)
    (hC : ∀ d, 1 ≤ d → C (d+1) = Ideal.span (Set.range z) • C d)
    {d : ℕ} (hd : 2 ≤ d) (hr : 4*r < d+3) (k : ℕ) :
    C (d+4*k) = (5:R)^k • C d := by
  have formula (m : ℕ) : C (m+1) = Ideal.span (Set.range z) ^ m • C 1 := by
    induction m with
    | zero => rw [pow_zero, one_smul]
    | succ m ih => rw [hC (m+1) (by omega), ih, pow_succ', mul_smul]
  have step (i : ℕ) (hi : d ≤ i) : C (i+4) = (5:R) • C i := by
    obtain ⟨m, hm⟩ : ∃ m, i = m + 1 := ⟨i-1, by omega⟩
    rw [show i+4 = (m+4)+1 by omega, hm, formula, formula m,
        scaling z h (by omega) (by omega), mul_smul, Submodule.ideal_span_singleton_smul]
  induction k with
  | zero => rw [Nat.mul_zero, Nat.add_zero, pow_zero, one_smul]
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, step _ (by omega), ih, pow_succ', mul_smul]

#print axioms scaling
#print axioms relative_scaling
end Burnside.Scaling
