-- group-betti/GroupBetti/RDMetrics.lean
import GroupBetti.RandomBalls
import GroupBetti.RDBase

/-! # Rapid decay and polynomial risk in a common length

We allow the target RD inequality to use *any* length. A rescaling
makes every step short, and taking a maximum only shrinks the balls
in the word avoidance estimates.
-/
noncomputable section
namespace GroupBetti.MW
open Filter Finset Overlap
open scoped ENNReal Classical Topology

variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω}
    {step : Ω → G} {len L : G → ℕ} {θ C s : ℝ} {B : ℕ}

theorem Balls.positive (h : Balls len B) (hl : Length len) : 1 ≤ B := by
  obtain ⟨A,hA,hB⟩ := h 0
  have hh : 1 ≤ A.card := Finset.card_pos.mpr ⟨1,(hA 1).mpr hl.one.le⟩
  simpa using hh.trans hB

omit [Group G] in
theorem Balls.shrink (h : Balls len B) (he : ∀ g, len g ≤ L g) : Balls L B := by
  intro T
  obtain ⟨A,hA,hB⟩ := h T
  refine ⟨A.filter (fun g => L g ≤ T),fun g => ?_, (card_filter_le _ _).trans hB⟩
  rw [mem_filter,hA]
  exact ⟨And.right,fun hg => ⟨(he g).trans hg,hg⟩⟩

theorem PolynomialRisk.shrink (h : PolynomialRisk μ step len θ) (he : ∀ g, len g ≤ L g) :
    PolynomialRisk μ step L θ := by
  obtain ⟨c,r,d,hc,hr,h⟩ := h
  refine ⟨c,r,d,hc,hr,?_⟩
  filter_upwards [h] with n hn
  exact fun k m t A ha => hn k m t A (fun x hx => (he x).trans (ha x hx))

theorem Length.supLen (h : Length len) (h' : Length L) : Length (fun g => max (len g) (L g)) := by
  refine ⟨by simp [h.one,h'.one],fun g => by simp [h.inv,h'.inv],fun g k => ?_⟩
  exact max_le ((h.mul _ _).trans (Nat.add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((h'.mul _ _).trans (Nat.add_le_add (le_max_right _ _) (le_max_right _ _)))

theorem RD.normalize (hl : Length L) (h : RD.RapidDecay L C s) (hC : 0 < C) (hs : 0 ≤ s)
    (step : Ω → G) :
    ∃ (len : G → ℕ) (D : ℝ), Length len ∧ (∀ i, len (step i) ≤ 1) ∧
      0 < D ∧ RD.RapidDecay len D s := by
  let m := (univ.sup (fun i => L (step i))) + 1
  have hm : 1 ≤ m := Nat.succ_pos _
  have hx (g : G) : ∃ n : ℕ, L g ≤ m*n := ⟨L g, Nat.le_mul_of_pos_left _ hm⟩
  let len (g : G) := Nat.find (hx g)
  have he (g : G) : L g ≤ m*len g := Nat.find_spec (hx g)
  have hc (g : G) {n : ℕ} (h : L g ≤ m*n) : len g ≤ n := Nat.find_min' (hx g) h
  refine ⟨len,C * (m:ℝ)^s,⟨?_,?_,?_⟩,?_,by positivity,?_⟩
  · exact Nat.eq_zero_of_le_zero (hc 1 (by simp [hl.one]))
  · intro g
    apply le_antisymm
    · exact hc _ (by rw [hl.inv]; exact he _)
    · apply hc; rw [← hl.inv g]; exact he _
  · intro a b
    apply hc
    rw [Nat.mul_add]
    exact (hl.mul _ _).trans (Nat.add_le_add (he _) (he _))
  · intro i
    apply hc
    rw [mul_one]
    exact (Finset.le_sup (f:=fun i => L (step i)) (mem_univ i)).trans (Nat.le_succ _)
  · intro r T f hf
    apply (h (m*r) T f (fun g hg => (he g).trans (Nat.mul_le_mul_left m (hf g hg)))).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.rpow_le_rpow (by positivity) _ hs
    push_cast
    rw [mul_add,mul_one]
    exact add_le_add_left (by exact_mod_cast hm : (1:ℝ) ≤ m) _

end GroupBetti.MW
