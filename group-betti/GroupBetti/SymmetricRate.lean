-- group-betti/GroupBetti/SymmetricRate.lean
import GroupBetti.DictionaryEstimates
import GroupBetti.LpGlobal
import GroupBetti.OrderUp
import GroupBetti.OrderAlmostSure

/-! # Symmetric laws and deletion of exact returns before taking a quotient -/
noncomputable section
namespace GroupBetti.MW
open Burnside Finset Overlap FC Real Filter
open scoped ENNReal lp Classical
variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {X : Ω → G}

theorem reduced_two_iff :
    Nontrivial (ReducedH1 (regular G)) ↔ Nontrivial (ReducedLp G 2) := by
  rfl

namespace Order

theorem SymmetricStep.projected (hs : SymmetricStep μ X) :
    SymmetricStep μ (proj G ∘ X) := by
  intro f
  simpa only [Function.comp_apply,map_inv] using hs (f ∘ proj G)

theorem SymmetricStep.return_pos (hs : SymmetricStep μ X) :
    0 < returnMass μ X 2 := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < μ.w i := by
    by_contra! h
    have hu := sum_nonpos (s := univ) (fun i _ => h i)
    rw [μ.total] at hu
    norm_num at hu
  obtain ⟨j,hj,hij⟩ : ∃ j, 0 < μ.w j ∧ X j = (X i)⁻¹ := by
    have h := hs (fun g => if g = X i then 1 else 0)
    unfold Visible.expect at h
    have hh : 0 < ∑ j, μ.w j * (if X j = X i then 1 else 0) := by
      exact sum_pos' (fun j _ => mul_nonneg (μ.pos j) (by split <;> norm_num))
        ⟨i,mem_univ _,by simpa⟩
    rw [h] at hh
    by_contra! h'
    refine hh.not_ge (sum_nonpos fun j _ => ?_)
    dsimp only
    split
    · next he =>
      have he' : X j = (X i)⁻¹ := by rw [← he,inv_inv]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt fun hj => h' j hj he') (by norm_num)
    simp
  have hw := word_atom μ X [i,j] (by simp [hi,hj])
  simpa [returnMass,hij] using hw

theorem project_delete (μ : Law Ω) (X : Ω → G) (d : ℕ) (hm : returnMass μ X d < 1) :
    Deleted μ (proj G ∘ X) (retained μ X d hm) (proj G ∘ endpt X d) d (returnMass μ X d) := by
  intro f
  simpa only [avg,endpt,Function.comp_def,map_walk,map_one] using
    retained_law μ X d hm (f ∘ proj G)

open MeasureTheory

def Improved (μ : Law Ω) (X : Ω → G) (q a : ℝ) :=
  let q' := (q^2-a)/(1-a)
  let α := (1-a)*log (1/q')/4
  0 < q ∧ q < 1 ∧ 0 < a ∧ a < 1 ∧ 0 < q' ∧ q' < 1 ∧
  log (1/q)/2 < α ∧
  (∀ v, 0 < v → v < α → FastOrder μ (proj G ∘ X) v ∧ FastOrder μ X v) ∧
  ∀ {T : Type*} (P : OuterMeasure T) (W : ℕ → T → G), Marginals μ X P W →
    ∀ᵐ x ∂P, ENNReal.ofReal α ≤ liminf (fun n => orderExponent n (W n x)) atTop

variable [DecidableEq G]

theorem improved_rate (h : HasClass G) (hg : Generates μ X)
    {Ξ : Type*} [Fintype Ξ] {ν : Law Ξ} {Y : Ξ → Q G} {a : ℝ}
    (hd : Deleted μ (proj G ∘ X) ν Y 2 a) (ha : 0 < a) (hu : a < 1) :
    Improved μ X (kappa μ (proj G ∘ X)) a := by
  let Z := proj G ∘ X
  obtain ⟨hl,hk,_⟩ := hilbert h hg
  have ht : 0 < log (1/kappa μ Z) := by
    rw [one_div,log_inv]
    exact neg_pos.mpr (log_neg hl hk)
  have : Nontrivial (Q G) := nontrivial_of_gap ht
  have he := hd.identity (by decide) ha.le hu
  obtain ⟨hk',hs⟩ := hd.strict (by decide) ha hu hk
  have he' : (kappa μ Z ^ 2 - a) / (1 - a) = kappa ν Y := by
    unfold Z
    rw [he,add_sub_cancel_left,mul_div_cancel_left₀ _ (by linarith)]
  norm_num only [Nat.cast_ofNat] at hs
  have hg' := (hg.gaps h).1
  have h2 := (hasLpClass_iff (G:=G) (p:=2) (by norm_num)).mpr (reduced_two_iff.mp h.reduced)
  have hfast : ∀ v, 0 < v → v < (1-a)*log (1/kappa ν Y)/4 →
      FastOrder μ Z v ∧ FastOrder μ X v := by
    intro v hv hv'
    apply refined_period h2 (by norm_num) hg hg' hd (by decide) ha.le hu hv
    norm_num at hv' ⊢
    linarith
  unfold Improved
  dsimp only
  rw [show (kappa μ (proj G ∘ X) ^ 2 - a) / (1 - a) = kappa ν Y from he']
  refine ⟨hl,hk,ha,hu,kappa_pos _ _,hk',by linarith,hfast,?_⟩
  intro T P W hw
  apply ae_threshold _ (fun v hv hv' => (hfast v hv hv').2) hw
  change 0 < log (1/kappa μ (proj G ∘ X)) at ht
  linarith

/-- Both choices of the two-step return mass. The second uses exactly
the returns upstairs and the conjugation norm outside the FC centre. -/
theorem symmetric_both (h : Nontrivial (ReducedH1 (regular G))) (hg : Generates μ X)
    (hs : SymmetricStep μ X) :
    Improved μ X ‖operator μ (proj G ∘ X)‖ (returnMass μ (proj G ∘ X) 2) ∧
    Improved μ X ‖operatorUp μ X‖ (returnMass μ X 2) := by
  have hc := class_of_reduced h
  obtain ⟨hl,hk,_⟩ := hilbert hc hg
  have : Nontrivial (Q G) := nontrivial_of_gap (μ:=μ) (Y:=proj G ∘ X)
    (by rw [one_div,log_inv]; exact neg_pos.mpr (log_neg hl hk))
  have hm := return_lt (μ:=μ) (X:=proj G ∘ X) (by decide : 0 < 2) hk
  have hu : returnMass μ X 2 < 1 := by
    refine lt_of_le_of_lt ((μ.iid (Fin 2)).mono ?_) hm
    intro ω hω
    have hh : endpt (proj G ∘ X) 2 ω = proj G (endpt X 2 ω) := (map_walk (proj G) X ω 2).symm
    rw [hh,hω,map_one]
  have h₂ := (hasLpClass_iff (G:=G) (p:=2) (by norm_num)).mpr (reduced_two_iff.mp h)
  have hf := (h₂.stabilization (by norm_num)).1
  rw [← norm_down_eq_up μ X hf,← kappa_operator hs.projected hk]
  exact ⟨improved_rate hc hg (retained_law μ _ 2 hm) hs.projected.return_pos hm,
    improved_rate hc hg (project_delete μ X 2 hu) hs.return_pos hu⟩

end Order
end GroupBetti.MW
