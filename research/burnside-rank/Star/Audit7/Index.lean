-- codex-2f29
import Audit7.Slots

namespace Wheel125.Slots
open BurnsideFrontier Subgroup Wheel125.DirectStar Wheel125.Polygon

def covered (p : B ⧸ H) : Prop := ∃ i : ℕ, ∃ z ∈ orbit b, y^i • z = p

theorem all_shifts (n : ℕ) : keeps (turn x (y^n)) := by
  obtain ⟨i,j,k,l,m⟩ := shifts
  rw [← redpow y n]
  generalize red n = u
  obtain ⟨u,h⟩ := u
  change keeps (turn x (y^u))
  interval_cases u
  · simpa only [turn,pow_zero,inv_one,one_mul,mul_one] using i
  · rw [pow_one];exact j
  · exact k
  · exact l
  · rw [show y^4=y⁻¹ by
      apply eq_inv_of_mul_eq_one_left;rw [← pow_succ];exact burnside25_exponent_five _]
    exact m

theorem extend {z : B} (hz : z ∈ ({x,y} : Set B)) {p : B ⧸ H}
    (i : covered p) : covered (z • p) := by
  obtain ⟨n,a,k,rfl⟩ := i
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · refine ⟨n,_,all_shifts n a k,?_⟩
    rw [← mul_smul,← mul_smul,turn,mul_assoc _ x,mul_inv_cancel_left]
  · exact ⟨n+1,a,k,by rw [pow_succ',mul_smul]⟩

theorem full (z : B) : covered (mk z) := by
  have i : z ∈ closure ({x,y} : Set B) := by
    rw [burnside25_closure_ab]; exact mem_top _
  induction i using closure_induction_left with
  | one =>
    refine ⟨0,mk 1,⟨0,?_⟩,?_⟩
    · simp
    · simp
  | mul_left g hg w _ ih => exact extend hg ih
  | inv_mul_cancel g hg w _ ih =>
    have f := extend hg (extend hg (extend hg (extend hg ih)))
    have e : g⁻¹ = g * (g * (g * g)) := by
      symm;apply eq_inv_of_mul_eq_one_left
      simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using burnside25_exponent_five g
    rw [e]
    change covered ((g * (g * (g * g))) • mk w)
    simpa only [mul_smul] using f

def baseWord (ij : Fin 5 × Fin 5) : B := y^ij.1.val * b^ij.2.val
def point (ij : Fin 5 × Fin 5) := mk (baseWord ij)
theorem onto : Function.Surjective point := by
  intro u
  obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨i,_,⟨j,rfl⟩,h⟩ := full z
  refine ⟨(red i,red j),?_⟩
  change mk (y^(red i).val * b^(red j).val) = mk z
  rw [redpow,redpow]
  exact h

theorem upper : H.index ≤ 25 := by
  rw [index_eq_card]
  simpa only [Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_surjective point onto

#print axioms upper
end Wheel125.Slots
