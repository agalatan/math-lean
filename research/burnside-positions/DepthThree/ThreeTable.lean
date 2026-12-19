-- codex-2f29. An explicit check for the inverse marking.
import InnerDepth
import InnerCentral
import Burnside5.Core.EngelCriterion

namespace Burnside5.Burnside.InnerMatches
open Subgroup
variable {G : Type*} [Group G]

private def w4 : PC.W := PC.entry 6 1
private def w5 : PC.W := [23,23,29,29,29,29,32,32]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16384 in
private theorem products :
    PC.entry 2 1 = [3] ∧ PC.entry 3 1 = [4] ∧ PC.entry 4 1 = [6] ∧
    PC.pcMul w4 [1] = 1 :: PC.pcMul w4 w5 ∧
    PC.pcMul w5 [1] = 1 :: w5 ∧
    PC.pcMul w5 [6] = 6 :: w5 ∧
    PC.pcMul w5 w4 = PC.pcMul w4 w5 := by decide +kernel


theorem tower_commutes {g : ℕ → G} (h : Five G) (m : PC.Matches g PC.entry) :
    let a := g 1
    let b := g 2
    let z := Engel.seq b a 5
    Commute z a ∧ Commute z (Engel.seq b a 3) ∧ Commute z (Engel.seq b a 4) := by
  obtain ⟨a,b,c,d,e,f,k⟩ := products
  have one (i) : PC.value g [i] = g i := by simp [PC.value]
  have s1 := m 2 1 (by decide)
  have s2 := m 3 1 (by decide)
  have s3 := m 4 1 (by decide)
  rw [a,one] at s1
  rw [b,one] at s2
  rw [c,one] at s3
  have s4 : cm (g 6) (g 1) = PC.value g w4 := m 6 1 (by decide)
  have s5 : cm (PC.value g w4) (g 1) = PC.value g w5 := by
    have he := congrArg (PC.value g) d
    rw [PC.vcons,PC.pcMul_ok h m,PC.pcMul_ok h m,one] at he
    unfold cm cj
    rw [mul_assoc (g 1)⁻¹,he]
    group
  have single (i) (eq : PC.pcMul w5 [i] = i :: w5) : Commute (PC.value g w5) (g i) := by
    have he := congrArg (PC.value g) eq
    rw [PC.vcons,PC.pcMul_ok h m,one] at he
    exact he
  have he := congrArg (PC.value g) k
  rw [PC.pcMul_ok h m,PC.pcMul_ok h m] at he
  simp only [Engel.seq,s1,s2,s3,s4,s5]
  exact ⟨single _ e,single _ f,he⟩

/-- The extra factor x disappears when used as a left prefix in the next conjugator. -/
theorem mark_seq (x y : G) (i : ℕ) :
    mark x y (i+1) = x * cj (Engel.seq y x⁻¹ (i+1)) (x^(i+1)) := by
  induction i with
  | zero =>
    simp only [mark,Engel.seq,cm,cj]
    group
  | succ i ih =>
    rw [mark,ih,pow_succ x (i+1)]
    conv => rhs; rw [Engel.seq]
    generalize Engel.seq y x⁻¹ (i+1) = z
    unfold cm cj
    group

theorem depth_three_of_commute (x y : G) (j : ℕ)
    (hx : Commute (Engel.seq y x⁻¹ 5) x⁻¹)
    (ht : Commute (Engel.seq y x⁻¹ 5) (Engel.seq y x⁻¹ 3))
    (hf : Commute (Engel.seq y x⁻¹ 5) (Engel.seq y x⁻¹ 4)) :
    inner x (mark x y 3) j = 1 := by
  let z := Engel.seq y x⁻¹ 5
  have h : Commute z x := by simpa only [inv_inv] using hx.inv_right
  have p (i : ℕ) (u : Commute z (Engel.seq y x⁻¹ (i+1))) :
      Commute z (mark x y (i+1)) := by
    rw [mark_seq]
    have hi := h.pow_right (i+1)
    exact h.mul_right ((hi.inv_right.mul_right u).mul_right hi)
  have eq : cm x (mark x y 4) = z := by
    change x⁻¹ * mark x y (4+1) = z
    rw [mark_seq,inv_mul_cancel_left]
    change (x^5)⁻¹ * z * x^5 = z
    rw [(h.pow_right 5).inv_right.eq.symm]
    group
  have square : cm x ((cj x (mark x y 3))^2) = z^2 := by
    change cm x ((mark x y 4)^2) = z^2
    have e (b : G) : cm x (b^2) = cm x b * cj (cm x b) b := by
      rw [pow_two]
      unfold cm cj
      group
    rw [e,eq,cj,(p 3 hf).inv_right.eq.symm]
    rw [pow_two,mul_assoc z (mark x y (3+1))⁻¹,inv_mul_cancel,mul_one]
  rw [inner,square,Triangle.cm_one_iff]
  exact ((((h.pow_right j).mul_right (p 2 ht)).pow_right 2).inv_right.mul_right h).pow_left 2

theorem depth_three_table (step : PC.Step) {H : Type} [Group H] [Finite H]
    (five : Five H) (x y : H) (j : ℕ) : inner x (mark x y 3) j = 1 := by
  obtain ⟨g,ex,ey,_,_,m⟩ := PC.Good.of_finite step H five x⁻¹ y
  have e := tower_commutes five m
  rw [ex,ey] at e
  exact depth_three_of_commute x y j e.1 e.2.1 e.2.2

#print axioms tower_commutes
#print axioms mark_seq
#print axioms depth_three_of_commute
#print axioms depth_three_table
end Burnside5.Burnside.InnerMatches
