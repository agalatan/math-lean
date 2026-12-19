-- burnside-5/Burnside5/Transport/WCheck.lean
import Burnside5.Transport.Detector

namespace Burnside.Transport

open Subgroup
variable {G : Type} [Group G]

/-- The nineteen-letter word aabaabbaBaabbabbABA. -/
def W (a b : G) : G := a*a*b*a*a*b*b*a*b⁻¹*a*a*b*b*a*b*b*a⁻¹*b⁻¹*a⁻¹

namespace Direct

def evaluate (u : PC.W) : List ℕ → PC.W
 | [] => u
 | i :: t => evaluate (PC.pcMul u [i]) t

theorem evaluate_ok {g : ℕ → G} (h : Five G) (m : PC.Matches g PC.entry)
    (u v : PC.W) : PC.value g (evaluate u v) = PC.value g u * PC.value g v := by
  induction v generalizing u with
  | nil => simp [evaluate,PC.value]
  | cons i t ih =>
    rw [evaluate,ih,PC.pcMul_ok h m,PC.vcons g i t]
    simp only [PC.vcons, show PC.value g [] = 1 by rfl, mul_one, mul_assoc]

def enc : ℕ → PC.W
  | 1 => [1]
  | 2 => [2]
  | 3 => [1,1,1,1]
  | _ => [2,2,2,2]

def decode (g : ℕ → G) : ℕ → G
  | 1 => g 1
  | 2 => g 2
  | 3 => (g 1)⁻¹
  | _ => (g 2)⁻¹

theorem decode_ok (h : Five G) (g : ℕ → G) (v : List ℕ) :
    PC.value g (v.flatMap enc) = (v.map (decode g)).prod := by
  have inv4 (i : ℕ) : PC.value g [i,i,i,i] = (g i)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa only [PC.value, List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      pow_succ,pow_zero,one_mul,mul_assoc] using h (g i)
  have he (i : ℕ) : PC.value g (enc i) = decode g i := by
    match i with
    | 1 => simp [enc,decode,PC.value]
    | 2 => simp [enc,decode,PC.value]
    | 3 => exact inv4 1
    | 0 => exact inv4 2
    | n+4 => exact inv4 2
  induction v with
  | nil => rfl
  | cons i t ih => rw [List.flatMap_cons,PC.vcat,he,ih,List.map_cons,List.prod_cons]

def target : List ℕ := [4,1,2,3,4,3,2,1,4,1,2,1,1,4,3,2,1,4,1,2,3,4,3,2,2,1,4,4,1,2,1,4,3,2,3,4,1,2,3,3,4,3,2,3,4,1,2,1,4,3,2,2,1,4,1,2,1,4,3,3,2,3,4,3,3,2,3,3,4,1,2,3,4,3,3,2,3,3,4,3,2,3,3,4]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem expansion (g : ℕ → G) :
    (target.map (decode g)).prod =
      cj (prev (g 1) (g 2)) (short (g 1) (g 2)) *
      (W (prev (g 1) (g 2)) (g 1))⁻¹ := by
  have e : (target.map (decode g)).prod =
      List.prod [(g 2)⁻¹,g 1,g 2,(g 1)⁻¹,(g 2)⁻¹,(g 1)⁻¹,g 2,g 1,(g 2)⁻¹,g 1,g 2,g 1,g 1,(g 2)⁻¹,(g 1)⁻¹,g 2,g 1,(g 2)⁻¹,g 1,g 2,(g 1)⁻¹,(g 2)⁻¹,(g 1)⁻¹,g 2,g 2,g 1,(g 2)⁻¹,(g 2)⁻¹,g 1,g 2,g 1,(g 2)⁻¹,(g 1)⁻¹,g 2,(g 1)⁻¹,(g 2)⁻¹,g 1,g 2,(g 1)⁻¹,(g 1)⁻¹,(g 2)⁻¹,(g 1)⁻¹,g 2,(g 1)⁻¹,(g 2)⁻¹,g 1,g 2,g 1,(g 2)⁻¹,(g 1)⁻¹,g 2,g 2,g 1,(g 2)⁻¹,g 1,g 2,g 1,(g 2)⁻¹,(g 1)⁻¹,(g 1)⁻¹,g 2,(g 1)⁻¹,(g 2)⁻¹,(g 1)⁻¹,(g 1)⁻¹,g 2,(g 1)⁻¹,(g 1)⁻¹,(g 2)⁻¹,g 1,g 2,(g 1)⁻¹,(g 2)⁻¹,(g 1)⁻¹,(g 1)⁻¹,g 2,(g 1)⁻¹,(g 1)⁻¹,(g 2)⁻¹,(g 1)⁻¹,g 2,(g 1)⁻¹,(g 1)⁻¹,(g 2)⁻¹] := by rfl
  rw [e]
  simp only [List.prod_cons,List.prod_nil,prev,short,W,cj]
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left,
    mul_one]

set_option maxRecDepth 65536 in
theorem pc_identity : evaluate [] (target.flatMap enc) = [] := by native_decide

end Direct
open Direct

theorem finite_W [Finite G] (h : Five G) (x y : G) :
    cj (prev x y) (short x y) = W (prev x y) x := by
  obtain ⟨g,rfl,rfl,_,_,m⟩ := PC.Good.of_finite PC.step G h x y
  have e := congrArg (PC.value g) pc_identity
  rw [evaluate_ok h m,decode_ok h,expansion,show PC.value g [] = 1 by rfl,one_mul] at e
  exact mul_inv_eq_one.mp e

theorem W_mem (x y : G) : W (prev x y) x ∈ L x y := by
  have h₁ : x ∈ L x y := subset_closure (by simp)
  have h₂ : prev x y ∈ L x y := subset_closure (by simp)
  unfold W
  repeat' first | exact h₁ | exact h₂ | apply (L x y).inv_mem | apply (L x y).mul_mem

theorem free_W : Finite Free.B ↔
    cj (prev Free.x Free.y) (short Free.x Free.y) = W (prev Free.x Free.y) Free.x := by
  constructor
  · intro h
    exact finite_W Free.five _ _
  · intro h
    exact free_short.mpr (h.symm ▸ W_mem _ _)

end Burnside.Transport

#print axioms Burnside.Transport.free_W
