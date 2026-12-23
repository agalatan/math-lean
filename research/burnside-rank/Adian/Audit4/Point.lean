import Audit4.Actions
import Audit2.Charges

/-! The 3,125-state walk projects to the action of the ordinary group. -/

namespace Wheel125.Cubic
open BurnsideFrontier Wheel125.Polynomial

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

theorem highMod (p : ℕ) (c : Bool) : high (p%3125) c = high p c := by
  have hr : p % 3125 % 125 = p % 125 := by omega
  have hs : p % 3125 % 625 = p % 625 := by omega
  unfold high
  rw [hr,hs]
  omega

private def chart (p : ℕ) (l : K) : Point :=
  ⟨↑(p/25),↑(p%25/5),↑(p%5),l⟩

def pointOf (p : ℕ) := chart (p%125) ↑(p/625)

private theorem pointMod (p : ℕ) : pointOf (p%3125) = pointOf p := by
  unfold pointOf
  rw [show p % 3125 % 125 = p % 125 by omega,
      show p % 3125 / 625 = p / 625 % 5 by omega, ZMod.natCast_mod]

private theorem pointStep (p : ℕ) (c : Bool) :
    pointOf (high p c) = step ⟨1,0,3,0⟩ c (pointOf p) := by
  have h : ∀ i : Fin 125, ∀ b : Bool,
      chart (net.move i.val b) ↑(if b then 1+3*(i.val/25)^3 else 0 : ℕ) =
        step ⟨1,0,3,0⟩ b (chart i.val 0) := by decide +kernel
  have he := h ⟨p%125,by omega⟩ c
  have hl := lowBound (p%625) c
  have hb : ∀ i : Fin 125, ∀ b : Bool, net.move i.val b < 125 := by decide +kernel
  have hu : net.move (p%125) c < 125 := hb ⟨p%125,by omega⟩ c
  have hm : high p c % 125 = net.move (p%125) c := by
    unfold high low Network.step
    rw [show p % 625 % 125 = p % 125 by omega]
    omega
  have hd : high p c / 625 = (p/625+(if c then 1+3*(p%125/25)^3 else 0))%5 := by
    unfold high
    omega
  unfold pointOf
  rw [hm,hd,ZMod.natCast_mod,Nat.cast_add]
  have hs : ∀ z x, shift z (step ⟨1,0,3,0⟩ c x) = step ⟨1,0,3,0⟩ c (shift z x) := by
    intro z x
    cases c <;> cases x <;> simp [step,shift,add_assoc]
  have e := congrArg (shift (↑(p/625))) he
  rw [hs] at e
  simpa only [shift,chart,add_zero] using e

theorem pointWalk (p : ℕ) (l : W) :
    pointOf (walk high p l) = travel ⟨1,0,3,0⟩ (pointOf p) l := by
  induction l generalizing p with
  | nil => rfl
  | cons c l ih => rw [walk_cons,ih,pointStep,travel]

/-- Every lifted edge fixes the zero point of the ordinary polynomial action. -/
theorem edgeFixes (R : ℕ → W) (hR : ∀ p, walk high 0 (R p) = p % 3125) (n : ℕ) :
    act ⟨1,0,3,0⟩ (edge b25A b25B high R n) (base 0) = base 0 := by
  have h (p : ℕ) : act ⟨1,0,3,0⟩ (eval b25A b25B (R p)) (base 0) = pointOf p := by
    change act _ _ (pointOf 0) = _
    rw [travelCorrect, ← pointWalk, hR, pointMod]
  have hl : (if n % 2 = 0 then b25A else b25B) =
      (if decide (n % 2 = 1) then b25B else b25A) := by
    rcases Nat.mod_two_eq_zero_or_one n with e|e <;> simp [e]
  rw [edge,hl,actMul,actMul,h,actLetter,← pointStep,← h,← actMul,mul_inv_cancel,actOne]

#print axioms edgeFixes
end Wheel125.Cubic
