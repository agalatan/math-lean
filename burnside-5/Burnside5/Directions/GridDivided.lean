-- Burnside5/Directions/GridDivided.lean
import Burnside5.Directions.Divided
import Burnside5.Directions.ChargeAudit

namespace Burnside.Divided
open Burnside.Product

def code (w : W) := w.foldl (fun j x => 2*j + if x then 1 else 0) 1
def lift (a : Dense) : A := fun w => a[code w]?.getD 0

def targetA : A := lift (word ChargeAudit.cutoff target)

theorem targetA_charge : charge targetA % 5 = 1 := by native_decide
theorem code_lt (w : W) :
    code w < 2^(w.length+1) := by
  have E : ∀ j : Nat, List.foldl (fun u x => 2*u + if x then 1 else 0) j w < (j+1)*2^w.length := by
    induction w with
    | nil => simp
    | cons x w ih =>
      intro j
      rw [List.foldl_cons, List.length_cons, Nat.pow_succ]
      specialize ih (2*j + if x then 1 else 0)
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc] at ih
      rw [Nat.add_mul, ← Nat.mul_assoc]
      cases x <;> simp at * <;> omega
  simpa [code, Nat.pow_succ, Nat.mul_comm] using E 1

theorem targetA_low : ∀ i : Fin 32,
    (word ChargeAudit.cutoff target)[i.val]?.getD 0 = 0 := by native_decide

theorem necessary_low (l : List A) (hl : roots l)
    (e : ∀ w : W, w.length ≤ 9 → Divided.product l w = targetA w)
    (w : W) (hw : w.length ≤ 4) :
    5 ∣ (l.map (fun a => log4 a w)).sum := by
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w.length+1 ≤ 5)
  have hc : code w < 32 := Nat.lt_of_lt_of_le (code_lt w) ht
  apply divided_zero l hl w hw
  rw [e w (by omega)]
  exact targetA_low ⟨code w,hc⟩

theorem necessary_charge (l : List A) (hl : roots l)
    (e : ∀ w : W, w.length ≤ 9 → Divided.product l w = targetA w) :
    (l.map (fun a => charge (fifth a))).sum % 5 = 1 :=
  charge_target l hl _ e targetA_charge

def chargeGrid : Bool := Id.run do
  let L := ChargeAudit.lifts
  if L.size != 14 then return false
  for s in ["x", "xy", "xY", "y", "xyy", "xYY"] do
    let rows := ChargeAudit.grid L 0 4 ⟨word ChargeAudit.cutoff s, Array.replicate L.size 0⟩
    if rows.size != 28 then return false
    for R in rows do
      let expected := if s == "y" then ChargeAudit.vertical R.digits else 0
      let a := lift R.root
      if a [] != 0 || charge (fifth a) % 5 != expected % 5 then return false
  return true

theorem checked : chargeGrid = true := by native_decide

end Burnside.Divided
#print axioms Burnside.Divided.necessary_charge
#print axioms Burnside.Divided.checked

#print axioms Burnside.Divided.necessary_low
