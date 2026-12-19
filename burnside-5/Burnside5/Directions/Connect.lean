-- Burnside5/Directions/Connect.lean
import Burnside5.Directions.SweepProof
import Burnside5.Directions.EllBridge
import Burnside5.Directions.Target
import Burnside5.Directions.Witness

namespace Burnside.FiniteTest
open Burnside.Positive Magnus

def coeff (z u : W) : Lanes.K := (ρ (word u)).cf z

theorem coeff_law : Sweep.Law coeff where
  unit u := rho_nil (K := Positive.K) (d := 12) (word u)
  empty a w := by simp [coeff,word,E]
  next a w b u h := by
    have e : word (b::u) = FreeGroup.of b * word u := by simp [word]
    unfold coeff
    rw [e]
    exact letter_step b a (word u) w h

theorem exact_entry (u w : W) :
    Sweep.logCoeff coeff (Sweep.powerWord u) w = (SignedLog.ell ρ (word u)).cf w := by
  let l := Sweep.powerWord u
  have p : word l = word u ^ 5 := repeat_word u 5
  have q : word (l ++ l) = word u ^ 10 := by
    rw [show word (l ++ l) = word l * word l by simp [word],p,← pow_add]
  rw [ell_equation]
  change (2:K) * ((ρ (word l)).cf w + (ρ (word (l++l))).cf w) + (ρ (word [])).cf w = _
  rw [p,q]
  simp [word]

theorem exact_value (u : W) (p : Sweep.Weights) :
    Sweep.dot (Sweep.logCoeff coeff (Sweep.powerWord u)) p =
      value p (SignedLog.ell ρ (word u)) := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨w,k⟩ := a
    rw [Sweep.dot,exact_entry,ih]
    rfl

theorem pass_of_check (T : Sweep.Tree) (P : Sweep.Planes) (ok : Sweep.check T P = true) :
    passed P (Sweep.entries T []) := by
  intro u hu a
  exact (exact_value u (Sweep.entries T [])).symm.trans
    (Sweep.sound coeff_law T P ok u hu a)

def weights (a : Fin 3) : Weights := Sweep.entries (Witness.tree a) []

end Burnside.FiniteTest
#print axioms Burnside.FiniteTest.pass_of_check
