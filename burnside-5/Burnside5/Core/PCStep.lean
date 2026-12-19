-- Burnside5/Core/PCStep.lean
import Burnside5.Core.Twist
import Burnside5.Core.Gauss
import Burnside5.Core.PCLifts

namespace Burnside5

namespace Burnside.PC

def relations : List (W × W) :=
  (TC.Decoder.words ((include_str "../../data/central.txt")).toUTF8 0).1.toList.map
    (witness parents 2500000)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem col_zero : ∀ i : Fin 35, entry i.val 0 = [] := by decide +kernel

theorem sufficient (ok : fullRank relations = true) : LiftTest := by
  intro G _ five g extra central par
  let e := discrepancy g
  have c : Correct g e := ⟨five, discrepancy_central central, discrepancy_eq extra.2⟩
  have valid : ∀ r ∈ relations, value e r.1 = value e r.2 := by
    intro r hr
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
    exact c.row par _ w
  intro a b h
  by_cases u : a ≤ 34
  · by_cases hb : b = 0
    · subst b
      rw [extra.1, col_zero ⟨a,by omega⟩]
      simp [value,Burnside.cm,Burnside.cj]
    · have h' := fullRank_sound five c.central (discrepancy_zero g) valid ok a b
          (Nat.pos_of_ne_zero hb) h u
      rw [c.rel a b h,key,ite_eq_left u,h',mul_one]
  · rw [c.rel a b h,key,ite_eq_right u,show e 0 = 1 from discrepancy_zero g,mul_one]

theorem rank_test : fullRank relations = true := by native_decide

/-- All 561 commutator relations lift across a central extension. -/
theorem step : Step := step_of_liftTest (sufficient rank_test)

theorem omega_mem : Words.omega Free.x Free.y ∈ Residual.K Free.B :=
  in_residual_of_step step

end Burnside.PC

end Burnside5
