-- burnside-5/Burnside5/Core/BalancedExamples.lean
import Burnside5.Pentagon.Sharp
import Burnside5.Core.BalancedRows

namespace Burnside5.Burnside.BalancedRows
open Pentagon.Period.Sharp

/-- All four nonzero slopes are distinct even when restricted to
finite groups of exponent five. -/
theorem separates (k : Fin 5) (nz : k.val ≠ 0) :
    ∃ (G : Type) (_ : Group G), Five G ∧ Finite G ∧
      ∃ a t : G, ∀ j : Fin 5, j.val ≠ 0 →
        (Commute (a*t^j.val) (t^j.val*a) ↔ j = k) := by
  let a := (X^k.val)⁻¹ * D
  have one : Commute (a*X^k.val) (X^k.val*a) := by
    apply (centralizer_iff exp5 a X k.val (by rwa [Nat.mod_eq_of_lt k.isLt])).mpr
    have e : cm a X = cm D X := by unfold a cm cj; group
    rw [e, show X^k.val*a = D by unfold a;group]
    change cm D X * D = D * cm D X
    decide +kernel
  refine ⟨Model,inferInstance,exp5,inferInstance,a,X,fun j hj => ⟨fun p => ?_,fun e => by subst j; exact one⟩⟩
  by_contra ne
  have diff : j.val%5 ≠ k.val%5 := by
    rw [Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt k.isLt]
    exact fun e => ne (Fin.ext e)
  have h := (two_slopes exp5 a X j.val k.val (by rwa [Nat.mod_eq_of_lt j.isLt])
    (by rwa [Nat.mod_eq_of_lt k.isLt]) diff p one).1
  rw [show cm a X = cm D X by unfold a cm cj; group] at h
  exact (by decide +kernel : cm D X * X ≠ X * cm D X) h.eq

end Burnside5.Burnside.BalancedRows
