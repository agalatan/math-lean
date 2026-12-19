-- burnside-5/Burnside5/Pentagon/SquareWalk.lean
import Burnside5.Pentagon.TwistCycles

namespace Burnside5

/-! The inverse-square product along twenty iterates of T agrees with
the inverse product, including its central part. -/
namespace Pentagon.Period
open Realization Primitive Commuting Function
set_option maxHeartbeats 1500000
variable {G : Type*} [Group G]

def altPair (p : G × G) : G × G := (p.2 * p.1⁻¹ * p.2⁻¹,p.2⁻¹)

theorem alt_T (p : G × G) : altPair (T p) = T (altPair p) := by
  apply Prod.ext <;> simp only [altPair,T,pow_two] <;> group

private theorem alt_change (p : G × G) :
    altPair (changePair p) = changePair (flip p) := by
  apply Prod.ext <;> simp only [altPair,changePair,flip,pow_two] <;> group

theorem alt_invariant (h : Five G) (p : G × G) :
    ev h (rev (altPair p)) z = ev h (rev p) z := by
  have E := congrArg rev (alt_change (rev p))
  rw [rev_ok h,undo h] at E
  have A : act z = z := by
    apply em_inj
    rw [em_act,em_z,← c_five]
    group
  rw [E,← FR2 h,evF,MonoidHom.comp_apply,A,root_invariant h,root_invariant h]

def squareWalk (p : (G × G) × G) : (G × G) × G :=
  (T p.1,p.2 * (p.1.1^2)⁻¹)

private def squareTransfer (p : (G × G) × G) : (G × G) × G :=
  (altPair p.1,p.2 * (p.1.1^2)⁻¹ * p.1.2⁻¹)

private theorem square_transfer (h : Five G) :
    Semiconj (squareTransfer (G:=G)) squareWalk walk := by
  intro p
  apply Prod.ext
  · exact alt_T p.1
  · simp only [squareTransfer,squareWalk,walk,T,altPair,fourth h,inv_inv]
    group

theorem squareWalk20 (h : Five G) (p : G × G) (v : G) :
    squareWalk^[20] (p,v) =
    (byConj ((ev h (rev p) z)^2) p, v * ((ev h (rev p) z)^2)⁻¹) := by
  have S : Semiconj Prod.fst (squareWalk (G:=G)) T := fun _ => rfl
  have first := (S.iterate_right 20 (p,v)).trans (twentieth h p)
  apply Prod.ext
  · exact first
  · have E := (square_transfer h).iterate_right 20 (p,v)
    rw [squareTransfer, squareTransfer, walk20 h, alt_invariant h, first] at E
    have e := congrArg Prod.snd E
    let C := (ev h (rev p) z)^2
    let Q := (C*p.1*C⁻¹)^2
    let U := C*p.2*C⁻¹
    change (squareWalk^[20] (p,v)).2 * Q⁻¹ * U⁻¹ = v * (p.1^2)⁻¹ * p.2⁻¹ * C⁻¹ at e
    change (squareWalk^[20] (p,v)).2 = v*C⁻¹
    calc
      _ = ((squareWalk^[20] (p,v)).2 * Q⁻¹ * U⁻¹) * U * Q := by group
      _ = (v * (p.1^2)⁻¹ * p.2⁻¹ * C⁻¹) * U * Q := by rw [e]
      _ = _ := by unfold Q U; simp only [pow_two]; group

end Pentagon.Period

end Burnside5
