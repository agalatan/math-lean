import Audit4.Inclusion
import Audit4.Derived
import Audit4.Swept
import Audit4.Point
import Audit4.Reps
import Audit4.Bundle
import Audit4.Closure
import Audit4.Bracket

namespace Wheel125.Cubic
open BurnsideFrontier

/-- All lifted labels belong to the ten-generator subgroup when the
three-generator subgroup has finite index in the ordinary group. -/
theorem liftInside (fi : (D b25A b25B).FiniteIndex) (n : ℕ) :
    edge b25A b25B high hiRep n ∈ J b25A b25B := by
  apply inJ _ (edgeFixes hiRep hReach n)
  have incl : lines b25A b25B ≤ D b25A b25B :=
    included burnside25_exponent_five swept (D b25A b25B) le_rfl
  exact incl (over b25A b25B hiRep hReach n)

/-- No assumption of finiteness. The entire certificate takes place
in the intersection of all finite-index overgroups of J. -/
theorem forcedDerived :
    eval b25A b25B rho ∈ derivedIn (closedOver (J b25A b25B)) := by
  obtain ⟨t,ok⟩ := wideOK
  exact vanishHigh burnside25_exponent_five hOrigin (forcedEdge hiRep hReach) rho endRho t ok

theorem overDerived (M : Subgroup Burnside25)
    (le : J b25A b25B ≤ M) [fi : M.FiniteIndex] :
    eval b25A b25B rho ∈ derivedIn M := by
  obtain ⟨t,ok⟩ := wideOK
  have lab (i : ℕ) : edge b25A b25B high hiRep i ∈ M :=
    Subgroup.mem_sInf.mp (forcedEdge hiRep hReach i) M ⟨le,fi⟩
  exact vanishHigh burnside25_exponent_five hOrigin lab rho endRho t ok

/-- Finite index of the triple already forces membership in J'. -/
theorem cubicInside (fi : (D b25A b25B).FiniteIndex) :
    eval b25A b25B rho ∈ derivedIn (J b25A b25B) := by
  obtain ⟨t,ok⟩ := wideOK
  exact vanishHigh burnside25_exponent_five hOrigin (liftInside fi) rho endRho t ok

theorem cubicGap (gap : eval b25A b25B rho ∉ derivedIn (J b25A b25B)) :
    ¬ (D b25A b25B).FiniteIndex ∧ Burnside25Infinite := by
  have no := fun fi => gap (cubicInside fi)
  refine ⟨no,?_⟩
  rw [burnside25Infinite_iff_not_finite]
  intro fin
  exact no inferInstance

theorem detects (χ : J b25A b25B →* C)
    (h : χ ⟨eval b25A b25B rho,rho_mem⟩ ≠ 1) :
    ¬ (D b25A b25B).FiniteIndex ∧ Burnside25Infinite := by
  apply cubicGap
  rintro ⟨z,hz,e⟩
  have eq : z = ⟨eval b25A b25B rho,rho_mem⟩ := Subtype.ext e
  apply h
  rw [← eq]
  exact MonoidHom.mem_ker.mp (Group.Abelianization.commutator_le_ker χ hz)

theorem secondDifference (χ : J b25A b25B →* C)
    (h : (χ (arm 0)).toAdd - 2 * (χ (arm 1)).toAdd + (χ (arm 2)).toAdd ≠ 0) :
    ¬ (D b25A b25B).FiniteIndex ∧ Burnside25Infinite := by
  apply detects χ
  intro hc
  apply h
  rw [← readRho,hc]
  rfl

theorem binomialProfile (χ : J b25A b25B →* C)
    (h : ∀ i : Fin 5, (χ (arm i)).toAdd = (i.val.choose 2 : ZMod 5)) :
    ¬ (D b25A b25B).FiniteIndex ∧ Burnside25Infinite :=
  detects χ (seesRho χ h)

#print axioms forcedDerived
#print axioms overDerived
#print axioms liftInside
#print axioms cubicInside
#print axioms cubicGap
#print axioms secondDifference
#print axioms binomialProfile
/-- y x y² x⁻¹ y, with the inverse of x written as four positive copies. -/
def short : W := [true,false,true,true,false,false,false,false,true]
def six := eval b25A b25B short

theorem sixSpelling :
    six = b25B * b25A * b25B ^ 2 * b25A⁻¹ * b25B := by
  simp only [six,short,eval_cons,ite_true,Bool.false_eq_true,ite_false,eval_nil,mul_one,
    pow_two,← four,mul_assoc]

theorem sixNotOne : six ≠ 1 := by
  have h : Polynomial.travel lam (pointOf 5) short ≠ pointOf 5 := by decide +kernel
  intro hs
  apply h
  rw [← Polynomial.travelCorrect,← show six = eval b25A b25B short from rfl,hs,Polynomial.actOne]

theorem sixFix :
    Polynomial.act lam six (Polynomial.base 0) = Polynomial.base 0 := by
  rw [six,Polynomial.travelCorrect]
  decide +kernel

theorem sixClosed : six ∈ closedOver (J b25A b25B) := by
  have l : walk low 0 short = 0 := by decide +kernel
  have h := fromBase b25A b25B short
  rw [l,loZero,eval_nil,inv_one,mul_one] at h
  apply Subgroup.mem_sInf.mpr
  rintro M ⟨le,fi⟩
  exact finiteTarget M le h sixFix

theorem sixIff : six ∈ J b25A b25B ↔ six ∈ D b25A b25B :=
  memJ_iff.trans ⟨And.left,fun h => ⟨h,sixFix⟩⟩

theorem sixGap (gap : six ∉ J b25A b25B) :
    ¬ (D b25A b25B).FiniteIndex ∧ Burnside25Infinite := by
  have no : ¬ (D b25A b25B).FiniteIndex := by
    intro fi
    have le : J b25A b25B ≤ D b25A b25B := fun _ h => (memJ_iff.mp h).1
    exact gap (sixIff.mpr (Subgroup.mem_sInf.mp sixClosed _ ⟨le,fi⟩))
  refine ⟨no,?_⟩
  rw [burnside25Infinite_iff_not_finite]
  intro fin
  exact no inferInstance

#print axioms sixSpelling
#print axioms sixNotOne
#print axioms sixClosed
#print axioms sixIff
#print axioms sixGap

end Wheel125.Cubic
