-- Literal charged witness and necessary conditions on all free fillings.
import Audit2.Limit
namespace Wheel125.Polynomial
open BurnsideFrontier Subgroup

def mk (i : Fin 5) (neg : Bool) : F :=
  if neg then (FreeGroup.of i)⁻¹ else FreeGroup.of i

/-- eccdBDBEEDbDAecBDcbDeDEEAEcddaEBDaCeADBED in the five marks, with capitals denoting inverses. -/
def testWord : F :=
    mk 4 false * mk 2 false * mk 2 false * mk 3 false * mk 1 true * mk 3 true *
    mk 1 true * mk 4 true * mk 4 true * mk 3 true * mk 1 false * mk 3 true *
    mk 0 true * mk 4 false * mk 2 false * mk 1 true * mk 3 true * mk 2 false *
    mk 1 false * mk 3 true * mk 4 false * mk 3 true * mk 4 true * mk 4 true *
    mk 0 true * mk 4 true * mk 2 false * mk 3 false * mk 3 false * mk 0 false *
    mk 4 true * mk 1 true * mk 3 true * mk 0 false * mk 2 true * mk 4 false *
    mk 0 true * mk 3 true * mk 1 true * mk 4 true * mk 3 true

set_option maxHeartbeats 1400000
theorem testCharge : s123Chi testWord = Multiplicative.ofAdd (2 : K) := by
  apply Multiplicative.toAdd.injective
  simp [s123Chi,testWord,mk]
  decide +kernel

theorem testShort :
    QuotientGroup.mk' g4ModH5Relators (embLevel2F2 testWord) ≠ 1 := by
  intro h
  obtain ⟨ψ,_,hc⟩ := s123_chi_survives_g4_and_separates_len5_and_s128.1
  have t := hc testWord
  let w : level2SubgroupG4 := ⟨QuotientGroup.mk' g4ModH5Relators (embLevel2F2 testWord),
    ⟨embLevel2F2 testWord,⟨testWord,trivial,rfl⟩,rfl⟩⟩
  have e : w = 1 := Subtype.ext h
  change ψ w = s123Chi testWord at t
  rw [e,map_one,testCharge] at t
  exact (by decide +kernel : (1 : C) ≠ Multiplicative.ofAdd (2 : K)) t

def mass (q : D) : K := s124CentralCharge (rhoWreath (q^5))
def filling (L : List D) : D := (L.map fun q => q^5).prod
def powers : Subgroup D := normalClosure {u : D | ∃ q : D, u = q ^ 5}

theorem memFilling (L : List D) : filling L ∈ powers := by
  induction L with
  | nil => exact powers.one_mem
  | cons q qs ih =>
    change q^5 * filling qs ∈ powers
    exact powers.mul_mem (Subgroup.subset_normalClosure ⟨q,rfl⟩) ih

theorem sumFilling (L : List D) :
    s124CentralCharge (rhoWreath (filling L)) = (L.map mass).sum := by
  induction L with
  | nil =>
    rw [show filling [] = 1 from rfl,map_one]
    change (0 : K) + 2 * 0 = 0
    simp
  | cons q qs ih =>
    have h := s124_charge_eq_s123_chi_on_level2_inter_fifthClosure.2.1
    obtain ⟨u,v,eq,_,_⟩ := h (q^5) (Subgroup.subset_normalClosure ⟨q,rfl⟩)
    obtain ⟨s,t,er,_,_⟩ := h _ (memFilling qs)
    rw [show filling (q::qs) = q^5 * filling qs from rfl,map_mul,List.map_cons,
      List.sum_cons,← ih,mass,eq,er]
    let x : N23 := ⟨0,0,0,u,v⟩
    let y : N23 := ⟨0,0,0,s,t⟩
    change (n23Mul x y).u + 2 * (n23Mul x y).v = u + 2*v + (s + 2*t)
    simp only [x,y,n23Mul,c2Mod5]
    ring

/-- Conjugators can be absorbed into each listed root. -/
theorem sumRule {w : F} {L : List D} (h : embLevel2F2 w = filling L) :
    (L.map mass).sum = (s123Chi w).toAdd := by
  have hw : embLevel2F2 w ∈ powers := h.symm ▸ memFilling L
  have he := s124_charge_eq_s123_chi_on_level2_inter_fifthClosure.2.2 w hw
  rw [← sumFilling,← h,he]
  rfl

theorem testFailure (A : Exhaustion) (h : embLevel2B25 testWord = 1) :
    (∃ n, ∀ m ≥ n, (1,vec 1) ∈ graph (A.E m)) ∧
    ∀ L, embLevel2F2 testWord = filling L → (L.map mass).sum = 2 := by
  constructor
  · have no : ¬ A.persists := by
      intro hp
      have hh : s123Chi testWord = 1 := A.criterion.mp hp h
      rw [testCharge] at hh
      exact (by decide +kernel : Multiplicative.ofAdd (2 : K) ≠ (1 : C)) hh
    unfold Exhaustion.persists at no
    push Not at no
    exact no
  intro L hl
  rw [sumRule hl,testCharge]
  rfl

#print axioms testShort
#print axioms sumRule
#print axioms testFailure
end Wheel125.Polynomial
