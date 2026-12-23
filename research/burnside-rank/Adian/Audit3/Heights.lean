import Audit3.Arena

namespace Wheel125.Polynomial.Area
open BurnsideFrontier Subgroup

def Included : Prop := net.T b25A b25B ≤ level2SubgroupB25

theorem includedOfIndex (hf : level2SubgroupB25.FiniteIndex) : Included := by
  apply net.inside b25A b25B burnside25_exponent_five origin verified
    (fun j hj => based j (by omega)) level2SubgroupB25
  intro i hi
  rw [aligned i (by omega)]
  exact ⟨_,trivial,rfl⟩

abbrev here (n : ℕ) := net.basis b25A b25B n

structure Lifts where
  word : ℕ → F
  eq : ∀ n, embLevel2B25 (word n) = here n
  zero : ∀ n, net.tree n = true → word n = 1

theorem canLift (h : Included) : Nonempty Lifts := by
  have pick (n : ℕ) : ∃ w, embLevel2B25 w = here n ∧ (net.tree n = true → w = 1) := by
    by_cases hz : net.tree n = true
    · have eq := congrArg Subtype.val (net.branch b25A b25B n hz)
      exact ⟨1,(map_one _).trans eq.symm,fun _ => rfl⟩
    obtain ⟨w,_,hw⟩ := h (net.lab b25A b25B n).property
    exact ⟨w,hw,fun a => (hz a).elim⟩
  exact ⟨⟨fun n => (pick n).choose,fun n => (pick n).choose_spec.1,
     fun n => (pick n).choose_spec.2⟩⟩

def dest (n : ℕ) := net.step (n/2) (decide (n%2 = 1))
def path (n : ℕ) : W := net.rep (n/2) ++ [decide (n%2 = 1)]
def value (n : ℕ) : X := fun j =>
  let u := coeff (sourceIndex j)
  (travel u (base 0) (path n)).l - (travel u (base 0) (net.rep (dest n))).l

theorem valEdge (L : Lifts) (n : ℕ) :
    (tag (L.word n)).x = value n := by
  have eq : embLevel2B25 (L.word n) * eval b25A b25B (net.rep (dest n)) =
      eval b25A b25B (path n) := by
    rw [L.eq]
    unfold here Network.basis edge dest path
    rw [inv_mul_cancel_right,eval_append,eval_cons,eval_nil,mul_one]
    rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [h]
  funext j
  let i := sourceIndex j
  have t := congrArg (fun g => act (coeff i) g (base 0)) eq
  rw [actMul,relationAction,zero_add,travelCorrect,travelCorrect] at t
  have b : base (diff i (L.word n)) = shift (diff i (L.word n)) (base 0) := by
    simp [base,shift]
  rw [b,shiftTravel] at t
  rw [tagX]
  exact (eq_sub_iff_add_eq).mpr (congrArg Point.l t)

def readArea (ns : List ℕ) : N := (ns.map (fun n => (⟨value n,0⟩ : N))).prod

def toll (L : Lifts) (n : ℕ) := (tag (L.word n)).z

theorem formula (L : Lifts) (ns : List ℕ) :
    let a := tag (ns.map L.word).prod
    a.x = (readArea ns).x ∧ a.z = (ns.map (toll L)).sum + (readArea ns).z := by
  induction ns with
  | nil => simp [readArea]
  | cons n ns ih =>
    dsimp only at ih ⊢
    rw [List.map_cons,List.prod_cons,map_mul, List.map_cons,List.sum_cons]
    rw [show readArea (n::ns) = (⟨value n,0⟩ : N)*readArea ns from rfl]
    simp [valEdge,ih.1,ih.2,toll,add_assoc]

#print axioms valEdge
#print axioms formula
end Wheel125.Polynomial.Area
