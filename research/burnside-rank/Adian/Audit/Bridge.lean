-- codex-2f29. Match the literal ordinary group and ordered marks in #642.
import Audit.Data
import AdianCharacterAndLevelBounds

namespace Wheel125
open BurnsideFrontier Subgroup
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def positive : SignLetter → W
  | .a => [false]
  | .b => [true]
  | .A => [false,false,false,false]
  | .B => [true,true,true,true]

def label : ℕ → Fin 5
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | _ => 1

theorem spell (j : ℕ) (hj : j < 5) :
    net.mark j = (adianLevel2BasisWord (label j)).flatMap positive := by
  have t : ∀ i : Fin 5, net.mark i.val =
      (adianLevel2BasisWord (label i.val)).flatMap positive := by decide +kernel
  exact t ⟨j,hj⟩

theorem four (u : Burnside25) : u * (u * (u * u)) = u⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using burnside25_exponent_five u

theorem converted (w : List SignLetter) :
    eval b25A b25B (w.flatMap positive) = burnside25Mk (wordToF2 w) := by
  induction w with
  | nil => exact (map_one burnside25Mk).symm
  | cons c cs ih =>
    rw [List.flatMap_cons,eval_append,ih]
    change _ = burnside25Mk (evalLetter (FreeGroup.of 0) (FreeGroup.of 1) c * wordToF2 cs)
    rw [map_mul]
    congr 1
    cases c <;> simp only [positive,eval_cons,eval_nil, Bool.false_eq_true,ite_false,ite_true,
        mul_one,evalLetter,map_inv,four] <;> rfl

theorem aligned (j : ℕ) (hj : j < 5) :
    eval b25A b25B (net.mark j) = embLevel2B25 (FreeGroup.of (label j)) := by
  rw [spell j hj,converted]
  simp [embLevel2B25,embLevel2F2]

theorem outside (j : ℕ) (hj : j < 4) :
    s123Chi (FreeGroup.of (label j)) = 1 := by
  have t : ∀ i : Fin 4, label i.val ≠ 1 := by decide
  simp [s123Chi,t ⟨j,hj⟩]

def obstruct (M : Subgroup Burnside25) (hle : level2SubgroupB25 ≤ M) :=
  ¬ ∃ ψ : ↥M →* Multiplicative (ZMod 5),
      ∀ h : FreeGroup (Fin 5),
        ψ ⟨embLevel2B25 h, hle ⟨h, trivial, rfl⟩⟩ = s123Chi h

theorem noExtension (valid : net.spanOK 0 250)
    (M : Subgroup Burnside25) (hle : level2SubgroupB25 ≤ M) (hM : M.FiniteIndex) :
    obstruct M hle := by
  have le : net.T b25A b25B ≤ M := by
    apply net.inside b25A b25B burnside25_exponent_five origin valid
      (fun i hi => based i (by omega)) M
    intro i hi
    rw [aligned i (by omega)]
    exact hle ⟨_,trivial,rfl⟩
  rintro ⟨ψ,hψ⟩
  let χ := ψ.comp (Subgroup.inclusion le)
  have he (j : ℕ) (hj : j < 5) (e : net.T b25A b25B) (v : e.val = eval b25A b25B (net.mark j)) :
      χ e = s123Chi (FreeGroup.of (label j)) := by
    rw [← hψ]
    exact congrArg ψ (Subtype.ext (v.trans (aligned j hj)))
  have triv : χ = 1 := by
    apply net.vanish b25A b25B burnside25_exponent_five origin valid
    intro j hj e v
    exact (he j (by omega) e v).trans (outside j hj)
  have hm := net.markMem b25A b25B origin 4 (based 4 (by decide))
  have eq := he 4 (by decide) ⟨_,hm⟩ rfl
  rw [triv,MonoidHom.one_apply] at eq
  have t : s123Chi (FreeGroup.of (label 4)) = Multiplicative.ofAdd (1 : ZMod 5) := by
    simp [label,s123Chi]
  exact (by decide : (1:C) ≠ Multiplicative.ofAdd (1 : ZMod 5)) (eq.trans t)

#print axioms aligned
#print axioms noExtension
end Wheel125
