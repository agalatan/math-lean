-- burnside-5/Burnside5/Core/EngelFibers.lean
import Burnside5.Core.EngelCriterion

namespace Burnside5

/-! Effective bounds on exceptional partners of an element
with finite centralizer, without a simplicity assumption. -/
namespace Burnside.Engel
open Subgroup
variable {G : Type} [Group G]

def fiber (y : G) (n : ℕ) := {x : G | seq x y n = 1}

private theorem first_step (x y : G) (n : ℕ) :
    seq x y (n+1) = seq (cm x y) y n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun u => cm u y) ih

private theorem central_diff {u v y : G} (e : cm u y = cm v y) :
    u * v⁻¹ ∈ centralizer ({y} : Set G) := by
  have E : u⁻¹ * y * u = v⁻¹ * y * v := by
    have H := congrArg (fun z => y * z⁻¹) e
    simpa [cm,cj,mul_assoc] using H
  rw [mem_centralizer_iff]
  intro t ht
  have et : t = y := ht
  subst t
  calc
    _ = u * (u⁻¹ * y * u) * v⁻¹ := by group
    _ = _ := by rw [E]; group

private noncomputable def representative (y z : G) : G := by
  classical
  exact if e : ∃ v, cm v y = z then e.choose else 1

private noncomputable def offset (x y : G) : centralizer ({y} : Set G) :=
  ⟨x * (representative y (cm x y))⁻¹, by
    apply central_diff
    have e : ∃ v, cm v y = cm x y := ⟨x,rfl⟩
    rw [representative,dite_eq_left e,e.choose_spec]⟩

private noncomputable def encode (y : G) (n : ℕ) :
    fiber y (n+1) ↪ fiber y n × centralizer ({y} : Set G) where
  toFun x := (⟨cm x.val y,(first_step x.val y n).symm.trans x.property⟩,offset x.val y)
  inj' := by
    intro x z eq
    have a : cm x.val y = cm z.val y :=
      congrArg (fun p : fiber y n × centralizer ({y} : Set G) => p.1.val) eq
    have b : x.val * (representative y (cm x.val y))⁻¹ =
        z.val * (representative y (cm z.val y))⁻¹ :=
      congrArg (fun p : fiber y n × centralizer ({y} : Set G) => p.2.val) eq
    rw [a] at b
    exact Subtype.ext (mul_right_cancel b)

theorem fiber_bound (y : G) [Finite (centralizer ({y} : Set G))] (n : ℕ) :
    Finite (fiber y n) ∧ Nat.card (fiber y n) ≤ Nat.card (centralizer ({y} : Set G))^n := by
  induction n with
  | zero =>
    have e : fiber y 0 = ({1} : Set G) := rfl
    rw [e]
    exact ⟨Set.finite_singleton _,by simp⟩
  | succ n ih =>
    obtain ⟨hf,hc⟩ := ih
    refine ⟨Finite.of_injective _ (encode y n).injective, ?_⟩
    refine le_trans (Nat.card_le_card_of_injective _ (encode y n).injective) ?_
    rw [Nat.card_prod,pow_succ]
    exact Nat.mul_le_mul_right _ hc

theorem finite_partners (h : Five G) (y : G) [Finite (centralizer ({y} : Set G))] :
    let S := {x : G | Finite (closure ({x,y} : Set G))}
    Finite S ∧ Nat.card S ≤ Nat.card (centralizer ({y} : Set G))^6 := by
  have e : {x : G | Finite (closure ({x,y} : Set G))} = fiber y 6 :=
    Set.ext fun x => pair_iff_six h x y
  dsimp only
  rw [e]
  exact fiber_bound y 6

end Burnside.Engel

end Burnside5
