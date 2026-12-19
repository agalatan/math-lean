-- Burnside5/Directions/Tensor.lean
import Burnside5.Directions.Leading
import Burnside5.Directions.BoundaryReduction
import Burnside5.Directions.CostGrid

/-! Recover the six degree-five tensor equations from the group relation. -/
namespace Burnside.Magnus
open SignedLog
variable {K : Type*} [CommRing K] {d : ℕ}

theorem top_power {a : Series d K} (ha : high 1 a) (n : ℕ)
    (w : W) (hw : w.length = n) (hd : n ≤ d) :
    (a^n).cf w = (w.map (fun x => a.cf [x])).prod := by
  induction n generalizing w with
  | zero =>
    have : w = [] := by simpa using hw
    simp [this,E]
  | succ n ih =>
    cases w with
    | nil => simp at hw
    | cons x w =>
      have q : w.length = n := by simpa using hw
      rw [pow_succ',top_mul ha (high_pow ha n) (by omega) (by omega)]
      simpa using congrArg (fun z => a.cf [x] * z) (ih w q (by omega))

abbrev F5 := ZMod 5
local instance : Fact (1 < (5 : ℕ)) := ⟨by decide⟩
def vector (d : ℕ) (g : G) (x : Bool) : F5 := (aug (rho d F5) g).cf [x]
def ten (d : ℕ) (w : W) (g : G) := (w.map (vector d g)).prod

theorem prod_order (hi : d ≤ 14) (l : List G) :
    high 5 (aug (rho d F5) (FreeBridge.powers l)) := by
  have e : FreeBridge.powers l = fifths l := by
    induction l with
    | nil => rfl
    | cons x l ih => exact congrArg (x^5 * ·) ih
  rw [e]
  exact suffix_high (filtration F5 hi) (rho d F5) pos l

theorem product_five (lo : 5 ≤ d) (hi : d ≤ 14) (l : List G)
    (w : W) (hw : w.length = 5) :
    (aug (rho d F5) (FreeBridge.powers l)).cf w = (l.map (ten d w)).sum := by
  induction l with
  | nil => simp [FreeBridge.powers,aug]
  | cons g l ih =>
    change (aug (rho d F5) (g^5 * FreeBridge.powers l)).cf w = _
    have hz := high_mul (high_pow (pos (K := F5) (d := d) g) 5) (prod_order hi l)
    rw [aug_mul,aug_fifth,Series.add_cf,Series.add_cf,hz w (by omega), add_zero,
      top_power (pos g) _ _ hw lo, ih, List.map_cons,List.sum_cons]
    rfl


theorem tensor (lo : 5 ≤ d) (hi : d ≤ 14) (l : List G) (h : rel d l)
    (j : ℕ) (hj : j ≤ 5) :
    (l.map (fun g => (vector d g false)^j * (vector d g true)^(5-j))).sum = 0 := by
  let w := List.replicate j false ++ List.replicate (5-j) true
  have hw : w.length = 5 := by simp [w];omega
  have hz : high 9 (aug (rho d F5) FreeBridge.target) :=
    WordFilter.word_high (filtration F5 hi) (rho d F5) pos _ _
  have g : (l.map (ten d w)).sum = 0 := by
    rw [← product_five lo hi l w hw]
    unfold aug
    rw [← integral (K := F5) hi l h]
    exact hz w (by omega)
  unfold ten at g
  simpa [w,List.map_replicate] using g

open BoundaryReduction
theorem lift_tensor {H : Type} (D : Data H) (lift : H → G)
    (lo : 5 ≤ d) (hi : d ≤ 14)
    (hx : ∀ g, D.x g = vector d (lift g) false)
    (hy : ∀ g, D.y g = vector d (lift g) true)
    (l : List H) (h : rel d (l.map lift)) : D.Tensor l := by
  intro j hj
  have eq (m : List H) :
      Data.total (fun g => Data.coeff j (D.x g) (D.y g)) m =
      ((m.map lift).map (fun g => (vector d g false)^j * (vector d g true)^(5-j))).sum := by
    induction m with
    | nil => rfl
    | cons x m ih =>
      rw [Data.total,List.map_cons,List.map_cons,List.sum_cons,ih,hx x,hy x]
      rfl
  rw [eq l]
  exact tensor lo hi _ h j hj

end Burnside.Magnus
#print axioms Burnside.Magnus.tensor
#print axioms Burnside.Magnus.lift_tensor

namespace Burnside.Magnus
open CostGrid SignedLog

local instance : Fact (1 < (5 : ℕ)) := ⟨by decide⟩
abbrev R12 := Series 12 (ZMod 5)
abbrev L12 := R12 →+ ZMod 5
abbrev M12 := rho 12 (ZMod 5)
abbrev F12 := filtration (ZMod 5) (d := 12) (by decide)

/-- A list of actual digit occurrences, with repetitions kept in order.
An unknown tail may be included as one factor of cost exceeding the budget. -/
structure GridWitness (L : L12) (g : G) where
  k : ℕ
  unit : (k : ZMod 5) ≠ 0
  b : ℕ
  base : b = 1 ∨ b = 2
  a : R12
  terms : List (ℕ × R12)
  weights : Weights F12 b terms
  order : high b (a-1)
  represents : M12 (g^k) = applyMask terms a (List.replicate terms.length true)
  small : ∀ t : Mask, t.length = terms.length → cost (costs terms) t ≤ 12-5*b →
      L (log2 ((applyMask terms a t - 1)^5)) = 0

theorem grid_vanish {L : L12} {g : G} (A : GridWitness L g) :
    L (ell M12 g) = 0 := by
  have b := A.base
  have t := signed_grid 12 (by omega : 5*A.b ≤ 12) (fun _ => high_trunc)
    A.weights A.order (fun _ _ h => by omega) L 0 A.small
    (List.replicate A.terms.length true) (by simp)
  have e : L (ell M12 (g^A.k)) = 0 := by
    unfold ell aug
    rw [A.represents]
    exact t
  rw [ell_power F12 _ pos, map_nsmul,nsmul_eq_mul] at e
  have ok : ∀ a b : Fin 5, a ≠ 0 → a*b = 0 → b = 0 := by decide
  exact ok (A.k : ZMod 5) (L (ell M12 g)) A.unit e

theorem deep_vanish {g : G} (h : high 3 (aug M12 g)) : ell M12 g = 0 := by
  have e : high 15 ((aug M12 g)^5) := by
    simp only [pow_succ,pow_zero,one_mul]
    exact high_mul (high_mul (high_mul (high_mul h h) h) h) h
  have z : (aug M12 g)^5 = 0 := high_trunc (fun w hw => e w (by omega))
  simp [ell,z,log2]

/-- Passing all the grids on a proposed support suffices to exclude a product.
There is no assumption on the number, masses or ordering of the roots. -/
theorem obstruction (L : L12) (target : L (aug M12 FreeBridge.target) ≠ 0)
    (l : List G) (cover : ∀ g ∈ adjusted l,
      high 3 (aug M12 g) ∨ Nonempty (GridWitness L g)) : ¬ rel 12 l := by
  intro h
  apply target
  rw [signed (K := ZMod 5) (by decide) l h]
  suffices ∀ t : List G, (∀ g ∈ t, high 3 (aug M12 g) ∨ Nonempty (GridWitness L g)) →
      L (total M12 t) = 0 from this _ cover
  intro t
  induction t with
  | nil => simp [total]
  | cons g t ih =>
    intro H
    rw [total,map_add,ih (fun x hx => H x (List.mem_cons_of_mem _ hx)), add_zero]
    rcases H g (by simp) with e | ⟨e⟩
    · rw [deep_vanish e,map_zero]
    · exact e.elim grid_vanish
end Burnside.Magnus
#print axioms Burnside.Magnus.obstruction
