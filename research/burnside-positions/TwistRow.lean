-- codex-2f29, ordinary Burnside problem. The twist relations of Range and BS14.
import Burnside5.Core.FibonacciOrbit
import Burnside5.Core.Free
import Burnside5.Core.Triangle
import Burnside5.Core.Residual
import Mathlib.GroupTheory.Nilpotent

/-!
Compare the norm of the five translates in step one and in step two.
A single twist makes an adjacent commutator a product of two explicit
conjugates of itself. Any map into a nilpotent group kills that commutator.
-/

namespace Burnside5.Burnside.TwistRow
open Subgroup Triangle
variable {G : Type*} [Group G]

def Twist (a u : G) (k : ℕ) : Prop :=
  Commute a (cj a u * a ^ k * (cj (cj a u) u)⁻¹)

private theorem norm (h : Five G) {a b c d e u : G}
    (ab : cj a u = b) (bc : cj b u = c) (cd : cj c u = d) (de : cj d u = e) :
    a * b * c * d * e = 1 := by
  rw [← de, ← cd, ← bc, ← ab]
  calc
    _ = (a * u⁻¹) ^ 5 * u ^ 5 := by
      unfold cj
      simp only [pow_succ, pow_zero, one_mul]
      group
    _ = 1 := by rw [h, h, one_mul]

private theorem compare {a b c d : G} (h : a * b * c * d = b * d * a * c) :
    cj (cm a b) (d * c) * cm c d = cj (cm d a) c := by
  apply mul_left_cancel (a := b * a * d * c)
  calc
    _ = a * b * c * d := by unfold cm cj; group
    _ = b * d * a * c := h
    _ = _ := by unfold cm cj; group

private theorem advance (x u : G) : cj x (u ^ 2) = cj (cj x u) u := by
  unfold cj
  rw [pow_two]
  group

/-- Unconditional expression of a distance-two commutator using two adjacent ones. -/
theorem distance_two (h : Five G) (a u : G) :
    let E := cm a (cj a u)
    cj E (u ^ 2 * a) * cj E (a⁻¹ * u⁻¹) = cm a (cj (cj a u) u) := by
  let b := cj a u
  let c := cj b u
  let d := cj c u
  let e := cj d u
  let E := cm a b
  have ea : cj e u = a := by
    calc
      _ = cj a (u ^ 5) := by
        unfold e d c b cj
        simp only [pow_succ, pow_zero, one_mul]
        group
      _ = a := by rw [h]; simp [cj]
  have first : c * d * e * a * b = 1 := norm h (u := u) rfl rfl ea rfl
  have second : c * e * b * d * a = 1 := by
    apply norm h (u := u ^ 2)
    · rw [advance]
    · rw [advance, ea]
    · rw [advance]
    · rw [advance]
      exact ea
  have shift : d * e * a * b = e * b * d * a := by
    apply mul_left_cancel (a := c)
    simpa only [mul_assoc] using first.trans second.symm
  have left : cm d e = cj E (u ^ 3) := by
    have expand (x y z : G) : cj x (y * z) = cj (cj x y) z := by unfold cj; group
    rw [show u ^ 3 = u ^ 2 * u by rw [pow_succ], expand, advance]
    simp only [E, cj_cm]
    rfl
  have right : cm b d = cj (cm a c) u := by rw [cj_cm]
  have rel := compare shift
  rw [left, right] at rel
  change cj (cj E (u ^ 3)) (b * a) * E = cj (cj (cm a c) u) a at rel
  change cj E _ * cj E _ = cm a c
  calc
    _ = cj (cj (cj E (u ^ 3)) (b * a) * E) (u * a)⁻¹ := by
      unfold b cj
      simp only [show u ^ 3 = u ^ 2 * u by rw [pow_succ]]
      group
    _ = _ := by rw [rel]; unfold cj; group

/-- Exact reformulation including the two offsets k = 2 and k = 3. -/
theorem twist_iff (h : Five G) (a u : G) (k : ℕ) :
    Twist a u k ↔
      let E := cm a (cj a u)
      cj E (u ^ 2 * a * (a ^ k)⁻¹) * cj E (a⁻¹ * u⁻¹ * (a ^ k)⁻¹) = E := by
  let b := cj a u
  let c := cj b u
  let E := cm a b
  have two : cj E (u ^ 2 * a) * cj E (a⁻¹ * u⁻¹) = cm a c := distance_two h a u
  have shift : cj E (u ^ 2 * a * (a ^ k)⁻¹) * cj E (a⁻¹ * u⁻¹ * (a ^ k)⁻¹) =
      cj (cm a c) (a ^ k)⁻¹ := by
    rw [← two]
    unfold cj
    group
  change Commute a (b * a ^ k * c⁻¹) ↔ cj E _ * cj E _ = E
  rw [shift, ← cm_one_iff]
  have iden : cm a (b * a ^ k * c⁻¹) =
      cj ((cj (cm a c) (a ^ k)⁻¹)⁻¹ * E) (a ^ k * c⁻¹) := by
    unfold E cm cj
    group
  rw [iden]
  constructor
  · intro eq
    have e := congrArg (fun z ↦ cj z (a ^ k * c⁻¹)⁻¹) eq
    have cancel (x g : G) : cj (cj x g) g⁻¹ = x := by unfold cj; group
    rw [cancel, show cj (1 : G) (a ^ k * c⁻¹)⁻¹ = 1 by simp [cj]] at e
    exact inv_mul_eq_one.mp e
  · intro eq
    rw [eq, inv_mul_cancel]
    simp [cj]

theorem split (h : Five G) (a u : G) (k : ℕ) (ht : Twist a u k) :
    let E := cm a (cj a u)
    cj E (u ^ 2 * a * (a ^ k)⁻¹) * cj E (a⁻¹ * u⁻¹ * (a ^ k)⁻¹) = E :=
  (twist_iff h a u k).mp ht

/-- A nontrivial product relation of this form is impossible in any nilpotent group. -/
theorem vanish [Group.IsNilpotent G] :
    ∀ x r s : G, cj x r * cj x s = x → x = 1 := by
  refine Group.nilpotent_center_quotient_ind
    (P := fun Y _ _ ↦ ∀ x r s : Y, cj x r * cj x s = x → x = 1) G ?_ ?_
  · intro Y _ _ x r s _
    exact Subsingleton.elim _ _
  · intro G _ _ ih x r s eq
    let f := QuotientGroup.mk' (center G)
    have hx : f x = 1 := by
      apply ih (f x) (f r) (f s)
      simpa only [cj, map_mul, map_inv] using congrArg f eq
    have mem : x ∈ center G := QuotientGroup.eq_one_iff _ |>.mp hx
    have fix (y : G) : cj x y = x := cj_fix (Subgroup.mem_center_iff.mp mem y).symm
    rw [fix, fix] at eq
    exact mul_left_cancel (eq.trans (mul_one x).symm)

/-- In every nilpotent image, adjacent rows commute at every offset k. -/
theorem nilpotent_image (h : Five G) (a u : G) (k : ℕ) (ht : Twist a u k)
    {Y : Type*} [Group Y] [Group.IsNilpotent Y] (f : G →* Y) :
    Commute (f a) (cj (f a) (f u)) := by
  have eq := split h a u k ht
  dsimp only at eq
  have nat (x y : G) : f (cj x y) = cj (f x) (f y) := by simp [cj]
  have z := congrArg f eq
  rw [map_mul, nat, nat] at z
  have m := vanish _ _ _ z
  apply cm_one_iff.mp
  simpa only [cm, map_inv, map_mul, nat] using m


/-- In a finite exponent-five group every twist has commuting adjacent rows. -/
theorem finite_row [Finite G] (h : Five G) (a u : G) (k : ℕ) (ht : Twist a u k) :
    Commute a (cj a u) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have pg : IsPGroup 5 G := fun g ↦ ⟨1, by rw [pow_one]; exact h g⟩
  have := pg.isNilpotent
  exact nilpotent_image h a u k ht (MonoidHom.id G)


/-- The two conjugators can be any words on the marked pair. They need
not arise from a twist. No finite-quotient rank computation is used. -/
theorem infinite_of_split (h : Five G) {a u x r s : G}
    (hx : x ∈ closure ({a, u} : Set G)) (hr : r ∈ closure ({a, u} : Set G))
    (hs : s ∈ closure ({a, u} : Set G)) (ne : x ≠ 1)
    (eq : cj x r * cj x s = x) : Infinite Free.B := by
  rw [← not_finite_iff_infinite]
  intro fin
  let H := closure ({a, u} : Set G)
  have fH : Finite H := by
    change Finite (closure ({a, u} : Set G))
    rw [← Free.range_lift h]
    exact Finite.of_surjective _ (Free.lift h a u).rangeRestrict_surjective
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have pg : IsPGroup 5 H := fun g ↦ ⟨1, by rw [pow_one]; exact Subtype.ext (h g.val)⟩
  have := pg.isNilpotent
  have z := vanish (⟨x, hx⟩ : H) ⟨r, hr⟩ ⟨s, hs⟩ (Subtype.ext eq)
  exact ne (congrArg Subtype.val z)

theorem infinite_of_twist (h : Five G) (a u : G) (k : ℕ) (ht : Twist a u k)
    (nc : ¬ Commute a (cj a u)) : Infinite Free.B := by
  let H := closure ({a, u} : Set G)
  have ha : a ∈ H := subset_closure (by simp)
  have hu : u ∈ H := subset_closure (by simp)
  have hb : cj a u ∈ H := H.mul_mem (H.mul_mem (H.inv_mem hu) ha) hu
  have hx : cm a (cj a u) ∈ H :=
    H.mul_mem (H.inv_mem ha) (H.mul_mem (H.mul_mem (H.inv_mem hb) ha) hb)
  exact infinite_of_split h hx
    (H.mul_mem (H.mul_mem (H.pow_mem hu 2) ha) (H.inv_mem (H.pow_mem ha k)))
    (H.mul_mem (H.mul_mem (H.inv_mem ha) (H.inv_mem hu)) (H.inv_mem (H.pow_mem ha k)))
    (fun e ↦ nc (cm_one_iff.mp e)) (split h a u k ht)


theorem finite_pair_iff (h : Five G) (a u : G) (k : ℕ) (ht : Twist a u k) :
    Finite (closure ({a, u} : Set G)) ↔ Commute a (cj a u) := by
  refine ⟨?_, Fibonacci.finite_pair h⟩
  intro fin
  let H := closure ({a, u} : Set G)
  let x : H := ⟨a, subset_closure (by simp)⟩
  let y : H := ⟨u, subset_closure (by simp)⟩
  have five : Five H := fun g ↦ Subtype.ext (h g.val)
  have tw : Twist x y k := Subtype.ext ht.eq
  exact congrArg Subtype.val (finite_row five x y k tw).eq


end Burnside5.Burnside.TwistRow
