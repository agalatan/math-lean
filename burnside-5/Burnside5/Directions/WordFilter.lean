-- Burnside5/Directions/WordFilter.lean
import Burnside5.Directions.FreeBridge
import Burnside5.Directions.SignedLog

/-! The actual fifty-letter word and the lower central filtration. -/
namespace Burnside.WordFilter
open SignedLog Engel
open scoped commutatorElement
variable {R : Type*} [Ring R] {G : Type*} [Group G]
variable (F : Filtration R) (ρ : G →* R) (h : ∀ g, F.mem 1 (aug ρ g))
include h

theorem left {n : ℕ} {a : R} (ha : F.mem n a) (x : G) : F.mem n (ρ x * a) := by
  have t := F.add (F.mono (by omega : n ≤ 1+n) (F.mul (h x) ha)) ha
  simpa only [aug, sub_mul, one_mul, sub_add_cancel] using t

theorem right {n : ℕ} {a : R} (ha : F.mem n a) (x : G) : F.mem n (a * ρ x) := by
  have t := F.add (F.mono (by omega : n ≤ n+1) (F.mul ha (h x))) ha
  simpa only [aug, mul_sub, mul_one, sub_add_cancel] using t

theorem inv {n : ℕ} {x : G} (hx : F.mem n (aug ρ x)) : F.mem n (aug ρ x⁻¹) := by
  have t := left F ρ h (F.sub (F.zero n) hx) x⁻¹
  simpa [aug, mul_sub, ← map_mul] using t

omit h in
def layer (hh : ∀ g, F.mem 1 (aug ρ g)) (n : ℕ) : Subgroup G where
  carrier := {x | F.mem n (aug ρ x)}
  one_mem' := by simpa [aug] using F.zero n
  mul_mem' := by
    intro x y hx hy
    change F.mem n (aug ρ x) at hx
    change F.mem n (aug ρ y) at hy
    change F.mem n (aug ρ (x*y))
    rw [aug_mul]
    exact F.add (F.add hx hy) (F.mono (by omega : n ≤ n+n) (F.mul hx hy))
  inv_mem' := fun hx => inv F ρ hh hx

theorem comm {i j : ℕ} {x y : G} (hx : F.mem i (aug ρ x)) (hy : F.mem j (aug ρ y)) :
    F.mem (i+j) (aug ρ (cm x y)) := by
  have hyx := F.mul hy hx
  rw [Nat.add_comm] at hyx
  have t := F.sub (F.mul hx hy) hyx
  have e : aug ρ x * aug ρ y - aug ρ y * aug ρ x = ρ x * ρ y - ρ y * ρ x := by
    unfold aug
    noncomm_ring
  rw [e] at t
  have q := left F ρ h (left F ρ h t y⁻¹) x⁻¹
  simpa only [aug, cm, cj, mul_sub, ← map_mul, ← mul_assoc, inv_mul_cancel,
    one_mul, map_one] using q

theorem lower (n : ℕ) :
    (⊤ : Subgroup G).lowerCentralSeries n ≤ layer F ρ h (n+1) := by
  induction n with
  | zero => exact fun g _ => h g
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro x hx y _
    have t : F.mem (n+1) (aug ρ x⁻¹) := ih (Subgroup.inv_mem _ hx)
    have e : ⁅x, y⁆ = cm x⁻¹ y⁻¹ := by simp [cm, cj, commutatorElement_def, mul_assoc]
    rw [e]
    exact comm F ρ h t (h _)

theorem weight (x y : G) (n : ℕ) : F.mem (n+1) (aug ρ (seq x y n)) := by
  induction n with
  | zero => exact h x
  | succ n ih => exact comm F ρ h ih (h y)

theorem conjugate {n : ℕ} {x : G} (hx : F.mem n (aug ρ x)) (y : G) :
    F.mem n (aug ρ (cj x y)) := by
  have t := right F ρ h (left F ρ h hx y⁻¹) y
  simpa only [aug, cj, mul_sub, sub_mul, mul_one, ← map_mul, inv_mul_cancel, map_one] using t

theorem word_high (x y : G) : F.mem 9 (aug ρ (Short.word x y)) := by
  have t := comm F ρ h (weight F ρ h y x 3) (weight F ρ h y x 4)
  rw [Short.expansion] at t
  have q := conjugate F ρ h t (x^3)⁻¹
  simpa [cj, mul_assoc] using q

omit h in
theorem shear (x y : G) (j : ℕ) : Short.word x (x^j*y) = Short.word x y := by
  have e : cm (x^j*y) x = cm y x := by
    have t : (x^j)⁻¹ * x⁻¹ * x^j = x⁻¹ := by
      have q := congrArg Inv.inv (pow_succ' x j)
      rw [pow_succ] at q
      simp only [mul_inv_rev] at q
      rw [← q, mul_assoc, inv_mul_cancel, mul_one]
    simp only [cm,cj,mul_inv_rev,← mul_assoc]
    rw [mul_assoc y⁻¹, mul_assoc y⁻¹, t]
  have q := (Short.expansion x (x^j*y)).symm
  simp only [seq,e] at q
  have r := Short.expansion x y
  simp only [seq] at r
  have v := q.trans r
  unfold cj at v
  exact mul_left_cancel (mul_right_cancel v)

variable [CharP R 5]
/-- The test applies both at c=14 and, with the smaller cutoff, at c=12. -/
theorem necessary (c : ℕ) (kill : ∀ a : R, F.mem (c+1) a → a = 0)
    (x y : G) (l : List G)
    (e : (Short.word x y)⁻¹ * FreeBridge.powers l ∈ (⊤ : Subgroup G).lowerCentralSeries c) :
    aug ρ (Short.word x y) = total ρ (adjusted l) := by
  have q := kill _ (lower F ρ h c e)
  have f : FreeBridge.powers l = fifths l := by
    clear e q
    induction l with
    | nil => rfl
    | cons a l ih =>
      change a^5 * FreeBridge.powers l = a^5 * fifths l
      rw [ih]
  apply target_sum F ρ h (word_high F ρ h x y)
  have eq := sub_eq_zero.mp q
  have m := congrArg (fun z => ρ (Short.word x y) * z) eq
  simpa only [← map_mul, mul_inv_cancel_left, mul_one, f] using m.symm

end Burnside.WordFilter
#print axioms Burnside.WordFilter.necessary
#print axioms Burnside.WordFilter.shear
