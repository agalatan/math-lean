-- Burnside5/Core/FixedFive.lean
import Burnside5.Core.Single

namespace Burnside5

namespace Burnside.Edge
open Burnside.Residual
variable {G : Type} [Group G]

/-- On the center the difference operator f - 1 has fifth power zero. -/
private theorem fixedAdd {V : Type} [AddCommGroup V] (f : V → V)
    (sub : ∀ a b, f (a - b) = f a - f b)
    (per : ∀ a, f (f (f (f (f a)))) = a)
    (exp : ∀ a : V, 5 • a = 0)
    (free : ∀ a, f a = a → a = 0) : ∀ a : V, a = 0 := by
  let d (a : V) := f a - a
  have kill (a : V) (ha : d a = 0) : a = 0 := free a (sub_eq_zero.mp ha)
  intro a
  apply kill
  apply kill
  apply kill
  apply kill
  apply kill
  calc
    _ = f (f (f (f (f a)))) - a - 5 • f (f (f (f a))) +
        5 • f (f (f a)) + 5 • f (f (f a)) - 5 • f (f a) - 5 • f (f a) + 5 • f a := by
      simp only [d, sub]
      abel
    _ = 0 := by simp only [per, exp, sub_self, zero_add]

/-- Conjugation by t fixes a nonidentity element of every nontrivial stable subgroup of class at most two. -/
theorem fixedFive (h : Five G) (t : G) (A : Subgroup G)
    (stable : ∀ u ∈ A, cj u t ∈ A)
    (two : ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A, Commute (cm u v) w)
    (fix : ∀ u ∈ A, Commute u t → u = 1) : ∀ u ∈ A, u = 1 := by
  have period (a : G) : cj (cj (cj (cj (cj a t) t) t) t) t = a := by
    calc
      _ = (t^5)⁻¹ * a * t^5 := by unfold cj; simp only [pow_succ, pow_zero]; group
      _ = a := by rw [h t]; simp
  let C := Subgroup.center A
  let ac : CommGroup C := { (inferInstance : Group C) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val) }
  let V := Additive C
  let val (a : V) : G := a.toMul.val.val
  have inj : Function.Injective val := by
    intro a b hab
    exact Additive.toMul.injective (Subtype.ext (Subtype.ext hab))
  have lift (a : V) : ∃ b : V, val b = cj (val a) t := by
    let x : A := ⟨cj (val a) t, stable _ a.toMul.val.property⟩
    have hc : x ∈ C := by
      apply Subgroup.mem_center_iff.mpr
      intro y
      let z : A := ⟨cj (cj (cj (cj y.val t) t) t) t,
        stable _ (stable _ (stable _ (stable _ y.property)))⟩
      have hy : cj z.val t = y.val := period _
      have e : z.val * val a = val a * z.val :=
        congrArg (fun w : A => w.val) (Subgroup.mem_center_iff.mp a.toMul.property z)
      apply Subtype.ext
      change y.val * cj (val a) t = cj (val a) t * y.val
      rw [← hy]
      calc
        _ = cj (z.val * val a) t := by unfold cj; group
        _ = cj (val a * z.val) t := by rw [e]
        _ = _ := by unfold cj; group
    exact ⟨Additive.ofMul (⟨x,hc⟩ : C),rfl⟩
  choose f hf using lift
  have sub (a b : V) : f (a - b) = f a - f b := by
    apply inj
    have e (u v : V) : val (u - v) = val u * (val v)⁻¹ := by
      rw [sub_eq_add_neg]; rfl
    rw [hf, e, e, hf, hf]
    unfold cj
    group
  have per (a : V) : f (f (f (f (f a)))) = a := by
    apply inj
    simp only [hf, period]
  have exp (a : V) : 5 • a = 0 := by
    apply inj
    change val (5 • a) = (1 : G)
    exact h (val a)
  have free (a : V) (e : f a = a) : a = 0 := by
    apply inj
    apply fix _ a.toMul.val.property
    have q := hf a
    rw [e] at q
    change val a = t⁻¹ * val a * t at q
    exact ((eq_inv_mul_iff_mul_eq.mp (by simpa only [mul_assoc] using q :
      val a = t⁻¹ * (val a * t))).symm)
  have center (u : G) (hu : u ∈ A) (comm : ∀ v ∈ A, Commute u v) : u = 1 := by
    let x : A := ⟨u,hu⟩
    have hx : x ∈ C := Subgroup.mem_center_iff.mpr fun y =>
      Subtype.ext (comm y.val y.property).symm
    exact congrArg val (fixedAdd f sub per exp free (Additive.ofMul (⟨x,hx⟩ : C)))
  -- Every commutator is central, so triviality of the center forces A to be abelian.
  intro u hu
  apply center u hu
  intro v hv
  have e := center (cm u v)
    (A.mul_mem (A.inv_mem hu) (A.mul_mem (A.mul_mem (A.inv_mem hv) hu) hv))
    (two u hu v hv)
  exact (cm_eq_one_iff.mp e).symm

end Burnside.Edge

end Burnside5
