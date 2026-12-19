-- Burnside5/Core/Input.lean
import Burnside5.Core.Words
import Burnside5.Core.Mid

namespace Burnside5

namespace Burnside.Input
open Burnside.Words
variable {G : Type*} [Group G]

private theorem cj_comp (a t u : G) : cj (cj a t) u = cj a (t * u) := by
  unfold cj
  group

private theorem cj_one_iff (a t : G) : cj a t = 1 ↔ a = 1 := by
  constructor
  · intro h
    calc
      a = cj (cj a t) t⁻¹ := by unfold cj; group
      _ = 1 := by rw [h]; simp [cj]
  · intro h
    simp [h, cj]

private theorem cm_inv_inv (a b : G) :
    cm a⁻¹ b⁻¹ = cj (cm a b) (b⁻¹ * a⁻¹) := by
  unfold cm cj
  group

private theorem cube_eq (h : Five G) (a : G) : a^3 = (a^2)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  rw [← pow_add]
  exact h a

/-! Inverting the first generator. -/

theorem jc (x y : G) : c x⁻¹ y = cj (D x y)⁻¹ (x^2)⁻¹ := by
  unfold D c cm cj
  group

theorem jD (x y : G) : D x⁻¹ y = cj (c x y)⁻¹ (x^2)⁻¹ := by
  rw [D, jc]
  unfold D cj
  group

theorem jq (x y : G) : q x⁻¹ y = cj (q x y)⁻¹ (x^2)⁻¹ := by
  rw [q, jc, jD]
  unfold q cj
  group

theorem jT (x y : G) :
    T x⁻¹ y = cj (T x y)⁻¹ ((q x y)⁻¹ * (x^2)⁻¹) := by
  rw [T, jc, jD]
  unfold q T cm cj
  group

theorem jA0 (x y : G) : A0 x⁻¹ y = cj (A0 x y) (k x y) := by
  rw [A0, A, jT, jq]
  unfold k A0 A cm cj
  group

theorem jk (x y : G) : k x⁻¹ y = cj ((q x y)^2 * T x y) x⁻¹ := by
  rw [k, jq, jT, pow_two (q x y)]
  unfold cj
  group

theorem k_mul_jk (x y : G) : k x y * k x⁻¹ y = (A0 x y)⁻¹ := by
  rw [jk]
  unfold k A0 A cm cj
  group

theorem w_mul_jw (h : Five G) (x y : G) : w x y * w x⁻¹ y = 1 := by
  calc
    w x y * w x⁻¹ y = ((A0 x y)^4)⁻¹ * (k x y * k x⁻¹ y) := by
      unfold w
      rw [jA0]
      simp only [cj, pow_two]
      group
    _ = ((A0 x y)^5)⁻¹ := by rw [k_mul_jk]; group
    _ = 1 := by rw [h, inv_one]

theorem jA0_w (x y : G) : A0 x⁻¹ y = cj (A0 x y) (w x y) := by
  rw [jA0]
  unfold w cj
  group

theorem jA1 (h : Five G) (x y : G) : A1 x⁻¹ y = A1 x y := by
  have hw : w x⁻¹ y = (w x y)⁻¹ :=
    (mul_eq_one_iff_inv_eq.mp (w_mul_jw h x y)).symm
  unfold A1
  rw [jA0_w, hw, cj_comp, inv_pow, inv_inv, ← cube_eq h (w x y)]
  congr 1
  group

theorem jstar (h : Five G) (x y : G) : star x⁻¹ y = star x y := by
  have e : cj x⁻¹ y = (cj x y)⁻¹ := by unfold cj; group
  unfold Words.star
  rw [e, jA1 h, jA1 h]

theorem jH (h : Five G) (x y : G) : H x⁻¹ y = H x y := by
  unfold H
  rw [jstar h]

theorem jU (h : Five G) (x y : G) : U x⁻¹ y = U x y := by
  have e : cj x⁻¹ y = (cj x y)⁻¹ := by unfold cj; group
  unfold U
  rw [e, jH h, jH h]

theorem jz (h : Five G) (x y : G) : z x⁻¹ y = z x y := by
  unfold z
  rw [jU h, jU h]

/-! Evaluation commutes with homomorphisms, in particular inner automorphisms. -/
section Maps
variable {J : Type*} [Group J] (f : G →* J)

private theorem map_cj (x y : G) : f (cj x y) = cj (f x) (f y) := by
  simp only [cj, map_mul, map_inv]

private theorem map_cm (x y : G) : f (cm x y) = cm (f x) (f y) := by
  simp only [cm, map_cj, map_mul, map_inv]

private theorem map_mid (x y : G) : f (mid x y) = mid (f x) (f y) := by
  simp only [mid, map_mul, map_inv, map_pow]

theorem map_A (x y : G) : f (A x y) = A (f x) (f y) := by
  simp only [A, q, T, D, c, map_cm, map_cj, map_mul]

theorem map_A1 (x y : G) : f (A1 x y) = A1 (f x) (f y) := by
  simp only [A1, w, A0, k, q, T, D, c, map_cm, map_cj, map_mul,
    map_inv, map_pow, map_A]

theorem map_H (x y : G) : f (H x y) = H (f x) (f y) := by
  simp only [H, Words.star, map_cm, map_cj, map_A1, map_inv, map_mul]

theorem map_U (x y : G) : f (U x y) = U (f x) (f y) := by
  simp only [U, map_H, map_cj, map_mid, map_inv, map_pow]

theorem map_z (x y : G) : f (z x y) = z (f x) (f y) := by
  simp only [z, map_U, map_cj, map_mid, map_inv, map_pow]

theorem map_L (x y : G) : f (L x y) = L (f x) (f y) := by
  simp only [L, b, map_z, map_cj, map_mid, map_inv, map_pow, map_mul]

end Maps

private def byConj (t : G) : G →* G :=
  MonoidHom.mk' (fun a => cj a t) (by intro a b; unfold cj; group)

private theorem byConj_apply (t a : G) : byConj t a = cj a t := rfl

theorem rstar (x y : G) :
    Words.star (cj x y) y⁻¹ = (Words.star x y)⁻¹ := by
  have e : cj (cj x y) y⁻¹ = x := by unfold cj; group
  unfold Words.star
  rw [e, inv_inv, mul_inv_rev, inv_inv]

theorem rH (x y : G) :
    H (cj x y) y⁻¹ = cj (H x y) (y⁻¹ * (Words.star x y)⁻¹) := by
  unfold H
  rw [rstar, cm_inv_inv]

/-! The inversion symmetries of the corrected input. -/

theorem iU (h : Five G) (x y : G) : U x y⁻¹ = U x y := by
  have e : byConj y (mid (H x y⁻¹) (H (cj x y⁻¹) (y⁻¹)⁻¹)) =
      mid (H x y) (H (cj x y) y⁻¹) := by
    have e₁ : cj (cj x y⁻¹) y = x := by unfold cj; group
    have e₂ : cj y y = y := by unfold cj; group
    rw [map_mid, map_H, map_H, inv_inv, map_inv, byConj_apply, byConj_apply,
        byConj_apply, e₁, e₂, mid_swap h]
  unfold U
  rw [← e, byConj_apply, cj_comp, inv_pow, ← cube_eq h y]
  congr 1
  group

theorem iz (h : Five G) (x y : G) : z x y⁻¹ = z x y := by
  unfold z
  rw [inv_inv, mid_swap h]

theorem ib (h : Five G) (x y : G) : b x y⁻¹ = b x y := by
  unfold b
  rw [iz h, jz h]

theorem jb (h : Five G) (x y : G) : b x⁻¹ y = b x y := by
  unfold b
  rw [jz h, iz h]

theorem iL (h : Five G) (x y : G) : L x y⁻¹ = L x y := by
  unfold L
  rw [ib h, ib h]

theorem jL (h : Five G) (x y : G) : L x⁻¹ y = L x y := by
  unfold L
  rw [inv_inv, mid_swap h]

/-! The affine reflection and the shear. -/

theorem rc (x y : G) : c (cj x y) y⁻¹ = (c x y)⁻¹ := by
  unfold c cm cj
  group

theorem rD (x y : G) : D (cj x y) y⁻¹ = cj (D x y)⁻¹ (c x y) := by
  have e : cj x y = x * c x y := by unfold c cm; group
  rw [D, rc, e]
  unfold D cj
  group

theorem rT (x y : G) : cj (T (cj x y) y⁻¹) (D x y) = T x y := by
  rw [T, rc, rD]
  unfold T cm cj
  group

theorem rq (x y : G) : cj (q (cj x y) y⁻¹) (D x y) = (q x y)⁻¹ * T x y := by
  rw [q, rc, rD]
  unfold q T cm cj
  group

theorem rA (x y : G) :
    cj (A (cj x y) y⁻¹) (D x y) = cj (A x y)⁻¹ ((q x y)⁻¹ * T x y) := by
  rw [A, ← byConj_apply, map_cm, byConj_apply, byConj_apply, rT, rq]
  unfold A cm cj
  group

theorem rA1 (x y : G) :
    ∃ t : G, A1 (cj x y) y⁻¹ = cj (A1 x y)⁻¹ t := by
  let p (u v : G) := u⁻¹ * ((w u v)^2)⁻¹
  have e (u v : G) : A1 u v = cj (A u v) (p u v) := by
    unfold A1 A0 p
    rw [cj_comp]
  refine ⟨(p x y)⁻¹ * ((q x y)⁻¹ * T x y) * (D x y)⁻¹ * p (cj x y) y⁻¹, ?_⟩
  rw [e, e]
  calc
    _ = cj (cj (A (cj x y) y⁻¹) (D x y)) ((D x y)⁻¹ * p (cj x y) y⁻¹) := by
      unfold cj
      group
    _ = _ := by rw [rA]; unfold cj; group

private theorem A1_congr (x y v : G) (e : c x y = c x v) : A1 x y = A1 x v := by
  unfold A1 w k A0 A T q D
  rw [e]

theorem shear (x y : G) : Words.star x (x*y) = Words.star x y := by
  have he : cj x (x*y) = cj x y := by unfold cj; group
  have ec : c x (x*y) = c x y := by unfold c cm; rw [he]
  have er : c (cj x y) (x*y)⁻¹ = c (cj x y) y⁻¹ := by
    rw [← he, rc, ec, he, rc]
  unfold Words.star
  rw [he, A1_congr _ _ _ ec, A1_congr _ _ _ er]

/-! Each correction can be removed at the identity. -/

private theorem mid_conjugates (h : Five G) (a s t : G)
    (e : mid (cj a s) (cj a t) = 1) : a = 1 := by
  apply (cj_one_iff a s).mp
  apply mid_cj h _ (s⁻¹ * t)
  rw [cj_comp, mul_inv_cancel_left]
  exact e

theorem b_of_L (h : Five G) (x y : G) (e : L x y = 1) : b x y = 1 := by
  rw [L, jb h] at e
  exact mid_conjugates h _ _ _ e

theorem z_of_L (h : Five G) (x y : G)
    (e : L x y = 1) (es : L y x = 1) : z x y = 1 := by
  have ez : z x y = (z y x)^2 := mul_inv_eq_one.mp (b_of_L h x y e)
  have esz : z y x = (z x y)^2 := mul_inv_eq_one.mp (b_of_L h y x es)
  rw [esz, fourth h] at ez
  exact no_two h _ ez

theorem U_of_z (h : Five G) (x y : G) (e : z x y = 1) : U x y = 1 := by
  rw [z, iU h] at e
  exact mid_conjugates h _ _ _ e

theorem H_of_U (h : Five G) (x y : G) (e : U x y = 1) : H x y = 1 := by
  rw [U, cj_one_iff, rH] at e
  exact mid_cj h _ _ e

theorem H_of_L (h : Five G) (x y : G)
    (e : L x y = 1) (es : L y x = 1) : H x y = 1 :=
  H_of_U h x y (U_of_z h x y (z_of_L h x y e es))

theorem star_of_H (x y : G) (cen : ∀ a : G, cm a x = 1 → cm a y = 1 → a = 1)
    (e : H x y = 1) (et : H x (x*y) = 1) : Words.star x y = 1 := by
  rw [H, shear] at et
  apply cen
  · have ey : cj (Words.star x y) y = Words.star x y :=
      (inv_mul_eq_one.mp e).symm
    have exy : cj (Words.star x y) (x*y) = Words.star x y :=
      (inv_mul_eq_one.mp et).symm
    rw [cm, inv_mul_eq_one]
    calc
      _ = cj (cj (Words.star x y) y) y⁻¹ := by unfold cj; group
      _ = cj (cj (Words.star x y) (x*y)) y⁻¹ := by rw [ey, exy]
      _ = _ := by unfold cj; group
  · exact e

theorem A_of_star (h : Five G) (x y : G) (e : Words.star x y = 1) :
    A x y = 1 := by
  obtain ⟨t, ht⟩ := rA1 x y
  rw [Words.star, mul_inv_eq_one, ht] at e
  have e₁ : (A1 x y)⁻¹ = 1 := by
    apply inv_cj h _ t
    rw [inv_inv, ← e]
  rw [inv_eq_one, A1, cj_one_iff, A0, cj_one_iff] at e₁
  exact e₁

/-- Only four evaluations are used, so no freeness assumption is needed. -/
theorem recover (h : Five G) (x y : G)
    (cen : ∀ a : G, cm a x = 1 → cm a y = 1 → a = 1)
    (hL : L x y = 1) (hs : L y x = 1)
    (ht : L x (x*y) = 1) (hst : L (x*y) x = 1) : A x y = 1 :=
  A_of_star h x y (star_of_H x y cen
    (H_of_L h x y hL hs) (H_of_L h x (x*y) ht hst))

theorem H_of_A (x y : G) (e : A x y = 1) : H x y = 1 := by
  obtain ⟨t, ht⟩ := rA1 x y
  have e₁ : A1 x y = 1 := by
    rw [A1, cj_one_iff, A0, cj_one_iff, e]
  rw [H, Words.star, ht, e₁]
  simp [cm, cj]

theorem z_of_A (h : Five G) (x y : G) (e : A x y = 1) : z x y = 1 := by
  have eu : U x y = 1 := by
    rw [U, cj_one_iff, rH, H_of_A x y e]
    simp [mid, cj]
  rw [z, iU h, eu]
  simp [mid, cj]

theorem L_of_A (h : Five G) (x y : G)
    (e : A x y = 1) (es : A y x = 1) : L x y = 1 := by
  rw [L, jb h]
  have eb : b x y = 1 := by
    rw [b, z_of_A h x y e, z_of_A h y x es]
    simp
  rw [eb]
  simp [mid, cj]

/-- At marked generators of a centerless group of exponent dividing five,
the swap and shear turn the four evaluations above into a single test. -/
theorem L_iff_A (h : Five G) (x y : G)
    (cen : ∀ a : G, cm a x = 1 → cm a y = 1 → a = 1)
    (s t : G →* G) (sx : s x = y) (sy : s y = x) (tx : t x = x) (ty : t y = x*y) :
    L x y = 1 ↔ A x y = 1 := by
  constructor
  · intro e
    have es := congrArg s e
    rw [map_L, sx, sy, map_one] at es
    have et := congrArg t e
    rw [map_L, tx, ty, map_one] at et
    have ets := congrArg t es
    rw [map_L, ty, tx, map_one] at ets
    exact recover h x y cen e es et ets
  · intro e
    have es := congrArg s e
    rw [map_A, sx, sy, map_one] at es
    exact L_of_A h x y e es

end Burnside.Input

end Burnside5
