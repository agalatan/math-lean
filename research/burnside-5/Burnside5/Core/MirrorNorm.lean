-- Burnside5/Core/MirrorNorm.lean
import Burnside5.Core.Mirror

namespace Burnside5

/-! An elementary four-commutation test via the norm. -/
namespace Burnside.Mirror
open Subgroup
variable {G : Type*} [Group G] {a b u v y : G}

theorem nest (x a b : G) : cj (cj x a) b = cj x (a*b) := by
  unfold cj; group

theorem distribute (x a b : G) : cj (x*a) b = cj x b * cj a b := by
  unfold cj; group

theorem back (h : Commute a (cj b y)) : Commute b (cj a y⁻¹) := by
  have t := Triangle.cj_comm h.symm y⁻¹
  simpa only [nest,mul_inv_cancel,show cj b 1 = b by simp [cj]] using t

private def L (a y : G) := cj a (y^2) * cj a (y^3)

private theorem norm (h : Five G) (a y : G) :
    a * cj a y * L a y * cj a y⁻¹ = 1 := by
  have e : y⁻¹ = y^4 := (eq_inv_of_mul_eq_one_left (show y^4 * y = 1 by
    rw [← pow_succ,h])).symm
  calc
    _ = a * cj a y * L a y * cj a (y^4) := by rw [e]
    _ = (a*y⁻¹)^5*y^5 := by
      unfold L cj
      simp only [pow_succ,pow_zero,one_mul]
      group
    _ = 1 := by rw [h,h,one_mul]

private theorem central (h : Five G) (ha : Commute a (cj a y))
    (p : Commute u (cj a y)) (q : Commute a (cj u y)) : Commute u (a * L a y) := by
  have e := norm h a y
  rw [ha.eq,mul_assoc (cj a y) a] at e
  have r : a * L a y = (cj a y)⁻¹ * (cj a y⁻¹)⁻¹ := by
    rw [← eq_inv_of_mul_eq_one_left e,inv_mul_cancel_left]
  rw [r]
  exact p.inv_right.mul_right (back q).inv_right

private theorem action (h : Five G) (ha : Commute a (cj a y))
    (p : Commute u (cj a y)) (q : Commute a (cj u y)) :
    cj u (L a y) = cj u a⁻¹ := by
  have t : Commute a (L a y) := by
    have e := (central h ha ha ha).eq
    rw [mul_assoc a (L a y)] at e
    exact mul_left_cancel e
  have e := Triangle.cj_fix (central h ha p q)
  rw [t.eq] at e
  calc
    _ = cj (cj u (L a y * a)) a⁻¹ := by rw [nest,mul_inv_cancel_right]
    _ = _ := by rw [e]

private theorem split (h : Commute v (cj u y)) : L (u*v) y = L u y * L v y := by
  have t := Triangle.cj_comm h (y^2)
  rw [nest,show y * y^2 = y^3 by rw [← pow_succ']] at t
  unfold L
  rw [distribute,distribute, mul_assoc (cj u (y^2)),← mul_assoc (cj v (y^2)),
    t.eq]
  simp only [mul_assoc]

/-- The four commutations imply that u commutes with its v-translate. -/
theorem four (h : Five G) (p : Commute u (cj u y)) (q : Commute u (cj v y))
    (r : Commute v (cj u y)) (s : Commute v (cj v y)) :
    Commute u (cj u v) := by
  have both : Commute (u*v) (cj (u*v) y) := by
    rw [distribute]
    exact (p.mul_right q).mul_left (r.mul_right s)
  have aux : Commute u (cj (u*v) y) := by rw [distribute]; exact p.mul_right q
  have e := action h both aux (p.mul_left r)
  rw [split r,← nest,action h p p p,Triangle.cj_fix (Commute.refl u).inv_right,
    action h s q r,mul_inv_rev,← nest] at e
  have f : Commute u (cj u v⁻¹) := by
    apply Triangle.cm_one_iff.mp
    have g : cj (cj u v⁻¹) u = cj u v⁻¹ := by
      calc
        _ = cj (cj (cj u v⁻¹) u⁻¹) u := by rw [← e]
        _ = _ := by rw [nest,inv_mul_cancel]; simp [cj]
    rw [Triangle.cm_swap,cm,g,inv_mul_cancel,inv_one]
  simpa only [inv_inv] using back f

theorem four_finite (h : Five G) (p : Commute u (cj u y)) (q : Commute u (cj v y))
    (r : Commute v (cj u y)) (s : Commute v (cj v y)) : F u v :=
  Fibonacci.finite_pair h (four h p q r s)

theorem signed_pair (h : Five G) (w t : G) :
    F (cj w t) (cj w t⁻¹) ↔ F w t := by
  have e : cj w t⁻¹ = cj (cj w t) ((t⁻¹)^2) := by rw [nest,pow_two,mul_inv_cancel_left]
  calc
    _ ↔ F (cj w t) ((t⁻¹)^2) := by rw [e]; exact Single.adjacent h _ _
    _ ↔ F (cj w t) t⁻¹ := second_square h _ _
    _ ↔ F (cj w t) t := second_inverse _ _
    _ ↔ F w t := conjugated _ _

theorem T_shift (x y a : G) (e : Commute x a) : T x (a*y) = T x y := by
  rw [T,T,← nest,Triangle.cj_fix e]

theorem T_symm (x y : G) : T x⁻¹ y = (T x y)⁻¹ := by simp [T,cj,mul_assoc]

theorem shifted {w b x : G} (h : ∀ a : G, Commute x a → Commute w (cj b (a*y))) :
    Commute (cj w (T x y)) (cj b y) ∧ Commute (cj w (T x y)⁻¹) (cj b y) := by
  constructor
  · have e := Triangle.cj_comm (h x⁻¹ (Commute.refl x).inv_right) (T x y)
    rwa [nest,show (x⁻¹*y)*T x y = y by unfold T cj; group] at e
  · have e := Triangle.cj_comm (h x (Commute.refl x)) (T x y)⁻¹
    rwa [nest,show (x*y)*(T x y)⁻¹ = y by unfold T cj; group] at e

/-- An identity evaluated after just four shears and inversions suffices. -/
theorem symmetric (h : Five G) (w : G → G → G)
    (inv : ∀ x y, w x⁻¹ y = w x y ∨ w x⁻¹ y = (w x y)⁻¹)
    (shear : ∀ x y a, Commute x a → w x (a*y) = w x y)
    (law : ∀ x y, test (w x y) (T x y) y = 1) (x y : G) : F (w x y) (T x y) := by
  have pos := shifted (x:=x) (y:=y) (w:=w x y) (b:=cj (w x y) (T x y)) (by
    intro a ha
    have e := Triangle.cm_one_iff.mp (law x (a*y))
    rwa [shear x y a ha,T_shift x y a ha] at e)
  have neg := shifted (x:=x) (y:=y) (w:=w x y) (b:=cj (w x y) (T x y)⁻¹) (by
    intro a ha
    have e := Triangle.cm_one_iff.mp (law x⁻¹ (a*y))
    rw [shear _ _ _ ha.inv_left,T_shift _ _ _ ha.inv_left,T_symm] at e
    rcases inv x y with hi|hi
    · rwa [hi] at e
    · rw [hi,show cj (w x y)⁻¹ (T x y)⁻¹ = (cj (w x y) (T x y)⁻¹)⁻¹ by
             simp [cj,mul_assoc],
           show cj (cj (w x y) (T x y)⁻¹)⁻¹ (a*y) = (cj (cj (w x y) (T x y)⁻¹) (a*y))⁻¹ by
             simp [cj,mul_assoc]] at e
      simpa only [inv_inv] using e.inv_left.inv_right)
  exact (signed_pair h _ _).mp (four_finite h pos.1 neg.1 pos.2 neg.2)

theorem finite_of_law (h : Five G) (law : ∀ x y : G, test (W x y) (T x y) y = 1)
    (x y : G) : F x y :=
  (W_finite h x y).mp (symmetric h W (fun a b => Or.inl (W_symm h a b)) W_shift law _ _)

theorem test_map {H : Type*} [Group H] (f : G →* H) (w t y : G) :
    f (test w t y) = test (f w) (f t) (f y) := by
  simp only [test,cm,cj,map_inv,map_mul]

open Free in
theorem finite_free_of_test (e : test (W x Free.y) (T x Free.y) Free.y = 1) : Finite B := by
  have law (a b : B) : test (W a b) (T a b) b = 1 := by
    have p := congrArg (lift five a b) e
    rw [test_map,W_map,map_one,lift_x,lift_y,
      show lift five a b (T x Free.y) = T a b by simp [T,cj]] at p
    exact p
  have fin := finite_of_law five law x Free.y
  unfold F at fin
  rw [generated] at fin
  exact Finite.of_surjective (⊤ : Subgroup B).subtype (fun g => ⟨⟨g,mem_top g⟩,rfl⟩)

end Burnside.Mirror

end Burnside5
