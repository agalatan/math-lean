-- burnside-5/Burnside5/Core/CommutingShifts.lean
import Burnside5.Core.FibonacciOrbit

namespace Burnside5.Burnside.CommutingShifts
open Subgroup Triangle
variable {G : Type*} [Group G] {D : Subgroup G} {x y t : G}

private def r (t x : G) (i : ℕ) := cj x (t^i)

private theorem norm (h : Five G) (x t : G) :
    r t x 4 * r t x 3 * r t x 2 * r t x 1 * x = 1 := by
  calc
    _ = (t^5)⁻¹ * (t*x)^5 := by
      unfold r cj
      simp only [pow_succ, pow_zero, one_mul]
      group
    _ = 1 := by rw [h,h,inv_one,one_mul]

private theorem same (h : Five G) (e : Commute x (cj x t))
    (i j : ℕ) (hi : i < 5) (hj : j < 5) : Commute (r t x i) (r t x j) := by
  have mem (k : ℕ) (hk : k < 5) : r t x k ∈ Normalizer.N t x := by
    apply subset_closure
    interval_cases k <;> simp [r,Normalizer.b,Normalizer.c,Normalizer.f,Normalizer.e,cj]
  exact congrArg (Normalizer.N t x).subtype (isMulCommutative_iff.mp
    (Fibonacci.commuting_row h e) ⟨_,mem i hi⟩ ⟨_,mem j hj⟩)

private theorem flipProduct {u v : G} (p : Commute x u) (q : Commute y v)
    (e : Commute (x*y⁻¹) (u*v⁻¹)) : cm u y = cm x v := by
  calc
    _ = u⁻¹*x⁻¹ * (x*y⁻¹*(u*v⁻¹)) * (v*y) := by unfold cm cj;group
    _ = u⁻¹*x⁻¹ * (u*v⁻¹*(x*y⁻¹)) * (v*y) := by rw [e.eq]
    _ = x⁻¹*u⁻¹ * (u*v⁻¹*(x*y⁻¹)) * (y*v) := by rw [p.inv_left.inv_right.symm.eq,q.symm.eq]
    _ = _ := by unfold cm cj;group

private theorem flipPair (h : Five G)
    (adj : ∀ a ∈ D, ∀ b ∈ D, Commute a (cj b t))
    (hx : x ∈ D) (hy : y ∈ D) (i : ℕ) (hi : i < 5) :
    cm (r t x i) y = cm x (r t y i) := by
  have f (z : G) (hz : z ∈ D) : Commute z (r t z i) := by
    simpa only [r,pow_zero,cj,inv_one,one_mul,mul_one] using
      same h (adj z hz z hz) 0 i (by decide) hi
  apply flipProduct (f x hx) (f y hy)
  rw [show r t x i * (r t y i)⁻¹ = r t (x*y⁻¹) i by unfold r cj;group]
  exact f _ (D.mul_mem hx (D.inv_mem hy))

private theorem fixed {u v : G} (e : cm u y = cm x v)
    (e' : cm (u*u) y = cm (x*x) v) : Commute (cm x v) (u*x⁻¹) := by
  rw [cm_mul_left,cm_mul_left,e] at e'
  have f := mul_right_cancel e'
  have g : cj (cm x v) (u*x⁻¹) = cm x v := by
    rw [show cj (cm x v) (u*x⁻¹) = cj (cj (cm x v) u) x⁻¹ by unfold cj;group,f]
    unfold cj
    group
  exact cm_one_iff.mp (by rw [cm,g,inv_mul_cancel])

private theorem isolate (h : Five G) {z u : G}
    (v : Commute z (u*x⁻¹)) (w : Commute z (u*x)) : Commute z x := by
  have f : (u*x⁻¹)⁻¹ * (u*x) = x^2 := by rw [pow_two];group
  have g := v.inv_right.mul_right w
  rw [f] at g
  have q := g.pow_right 3
  rwa [← pow_mul,show 2*3=5+1 by decide,pow_succ,h,one_mul] at q

private theorem next (p : Commute x (cj y t)) (i : ℕ) :
    Commute (r t x i) (r t y (i+1)) := by
  have g := cj_comm p (t^i)
  rwa [show cj (cj y t) (t^i) = r t y (i+1) by rw [r,pow_succ']; unfold cj;group] at g

private theorem last (h : Five G) (p : Commute x (cj y t)) :
    Commute (r t x 4) y := by
  have g := next p 4
  rwa [show r t y (4+1) = y by rw [r,h];simp [cj]] at g

private theorem cross (h : Five G)
    (adj : ∀ a ∈ D, ∀ b ∈ D, Commute a (cj b t))
    (hx : x ∈ D) (hy : y ∈ D) (i : ℕ) (hi : i = 2 ∨ i = 3) :
    Commute x (cm x (r t y i)) := by
  have ih : i < 5 := by omega
  have e := flipPair h adj hx hy i ih
  have f := flipPair h adj (D.mul_mem hx hx) hy i ih
  rw [show r t (x*x) i = r t x i * r t x i by unfold r cj;group] at f
  have s := same h (adj x hx x hx)
  have f1 : Commute (r t x 1) y := by
    simpa only [r,pow_one] using (adj y hy x hx).symm
  have f4 := last h (adj x hx y hy)
  have g1 := comm_cm (s 1 i (by decide) ih) f1
  have g4 := comm_cm (s 4 i (by decide) ih) f4
  rw [e] at g1 g4
  refine (isolate h (fixed e f) ?_).symm
  have n := norm h x t
  rcases hi with rfl|rfl
  · have g3 := comm_cm (show Commute (r t x 3) x by
      simpa only [r,pow_zero,cj,inv_one,one_mul,mul_one] using
        s 3 0 (by decide) (by decide)) (next (adj y hy x hx) 2).symm
    rw [mul_assoc (r t x 4 * _), (s 2 1 (by decide) (by decide)).eq,← mul_assoc,
        mul_assoc _ (r t x 2)] at n
    rw [eq_inv_of_mul_eq_one_right n]
    exact ((g4.mul_left g3).mul_left g1).inv_left.symm
  · have g2 := comm_cm (show Commute (r t x 2) x by
      simpa only [r,pow_zero,cj,inv_one,one_mul,mul_one] using
        s 2 0 (by decide) (by decide)) (next (adj x hx y hy) 2)
    rw [mul_assoc (r t x 4) _ (r t x 2),(s 3 2 (by decide) (by decide)).eq,← mul_assoc,
      mul_assoc (r t x 4 * _), (s 3 1 (by decide) (by decide)).eq,← mul_assoc,
      mul_assoc _ (r t x 3)] at n
    rw [eq_inv_of_mul_eq_one_right n]
    exact ((g4.mul_left g2).mul_left g1).inv_left.symm

private theorem cm_prod (u v w : G) (h : Commute (cm u v) w) :
    cm u (v*w) = cm u w * cm u v := by
  calc
    _ = cm u w * cj (cm u v) w := by unfold cm cj;group
    _ = _ := by rw [cj_fix h]

/-- If a subgroup commutes with one translate, the commutator of any pair
in it commutes with the first entry. -/
theorem engel (h : Five G) (D : Subgroup G) (t : G)
    (adj : ∀ a ∈ D, ∀ b ∈ D, Commute a (cj b t))
    (x : G) (hx : x ∈ D) (y : G) (hy : y ∈ D) : Commute x (cm x y) := by
  have n : r t y 4 * r t y 3 * r t y 2 * r t y 1 = y⁻¹ :=
    eq_inv_of_mul_eq_one_left (norm h y t)
  have f1 : Commute x (r t y 1) := by simpa only [r,pow_one] using adj x hx y hy
  have f4 := (last h (adj y hy x hx)).symm
  have s := same h (adj y hy y hy)
  have m : Commute (cm x (r t y 3)) (r t y 2) := by
    rw [← flipPair h adj hx hy 3 (by decide)]
    exact (comm_cm (next (adj y hy x hx) 2)
      (show Commute (r t y 2) y by
        simpa only [r,pow_zero,cj,inv_one,one_mul,mul_one] using s 2 0 (by decide) (by decide))).symm
  have f := (comm_cm f1.symm (s 1 3 (by decide) (by decide))).symm
  have g := (comm_cm f1.symm (s 1 2 (by decide) (by decide))).symm
  have z : cm x (r t y 4 * r t y 3) = cm x (r t y 3) := by
    rw [cm_prod x _ _ (by rw [cm_one_iff.mpr f4];exact Commute.one_left _),
      cm_one_iff.mpr f4,mul_one]
  have e : cm x (r t y 4 * r t y 3 * r t y 2) =
      cm x (r t y 2) * cm x (r t y 3) := by
    rw [cm_prod x _ _ (by rw [z];exact m),z]
  have u : Commute x (cm x y⁻¹) := by
    rw [← n,cm_prod x _ _ (by rw [e];exact g.mul_left f),e,cm_one_iff.mpr f1,one_mul]
    exact (cross h adj hx hy 2 (.inl rfl)).mul_right (cross h adj hx hy 3 (.inr rfl))
  have v := (Commute.refl x).mul_right u
  rw [cm,mul_inv_cancel_left] at v
  have w := (cj_comm v y).symm
  rw [show cj (cj x y⁻¹) y = x by unfold cj;group] at w
  exact (Commute.refl x).inv_right.mul_right w

theorem pair (h : Five G) (D : Subgroup G) (t : G)
    (adj : ∀ a ∈ D, ∀ b ∈ D, Commute a (cj b t))
    (x : G) (hx : x ∈ D) (y : G) (hy : y ∈ D) :
    Finite (closure ({x,y} : Set G)) := by
  apply Fibonacci.finite_pair h
  have u := (Commute.refl x).mul_right (engel h D t adj x hx y hy)
  rwa [cm,mul_inv_cancel_left] at u

end Burnside5.Burnside.CommutingShifts
