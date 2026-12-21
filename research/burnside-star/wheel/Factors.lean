-- codex-2f29
import Substitution

namespace Burnside5.Burnside.Last.Wheel
open Subgroup
variable {G : Type} [Group G]

def ad (u v : G) := u * v * u⁻¹
def bracket (a y : G) := a * y * a⁻¹ * y⁻¹

private theorem factor {a b c d e : G}
    (h₁ : a*c*e*b*d = 1) (h₂ : a*e*d*c*b = 1) :
    b⁻¹*d = ad (a*d) (a*c*(c*b)⁻¹) *
      ad (a*d*c*b) (e*b*(b*a)⁻¹) * ad d⁻¹ (d*a*(a*e)⁻¹) := by
  have p : ad (a*d) (a*c*(c*b)⁻¹) * ad (a*d*c*b) (e*b*(b*a)⁻¹) =
      (a*d*c*b*b)⁻¹ := by
    calc
      _ = a*d*(a*c*e*b*d)*(a*d)⁻¹*(a*d*c*b*b)⁻¹ := by unfold ad; group
      _ = _ := by rw [h₁]; group
  have q : ad d⁻¹ (d*a*(a*e)⁻¹) = a*d*c*b*d := by
    calc
      _ = a*d*c*b*d*d⁻¹*(a*e*d*c*b)⁻¹*d := by unfold ad; group
      _ = _ := by rw [h₂]; group
  rw [p,q]
  group

def target (a t : G) := t^2 * a * t⁻¹
def rowB (a t : G) := t*a*t⁻¹
def rowC (a t : G) := t*rowB a t*t⁻¹
def rowD (a t : G) := t⁻¹*(t⁻¹*a*t)*t

def left (a t : G) := a * rowD a t
def middle (a t : G) := a * rowD a t * rowC a t * rowB a t * t⁻¹
def right (a t : G) := (rowD a t)⁻¹ * (t^2)⁻¹

/-- Only three fifth powers are used. All three conjugates have positive sign. -/
theorem three_conjugates (a t : G) (ht : t^5 = 1) (h₂ : (a*t^2)^5 = 1)
    (h₄ : (a*t⁻¹)^5 = 1) :
    let y := target a t
    let w := bracket a y
    y⁻¹ * (t⁻¹ * a * t^2) = ad (left a t) w * ad (middle a t) w * ad (right a t) w := by
  let b := rowB a t
  let c := rowC a t
  let e := t⁻¹*a*t
  let d := rowD a t
  have r : t⁻¹ * t⁻¹ * t⁻¹ = t ^ 2 := by
    calc
      _ = (t ^ 5)⁻¹ * t^2 := by group
      _ = _ := by rw [ht]; simp
  have rp : t * t * t = t⁻¹ * t⁻¹ := by
    calc
      _ = t ^ 5 * t⁻¹ * t⁻¹ := by simp only [pow_succ,pow_zero,one_mul]; group
      _ = _ := by rw [ht]; simp
  have norm₁ : a*c*e*b*d = 1 := by
    calc
      _ = a * t^2 * a * (t⁻¹*t⁻¹*t⁻¹) * a * t^2 * a * (t⁻¹*t⁻¹*t⁻¹) * a * t^2 := by
        unfold c b d e rowC rowB rowD
        simp only [sq]
        group
      _ = (a*t^2)^5 := by rw [r]; simp only [pow_succ,pow_zero,one_mul,mul_assoc]
      _ = 1 := h₂
  have norm₂ : a*e*d*c*b = 1 := by
    calc
      _ = a * t⁻¹ * a * t⁻¹ * a * (t*t*t) * t * a * t⁻¹ * a * t⁻¹ := by
        unfold e d c b rowC rowB rowD
        group
      _ = (a*t⁻¹)^5 := by rw [rp]; simp only [pow_succ,pow_zero,one_mul]; group
      _ = 1 := h₄
  have f := factor norm₁ norm₂
  let w := bracket a (target a t)
  have f₁ : a*c*(c*b)⁻¹ = w := by unfold c b w bracket target rowC rowB; simp only [sq]; group
  have f₂ : e*b*(b*a)⁻¹ = ad t⁻¹ w := by unfold b e w bracket target ad rowB; simp only [sq]; group
  have f₃ : d*a*(a*e)⁻¹ = ad (t^2)⁻¹ w := by unfold d e w bracket target ad rowD; simp only [sq]; group
  have l : (target a t)⁻¹ * (t⁻¹ * a * t^2) = b⁻¹*d := by unfold target b d rowB rowD; simp only [sq]; group
  rw [f₁,f₂,f₃] at f
  change _ = ad _ w * ad _ w * ad _ w
  rw [l,f]
  change ad (a*d) w * ad (a*d*c*b) (ad t⁻¹ w) * ad d⁻¹ (ad (t^2)⁻¹ w) =
    ad (a*d) w * ad (a*d*c*b*t⁻¹) w * ad (d⁻¹*(t^2)⁻¹) w
  unfold ad
  group

def test (a t : G) (H : Subgroup G) : Prop :=
  ∀ g ∈ ({left a t, middle a t, right a t} : Set G),
    ad g (bracket a (target a t)) ∈ H

theorem test_iff (h : Five G) (a t : G) (H : Subgroup G)
    (ha : a ∈ H) (hy : target a t ∈ H) : test a t H ↔ t ∈ H := by
  constructor
  · intro ht
    have e := H.mul_mem (H.mul_mem (ht (left a t) (by simp))
      (ht (middle a t) (by simp))) (ht (right a t) (by simp))
    rw [← three_conjugates a t (h _) (h _) (h _)] at e
    have z := H.mul_mem (H.mul_mem (H.mul_mem hy e) hy) ha
    rw [mul_inv_cancel_left] at z
    have cube : (t⁻¹ * a)^3 = t⁻¹ * a * t^2 * target a t * a := by
      unfold target
      calc
        _ = t⁻¹*a*t^5*t⁻¹*a*t⁻¹*a := by rw [h]; simp only [pow_succ,pow_zero,one_mul]; group
        _ = _ := by simp only [pow_succ,pow_zero,one_mul]; group
    rw [← cube] at z
    have u := H.pow_mem z 2
    rw [← pow_mul, show 3*2 = 5+1 by decide, pow_succ, h, one_mul] at u
    simpa only [mul_inv_cancel_right,inv_inv] using H.inv_mem (H.mul_mem u (H.inv_mem ha))
  · intro ht g hg
    have hd : rowD a t ∈ H :=
      H.mul_mem (H.mul_mem (H.inv_mem ht) (H.mul_mem (H.mul_mem (H.inv_mem ht) ha) ht)) ht
    have hl := H.mul_mem ha hd
    have hb : rowB a t ∈ H := H.mul_mem (H.mul_mem ht ha) (H.inv_mem ht)
    have hc : rowC a t ∈ H := H.mul_mem (H.mul_mem ht hb) (H.inv_mem ht)
    have m : g ∈ H := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · exact hl
      · exact H.mul_mem (H.mul_mem (H.mul_mem hl hc) hb) (H.inv_mem ht)
      · exact H.mul_mem (H.inv_mem hd) (H.inv_mem (H.pow_mem ht 2))
    have hw := H.mul_mem (H.mul_mem (H.mul_mem ha hy) (H.inv_mem ha)) (H.inv_mem hy)
    exact H.mul_mem (H.mul_mem m hw) (H.inv_mem m)

open Free in
theorem ordinary_test : test y (x * y⁻¹) D ↔ x ∈ D := by
  have hb : y ∈ D := subset_closure (by simp)
  have he : target y (x * y⁻¹) = step y x := by unfold step target; rw [sq]; group
  have hs : target y (x * y⁻¹) ∈ D := by rw [he]; exact subset_closure (by simp)
  rw [test_iff five y _ D hb hs]
  constructor
  · intro hm
    simpa only [inv_mul_cancel_right] using D.mul_mem hm hb
  · exact fun hm => D.mul_mem hm (D.inv_mem hb)

#print axioms ordinary_test
#print axioms three_conjugates
#print axioms test_iff
end Burnside5.Burnside.Last.Wheel
