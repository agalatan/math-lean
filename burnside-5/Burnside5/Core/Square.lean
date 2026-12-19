-- Burnside5/Core/Square.lean
import Burnside5.Core.Base
import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries

namespace Burnside5

/-! The three overlapping squares and the successive centralizers of
    [[c,c^x],c^y], [c,c^x], and c.  The ambient group here is B/C. -/

namespace Burnside.Square
open scoped commutatorElement

variable {G : Type*} [Group G] {x y : G}

/-- Only three generator substitutions are needed in the quotient. -/
structure Lifts (x y : G) : Prop where
  swap : ∃ f : G →* G, f x = y ∧ f y = x
  invert : ∃ f : G →* G, f x = x⁻¹ ∧ f y = y
  shear : ∃ f : G →* G, f x = x ∧ f y = x * y

/-- The subgroup on the four vertices of the first square. -/
def squareSubgroup (x y : G) : Subgroup G :=
  Subgroup.closure {cm x y, cj (cm x y) x, cj (cm x y) y, cj (cm x y) (x * y)}

/-- The union of the vertices of the three squares. -/
def six (x y : G) : Set G :=
  {cm x y, cj (cm x y) x, cj (cm x y) y, cj (cm x y) (x * y),
    cj (cm x y) (x⁻¹ * y), cj (cm x y) (y⁻¹ * x)}

private theorem cm_eq_commutator (a b : G) : cm a b = ⁅a⁻¹, b⁻¹⁆ := by
  rw [commutatorElement_def]
  simp [cm, cj, mul_assoc]

theorem cm_eq_one {a b : G} : cm a b = 1 ↔ Commute a b := by
  rw [cm_eq_commutator, commutatorElement_eq_one_iff_commute,
    Commute.inv_left_iff, Commute.inv_right_iff]

private theorem map_cm (f : G →* G) (a b : G) : f (cm a b) = cm (f a) (f b) := by
  simp [cm, cj]

private theorem map_cj (f : G →* G) (a b : G) : f (cj a b) = cj (f a) (f b) := by
  simp [cj]

private theorem swap_cm (a b : G) : cm b a = (cm a b)⁻¹ := by
  unfold cm cj
  group

private theorem inv_cj (a b : G) : cj a⁻¹ b = (cj a b)⁻¹ := by
  unfold cj
  group

private theorem plus_cm (a b : G) : cm a (a * b) = cm a b := by
  unfold cm cj
  group

private theorem minus_cm (a b : G) : cm a (a⁻¹ * b) = cm a b := by
  unfold cm cj
  group

private theorem Lifts.negative (s : Lifts x y) :
    ∃ f : G →* G, f x = x ∧ f y = x⁻¹ * y := by
  obtain ⟨i, ix, iy⟩ := s.invert
  obtain ⟨f, fx, fy⟩ := s.shear
  exact ⟨i.comp (f.comp i), by simp [ix, fx], by simp [iy, fy, ix]⟩

private theorem Lifts.reflect (s : Lifts x y) :
    ∃ f : G →* G, f x = cj x y ∧ f y = y⁻¹ := by
  obtain ⟨i, ix, iy⟩ := s.invert
  obtain ⟨u, ux, uy⟩ := s.swap
  refine ⟨(MulAut.conj y⁻¹).toMonoidHom.comp (u.comp (i.comp u)), ?_, ?_⟩
  · simp [ux, uy, iy, cj]
  · simp [ux, uy, ix]

private theorem cm_step {H : Subgroup G} {n : ℕ} {a b : G}
    (ha : a ∈ H.lowerCentralSeries n) (hb : b ∈ H) :
    cm a b ∈ H.lowerCentralSeries (n+1) := by
  rw [Subgroup.lowerCentralSeries_succ, cm_eq_commutator]
  exact Subgroup.commutator_mem_commutator ((H.lowerCentralSeries n).inv_mem ha) (H.inv_mem hb)

/-- A fourfold commutator vanishes in a subgroup of class at most three. -/
theorem fourfold {H : Subgroup G} (h : H.lowerCentralSeries 3 = ⊥) {a b c d : G}
    (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) (hd : d ∈ H) :
    Commute (cm (cm a b) c) d := by
  have ha0 : a ∈ H.lowerCentralSeries 0 := ha
  have ht := cm_step (cm_step (cm_step ha0 hb) hc) hd
  rw [h, Subgroup.mem_bot] at ht
  exact cm_eq_one.mp ht

private theorem vertices (x y : G) :
    cm x y ∈ squareSubgroup x y ∧
    cj (cm x y) x ∈ squareSubgroup x y ∧
    cj (cm x y) y ∈ squareSubgroup x y ∧
    cj (cm x y) (x * y) ∈ squareSubgroup x y := by
  unfold squareSubgroup
  exact ⟨Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp),
    Subgroup.subset_closure (by simp), Subgroup.subset_closure (by simp)⟩

private theorem map_vertices (x y : G) (f : G →* G) :
    f (cm x y) ∈ (squareSubgroup x y).map f ∧
    f (cj (cm x y) x) ∈ (squareSubgroup x y).map f ∧
    f (cj (cm x y) y) ∈ (squareSubgroup x y).map f ∧
    f (cj (cm x y) (x * y)) ∈ (squareSubgroup x y).map f := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := vertices x y
  exact ⟨Subgroup.mem_map_of_mem f h₁, Subgroup.mem_map_of_mem f h₂,
    Subgroup.mem_map_of_mem f h₃, Subgroup.mem_map_of_mem f h₄⟩

private theorem image_class {H : Subgroup G} (h : H.lowerCentralSeries 3 = ⊥)
    (f : G →* G) : (H.map f).lowerCentralSeries 3 = ⊥ := by
  rw [← Subgroup.map_lowerCentralSeries, h, Subgroup.map_bot]

/-- Passing from the six vertices to the full subgroup they generate. -/
theorem six_centralize {z : G}
    (h₁ : Commute z (cm x y)) (h₂ : Commute z (cj (cm x y) x))
    (h₃ : Commute z (cj (cm x y) y)) (h₄ : Commute z (cj (cm x y) (x*y)))
    (h₅ : Commute z (cj (cm x y) (x⁻¹*y))) (h₆ : Commute z (cj (cm x y) (y⁻¹*x))) :
    ∀ h ∈ Subgroup.closure (six x y), cm z h = 1 := by
  have hs : Subgroup.closure (six x y) ≤ Subgroup.centralizer ({z} : Set G) := by
    refine (Subgroup.closure_le _).mpr ?_
    intro a ha
    apply Subgroup.mem_centralizer_iff.mpr
    intro w hw
    obtain rfl : w = z := Set.mem_singleton_iff.mp hw
    simp only [six, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h₁.eq
    · exact h₂.eq
    · exact h₃.eq
    · exact h₄.eq
    · exact h₅.eq
    · exact h₆.eq
  intro h hh
  exact cm_eq_one.mpr (Subgroup.mem_centralizer_iff.mp (hs hh) z rfl)

/-- First application of the centralizer hypothesis, using all three squares. -/
theorem first_step (s : Lifts x y) (hS : (squareSubgroup x y).lowerCentralSeries 3 = ⊥)
    (hcent : ∀ z, (∀ h ∈ Subgroup.closure (six x y), cm z h = 1) → z = 1) :
    Commute (cm (cm x y) (cj (cm x y) x)) (cj (cm x y) y) := by
  obtain ⟨ha,hb,hd,he⟩ := vertices x y
  obtain ⟨m, mx, my⟩ := s.negative
  obtain ⟨p, px, py⟩ := s.swap
  apply cm_eq_one.mp
  apply hcent
  refine six_centralize (fourfold hS ha hb hd ha) (fourfold hS ha hb hd hb)
    (fourfold hS ha hb hd hd) (fourfold hS ha hb hd he) ?_ ?_
  · have hm := map_vertices x y m
    simp only [map_cm, map_cj, mx, my, map_mul, minus_cm, mul_inv_cancel_left] at hm
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hm
    exact fourfold (image_class hS m) h₁ h₂ h₄ h₃
  · have hp := map_vertices x y (p.comp m)
    simp only [MonoidHom.comp_apply, map_cm, map_cj, mx, my, map_mul, minus_cm,
      mul_inv_cancel_left, px, py, map_inv, swap_cm x y, inv_cj] at hp
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hp
    exact fourfold (image_class hS (p.comp m))
      (((Subgroup.inv_mem_iff _)).mp h₁) (((Subgroup.inv_mem_iff _)).mp h₄)
      (((Subgroup.inv_mem_iff _)).mp h₂) (((Subgroup.inv_mem_iff _)).mp h₃)

private theorem unflip {a b : G} (h : Commute (cm a⁻¹ b⁻¹) a⁻¹) :
    Commute (cm a b) a := by
  have hc := (Commute.inv_right_iff.mp h).map (MulAut.conj (b*a)⁻¹)
  have f : (MulAut.conj (b*a)⁻¹) (cm a⁻¹ b⁻¹) = cm a b := by
    rw [MulAut.conj_apply]
    unfold cm cj
    group
  have g : (MulAut.conj (b*a)⁻¹) a = cm a b * a := by
    rw [MulAut.conj_apply]
    unfold cm cj
    group
  rw [f,g] at hc
  change cm a b * (cm a b * a) = (cm a b * a) * cm a b at hc
  rw [mul_assoc (cm a b) a] at hc
  exact mul_left_cancel hc

/-- Inverting x and conjugating by its square interchanges the endpoints,
    inverting both.  A one-sided commutation relation then gives the other. -/
theorem other_endpoint (s : Lifts x y)
    (ha : Commute (cm (cm x y) (cj (cm x y) x)) (cm x y)) :
    Commute (cm (cm x y) (cj (cm x y) x)) (cj (cm x y) x) := by
  obtain ⟨i, ix, iy⟩ := s.invert
  let f := (MulAut.conj (x^2)⁻¹).toMonoidHom.comp i
  have hf : f (cm x y) = (cj (cm x y) x)⁻¹ := by
    simp only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      map_cm, ix, iy]
    unfold cm cj
    group
  have hg : f (cj (cm x y) x) = (cm x y)⁻¹ := by
    simp only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      map_cj, map_cm, ix, iy]
    unfold cm cj
    group
  have hh := ha.map f
  rw [map_cm, hf, hg] at hh
  have h := unflip hh
  rw [swap_cm (cm x y) (cj (cm x y) x), Commute.inv_left_iff] at h
  exact h

private theorem reflect_T (s : Lifts x y)
    (hb : Commute (cm (cm x y) (cj (cm x y) x)) (cj (cm x y) x))
    (hd : Commute (cm (cm x y) (cj (cm x y) x)) (cj (cm x y) y)) :
    Commute (cm (cm x y) (cj (cm x y) x)) (cj (cm x y) y⁻¹) := by
  obtain ⟨f, fx, fy⟩ := s.reflect
  have hf : f (cm x y) = (cm x y)⁻¹ := by
    rw [map_cm, fx, fy]
    unfold cm cj
    group
  have ht : f (cm (cm x y) (cj (cm x y) x)) = cm (cm x y) (cj (cm x y) x) := by
    rw [map_cm, map_cj, fx, hf]
    calc
      _ = cj (cm (cm x y) (cj (cm x y) x)) (cj (cm x y) x)⁻¹ := by
        unfold cm cj
        group
      _ = _ := by
        rw [cj, inv_inv, ← hb.eq, mul_assoc, mul_inv_cancel, mul_one]
  have h := hd.map f
  rw [ht, map_cj, hf, fy, inv_cj, Commute.inv_right_iff] at h
  exact h

/-- Once T commutes with the three shared vertices the shears and the
    reflection supply the other vertices, so T is trivial. -/
theorem second_step (s : Lifts x y)
    (ha : Commute (cm (cm x y) (cj (cm x y) x)) (cm x y))
    (hd : Commute (cm (cm x y) (cj (cm x y) x)) (cj (cm x y) y))
    (hcent : ∀ z, (∀ h ∈ Subgroup.closure (six x y), cm z h = 1) → z = 1) :
    Commute (cm x y) (cj (cm x y) x) := by
  have hb := other_endpoint s ha
  have hr := reflect_T s hb hd
  obtain ⟨p, px, py⟩ := s.shear
  obtain ⟨m, mx, my⟩ := s.negative
  apply cm_eq_one.mp
  apply hcent
  refine six_centralize ha hb hd ?_ ?_ ?_
  · simpa only [map_cm, map_cj, px, py, plus_cm] using hd.map p
  · simpa only [map_cm, map_cj, mx, my, minus_cm] using hd.map m
  · simpa only [map_cm, map_cj, mx, my, minus_cm, map_inv, mul_inv_rev, inv_inv]
      using hr.map m

/-- The third centralizer argument uses only the swap and the two shears. -/
theorem third_step (s : Lifts x y)
    (hb : Commute (cm x y) (cj (cm x y) x))
    (hcent : ∀ z, (∀ h ∈ Subgroup.closure (six x y), cm z h = 1) → z = 1) :
    cm x y = 1 := by
  obtain ⟨p, px, py⟩ := s.shear
  obtain ⟨m, mx, my⟩ := s.negative
  obtain ⟨w, wx, wy⟩ := s.swap
  have hd : Commute (cm x y) (cj (cm x y) y) := by
    simpa only [map_cj, map_cm, wx, wy, swap_cm x y, inv_cj,
      Commute.inv_left_iff, Commute.inv_right_iff] using hb.map w
  have hg : Commute (cm x y) (cj (cm x y) (x⁻¹ * y)) := by
    simpa only [map_cm, map_cj, mx, my, minus_cm] using hd.map m
  apply hcent
  refine six_centralize (Commute.refl _) hb hd ?_ hg ?_
  · simpa only [map_cm, map_cj, px, py, plus_cm] using hd.map p
  · simpa only [map_cj, map_cm, wx, wy, swap_cm x y, inv_cj, map_mul, map_inv,
      Commute.inv_left_iff, Commute.inv_right_iff] using hg.map w

/-- Under the class-three bound and the centralizer criterion, the single
    endpoint relation forces the generators to commute. -/
theorem finish (lifts : Lifts x y) (hS : (squareSubgroup x y).lowerCentralSeries 3 = ⊥)
    (hA : cm (cm (cm x y) (cj (cm x y) x)) (cm x y) = 1)
    (hcent : ∀ z, (∀ h ∈ Subgroup.closure (six x y), cm z h = 1) → z = 1) :
    cm x y = 1 :=
  third_step lifts (second_step lifts (cm_eq_one.mp hA) (first_step lifts hS hcent) hcent) hcent

end Burnside.Square

end Burnside5
