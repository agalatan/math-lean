-- Burnside5/Core/Fourth.lean
import Burnside5.Core.Triangle
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Group.TypeTags.Basic

namespace Burnside5

namespace Burnside.Triangle
variable {G : Type*} [Group G] {a b c d t : G}

def Z₁ (u : G) : Prop := ∀ v, Commute u v
def Z₂ (u : G) : Prop := ∀ v, Z₁ (cm u v)
def Z₃ (u : G) : Prop := ∀ v, Z₂ (cm u v)
def ClassFour (G : Type*) [Group G] : Prop := ∀ u v : G, Z₃ (cm u v)
def q (a b c d : G) := cm (cm (cm a b) c) d

theorem cm_mul_right (a b c : G) :
    cm a (b*c) = cm a c * cj (cm a b) c := by unfold cm cj; group

theorem Z₁.of (h : Z₁ a) : Z₂ a := by
  intro b c
  rw [cm_one_iff.mpr (h b)]
  exact Commute.one_left _

theorem Z₂.of (h : Z₂ a) : Z₃ a := fun b => (h b).of

theorem Z₂.prod (h : Z₂ a) (b c : G) : cm (a*b) c = cm a c * cm b c := by
  rw [cm_mul_left, cj_fix (h c b)]

theorem Z₂.mul (h : Z₂ a) (k : Z₂ b) : Z₂ (a*b) := by
  intro c d
  rw [h.prod]
  exact (h c d).mul_left (k c d)

theorem Z₂.conj (h : Z₂ a) (b : G) : Z₂ (cj a b) := by
  rw [show cj a b = a * cm a b by unfold cm; group]
  exact h.mul (h b).of

theorem Z₂.cm_conj (h : Z₂ a) (b c : G) : cm (cj a b) c = cm a c := by
  rw [show cj a b = a * cm a b by unfold cm; group, h.prod, cm_one_iff.mpr (h b c),mul_one]

theorem Z₃.prod (h : Z₃ a) (b c d : G) :
    cm (cm (a*b) c) d = cm (cm a c) d * cm (cm b c) d := by
  rw [cm_mul_left, ((h c).conj b).prod, (h c).cm_conj]

theorem Z₃.cm_conj (h : Z₃ a) (b c d : G) :
    cm (cm (cj a b) c) d = cm (cm a c) d := by
  rw [show cj a b = a * cm a b by unfold cm; group, h.prod,
      cm_one_iff.mpr (h b c d),mul_one]

theorem Z₃.conj (h : Z₃ a) (b : G) : Z₃ (cj a b) := by
  intro c d e
  rw [h.cm_conj]
  exact h c d e

local instance centerComm : CommGroup (Subgroup.center G) :=
  { (inferInstance : Group (Subgroup.center G)) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 a) }

namespace ClassFour
variable (h : ClassFour G)
include h

theorem mul₁ (a b c d t : G) : q (a*b) c d t = q a c d t * q b c d t := by
  unfold q
  rw [cm_mul_left, ((h a c).conj b).prod, (h a c).cm_conj]

theorem mul₂ (a b c d t : G) : q a (b*c) d t = q a b d t * q a c d t := by
  unfold q
  rw [cm_mul_right,(h a c).prod,(h a b).cm_conj, (h a c d t _).eq]

theorem mul₃ (a b c d t : G) : q a b (c*d) t = q a b c t * q a b d t := by
  unfold q
  rw [cm_mul_right,(h a b d).prod,(h a b c).cm_conj, (h a b d t _).eq]

theorem mul₄ (a b c d t : G) : q a b c (d*t) = q a b c d * q a b c t := by
  unfold q
  rw [cm_mul_right,cj_fix (h a b c d t), (h a b c t _).eq]

theorem skew (a b c d : G) : q b a c d = (q a b c d)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  unfold q
  rw [cm_swap a b, ← (h a b).prod]
  unfold cm cj
  group

theorem neg₂ (a b c d : G) : q a b⁻¹ c d = (q a b c d)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← h.mul₂]
  unfold q cm cj
  group

theorem jacobi (a b c d : G) : q a b c d * q b c a d * q c a b d = 1 := by
  have ht := congrArg (fun z => cm z d) (hw a b c)
  have x := (h a b⁻¹ c).conj b
  have y := (h b c⁻¹ a).conj c
  rw [(x.mul y).prod,x.prod,(h a b⁻¹ c).cm_conj,(h b c⁻¹ a).cm_conj,
    (h c a⁻¹ b).cm_conj, show cm 1 d = 1 by unfold cm cj; group] at ht
  change q a b⁻¹ c d * q b c⁻¹ a d * q c a⁻¹ b d = 1 at ht
  rw [h.neg₂,h.neg₂,h.neg₂] at ht
  have hz : Commute (q a b c d) (q b c a d) := h a b c d _
  have hy : Commute (q c a b d) (q a b c d * q b c a d) := h c a b d _
  rw [hz.inv_left.inv_right.eq, ← mul_inv_rev, hy.inv_left.inv_right.symm.eq, ← mul_inv_rev] at ht
  exact inv_eq_one.mp ht

def centerValue (a b c d : G) : Additive (Subgroup.center G) :=
  Additive.ofMul ⟨q a b c d, Subgroup.mem_center_iff.mpr (fun z => (h a b c d z).symm.eq)⟩

omit h in
theorem val_eq {x y : Additive (Subgroup.center G)}
    (he : (x.toMul : G) = (y.toMul : G)) : x = y :=
  Additive.toMul.injective (Subtype.ext he)

def bracket : Fourth G (Additive (Subgroup.center G)) where
  B := h.centerValue
  mul₁ a b c d t := val_eq (h.mul₁ a b c d t)
  mul₂ a b c d t := val_eq (h.mul₂ a b c d t)
  mul₃ a b c d t := val_eq (h.mul₃ a b c d t)
  mul₄ a b c d t := val_eq (h.mul₄ a b c d t)
  skew a b c d := val_eq (h.skew a b c d)
  jacobi a b c d := val_eq (h.jacobi a b c d)
  vanish {_ _ _ _} k := val_eq (cm_one_iff.mpr k)

end ClassFour

namespace Fourth
variable {L : Type*} [AddCommGroup L] (F : Fourth G L)
variable {i j k l : G}

def Face (i j k : G) : Prop :=
  F.B i j k i = 0 ∧ F.B i j k j = 0 ∧ F.B i j k k = 0

theorem face (h : Tri i j k) : F.Face i j k :=
  ⟨F.vanish h.first, F.vanish h.second, F.vanish h.third⟩

theorem reverse (h : F.B i j k l = 0) : F.B j i k l = 0 := by
  rw [F.skew i j,h,neg_zero]

def Edge (s : Set G) (i j : G) : Prop := ∀ u ∈ s, ∀ v ∈ s, F.B i j u v = 0

theorem edge_symm {s : Set G} (h : F.Edge s i j) : F.Edge s j i :=
  fun u hu v hv => F.reverse (h u hu v hv)

theorem edge_self (s : Set G) (i : G) : F.Edge s i i := by
  intro u _ v _
  apply F.vanish
  rw [show cm (cm i i) u = 1 by unfold cm cj; group]
  exact Commute.one_left _

theorem edge {s : Set G} (h : Adm i j) (p : F.Face i j k) (r : F.Face i j l)
    (m : F.B i j k l = 0) (n : F.B i j l k = 0)
    (cover : ∀ u ∈ s, u = i ∨ u = j ∨ u = k ∨ u = l) : F.Edge s i j := by
  intro u hu v hv
  rcases cover u hu with h₀|h₀|h₀|h₀ <;> subst u
  · exact F.diagonal h _
  · exact F.reverse (F.diagonal h.symm _)
  · rcases cover v hv with h₀|h₀|h₀|h₀ <;> subst v
    · exact p.1
    · exact p.2.1
    · exact p.2.2
    · exact m
  · rcases cover v hv with h₀|h₀|h₀|h₀ <;> subst v
    · exact r.1
    · exact r.2.1
    · exact n
    · exact r.2.2

theorem allEdges {e : G} (square : Square a b d e) (five : Five G)
    (u : G) (hu : u ∈ ({a,b,d,e} : Set G)) (v : G) (hv : v ∈ ({a,b,d,e} : Set G)) :
    F.Edge {a,b,d,e} u v := by
  let s : Set G := {a,b,d,e}
  obtain ⟨ra,rb,rd,re⟩ := square.multilinear five F
  have bde := F.face square.fde
  have bed := F.face square.fde.last_two
  have deb := F.face square.fde.rotate
  simp only [Face,F.cj₁,F.cj₃,F.cj₄] at bde bed deb
  have ab : F.Edge s a b := by
    apply F.edge square.abd.uv (F.face square.abd) (F.face square.abe) re.1 (F.reverse rd.1)
    simp [s]
  have ad : F.Edge s a d := by
    apply F.edge square.ade.uv (F.face square.abd.last_two) (F.face square.ade)
      re.2.1 (F.reverse rb.2.1)
    intro z hz
    simp [s] at hz
    rcases hz with h|h|h|h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  have ae : F.Edge s a e := by
    apply F.edge square.ade.wu.symm (F.face square.abe.last_two) (F.face square.ade.last_two)
      rd.2.2 (F.reverse rb.2.2)
    intro z hz
    simp [s] at hz
    rcases hz with h|h|h|h
    · exact .inl h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inr (.inl h)
  have bd : F.Edge s b d := by
    apply F.edge square.abd.vw (F.face square.abd.rotate) bde re.2.2 (F.reverse ra.2.2)
    intro z hz
    simp [s] at hz
    rcases hz with h|h|h|h
    · exact .inr (.inr (.inl h))
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  have be : F.Edge s b e := by
    apply F.edge square.abe.vw (F.face square.abe.rotate) bed rd.2.1 (F.reverse ra.2.1)
    intro z hz
    simp [s] at hz
    rcases hz with h|h|h|h
    · exact .inr (.inr (.inl h))
    · exact .inl h
    · exact .inr (.inr (.inr h))
    · exact .inr (.inl h)
  have de : F.Edge s d e := by
    apply F.edge square.ade.vw (F.face square.ade.rotate) deb rb.1 (F.reverse ra.1)
    intro z hz
    simp [s] at hz
    rcases hz with h|h|h|h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inl h
    · exact .inr (.inl h)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
  rcases hu with hu|hu|hu|hu <;> rcases hv with hv|hv|hv|hv <;> subst u v
  · exact F.edge_self _ _
  · exact ab
  · exact ad
  · exact ae
  · exact F.edge_symm ab
  · exact F.edge_self _ _
  · exact bd
  · exact be
  · exact F.edge_symm ad
  · exact F.edge_symm bd
  · exact F.edge_self _ _
  · exact de
  · exact F.edge_symm ae
  · exact F.edge_symm be
  · exact F.edge_symm de
  · exact F.edge_self _ _

end Fourth

private theorem on_generators {L : Type*} [AddCommGroup L]
    {s : Set G} (gen : Subgroup.closure s = ⊤)
    (f : G → L) (mul : ∀ x y, f (x*y) = f x + f y)
    (zero : ∀ x ∈ s, f x = 0) (t : G) : f t = 0 := by
  have one : f 1 = 0 := by
    have hh := mul 1 1
    rw [one_mul] at hh
    exact add_left_cancel (hh.symm.trans (add_zero _).symm)
  have ht : t ∈ Subgroup.closure s := by rw [gen]; exact Subgroup.mem_top t
  refine Subgroup.closure_induction (p := fun z _ => f z = 0) zero one ?_ ?_ ht
  · intro x y _ _ hx hy
    rw [mul, hx, hy, zero_add]
  · intro x _ hx
    have hh := mul x⁻¹ x
    rwa [inv_mul_cancel,one,hx,add_zero,eq_comm] at hh

theorem Square.class_three {e : G} (h : Square a b d e) (five : Five G)
    (gen : Subgroup.closure ({a,b,d,e} : Set G) = ⊤)
    (cls : ∀ i j k l m : G, Commute (cm (cm (cm i j) k) l) m)
    (i j k l : G) : cm (cm (cm i j) k) l = 1 := by
  have hc : ClassFour G := cls
  let F := hc.bracket
  have z : F.B i j k l = 0 := by
    refine on_generators gen (fun x => F.B x j k l) (fun x y => F.mul₁ x y j k l) ?_ i
    intro x hx
    refine on_generators gen (fun y => F.B x y k l) (fun y z => F.mul₂ x y z k l) ?_ j
    intro y hy
    refine on_generators gen (fun z => F.B x y z l) (fun z t => F.mul₃ x y z t l) ?_ k
    intro z hz
    refine on_generators gen (fun t => F.B x y z t) (fun t w => F.mul₄ x y z t w) ?_ l
    exact F.allEdges h five x hx y hy z hz
  exact congrArg (fun r : Additive (Subgroup.center G) => (r.toMul : G)) z

end Burnside.Triangle

end Burnside5
