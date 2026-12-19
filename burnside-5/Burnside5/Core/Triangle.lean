-- Burnside5/Core/Triangle.lean
import Burnside5.Core.Base
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Abel

namespace Burnside5

/-!
The local triangle and the square of conjugates. All commutators use
the convention [x,y] = x⁻¹ y⁻¹ x y.
-/
namespace Burnside.Triangle

variable {G : Type*} [Group G] {u v w g : G}

def Adm (u v : G) : Prop := Commute (cm u v) u ∧ Commute (cm u v) v

theorem cm_swap (u v : G) : cm v u = (cm u v)⁻¹ := by
  unfold cm cj
  group

theorem cm_one_iff : cm u v = 1 ↔ Commute u v := by
  constructor
  · intro h
    change u * v = v * u
    calc
      _ = v * u * cm u v := by unfold cm cj; group
      _ = _ := by rw [h, mul_one]
  · intro h
    unfold cm cj
    rw [← mul_assoc, mul_assoc u⁻¹, mul_assoc, h.eq]
    group

theorem cj_fix (h : Commute u v) : cj u v = u := by
  calc
    cj u v = u * cm u v := by unfold cm; group
    _ = u := by rw [cm_one_iff.mpr h, mul_one]

theorem cj_cm (u v g : G) : cj (cm u v) g = cm (cj u g) (cj v g) := by
  unfold cm cj
  group

theorem cj_comm (h : Commute u v) (g : G) : Commute (cj u g) (cj v g) := by
  apply cm_one_iff.mp
  rw [← cj_cm, cm_one_iff.mpr h]
  unfold cj
  group

theorem Adm.symm (h : Adm u v) : Adm v u := by
  unfold Adm
  rw [cm_swap u]
  exact ⟨h.2.inv_left,h.1.inv_left⟩

theorem Adm.conjugate (h : Adm u v) (g : G) : Adm (cj u g) (cj v g) := by
  unfold Adm
  rw [← cj_cm]
  exact ⟨cj_comm h.1 g,cj_comm h.2 g⟩

theorem Adm.cm_inv (h : Adm u v) : cm u⁻¹ v⁻¹ = cm u v := by
  calc
    _ = cj (cj (cm u v) u⁻¹) v⁻¹ := by unfold cm cj; group
    _ = _ := by rw [cj_fix h.1.inv_right, cj_fix h.2.inv_right]

theorem Adm.inv (h : Adm u v) : Adm u⁻¹ v⁻¹ := by
  unfold Adm
  rw [h.cm_inv]
  exact ⟨h.1.inv_right,h.2.inv_right⟩

theorem cm_inv_left (h : Commute (cm u v) u) : cm u⁻¹ v = (cm u v)⁻¹ := by
  calc
    _ = cj (cm u v)⁻¹ u⁻¹ := by unfold cm cj; group
    _ = _ := cj_fix h.inv_left.inv_right

theorem cm_inv_right (h : Commute (cm u v) v) : cm u v⁻¹ = (cm u v)⁻¹ := by
  calc
    _ = cj (cm u v)⁻¹ v⁻¹ := by unfold cm cj; group
    _ = _ := cj_fix h.inv_left.inv_right

theorem cj_inv_shift (h : Commute (cm u v) v) : cj u v⁻¹ = u * (cm u v)⁻¹ := by
  rw [← cm_inv_right h]
  unfold cm
  group

theorem cm_inv_both_of_left (h : Commute (cm u⁻¹ v⁻¹) u⁻¹) :
    Commute (cm u v) u := by
  have he : Commute (cm u v) (cm u v * u) := by
    have hc := cj_comm h (v * u)
    rw [show cj (cm u⁻¹ v⁻¹) (v*u) = cm u v by unfold cm cj; group,
        show cj u⁻¹ (v*u) = (cm u v * u)⁻¹ by unfold cm cj; group] at hc
    exact Commute.inv_right_iff.mp hc
  change cm u v * u = u * cm u v
  apply mul_left_cancel (a := cm u v)
  rw [he.eq, mul_assoc]

theorem hw (u v w : G) :
    cj (cm (cm u v⁻¹) w) v * cj (cm (cm v w⁻¹) u) w * cj (cm (cm w u⁻¹) v) u = 1 := by
  unfold cm cj
  group

/-- The three edges of a triangle are admissible, and the edge
commutators commute pairwise. -/
structure Tri (u v w : G) : Prop where
  uv : Adm u v
  vw : Adm v w
  wu : Adm w u
  uv_vw : Commute (cm u v) (cm v w)
  vw_wu : Commute (cm v w) (cm w u)
  wu_uv : Commute (cm w u) (cm u v)

theorem Tri.rotate (h : Tri u v w) : Tri v w u :=
  ⟨h.vw,h.wu,h.uv,h.vw_wu,h.wu_uv,h.uv_vw⟩

theorem Tri.flip (h : Tri u v w) : Tri v u w := by
  refine ⟨h.uv.symm,h.wu.symm,h.vw.symm,?_,?_,?_⟩
  · rw [cm_swap u,cm_swap w]
    exact h.wu_uv.symm.inv_left.inv_right
  · rw [cm_swap w,cm_swap v]
    exact h.vw_wu.symm.inv_left.inv_right
  · rw [cm_swap v,cm_swap u]
    exact h.uv_vw.symm.inv_left.inv_right

theorem comm_cj_of_shift (h : Commute g u) (s : Commute g (cm u w))
    (p : Adm u w) : Commute (cj g w) u := by
  have he : Commute g (cj u w⁻¹) := by
    rw [cj_inv_shift p.2]
    exact h.mul_right s.inv_right
  have r := cj_comm he w
  rwa [show cj (cj u w⁻¹) w = u by unfold cj; group] at r

theorem Tri.first (h : Tri u v w) : Commute (cm (cm u v) w) u := by
  have he : Commute (cm u v) (cm u w) := by
    rw [cm_swap w]
    exact h.wu_uv.symm.inv_right
  exact h.uv.1.inv_left.mul_left (comm_cj_of_shift h.uv.1 he h.wu.symm)

theorem Tri.second (h : Tri u v w) : Commute (cm (cm u v) w) v :=
  h.uv.2.inv_left.mul_left (comm_cj_of_shift h.uv.2 h.uv_vw h.vw)

theorem Tri.factor (h : Tri u v w) :
    cj (cm (cm u v⁻¹) w) v = (cm (cm u v) w)⁻¹ := by
  have ht : Commute (cm (cm u v) w) (cm u v) :=
    h.first.inv_right.mul_right ((h.second.inv_right.mul_right h.first).mul_right h.second)
  rw [cm_inv_right h.uv.2,cm_inv_left ht,cj_fix h.second.inv_left]

theorem Tri.third (h : Tri u v w) : Commute (cm (cm u v) w) w := by
  have he := hw u v w
  rw [h.factor,h.rotate.factor,h.rotate.rotate.factor, mul_assoc] at he
  rw [← inv_inv (cm (cm u v) w), eq_inv_of_mul_eq_one_left he]
  exact (h.rotate.second.inv_left.mul_left h.rotate.rotate.first.inv_left).inv_left.inv_left


/-- Orbit of a pair under the changes of generators used in this argument.
The only power allowed besides inversion is squaring. -/
inductive Basis (x y : G) : G → G → Prop
  | start : Basis x y x y
  | swap {u v : G} : Basis x y u v → Basis x y v u
  | reverse {u v : G} : Basis x y u v → Basis x y u⁻¹ v
  | shear {u v : G} : Basis x y u v → Basis x y u (u * v)
  | square {u v : G} : Basis x y u v → Basis x y (u^2) v
  | inner {u v : G} : Basis x y u v → (g : G) → Basis x y (cj u g) (cj v g)

def b (x y : G) := cj (cm x y) x
def d (x y : G) := cj (cm x y) y
def e (x y : G) := cj (cm x y) (x * y)
def f (x y : G) := cj (b x y) (cm x y)

structure Orbit (x y : G) : Prop where
  A : ∀ {u v : G}, Basis x y u v → cm (cm (cm u v) (b u v)) (cm u v) = 1
  Z : ∀ {u v : G}, Basis x y u v → cm (cm (cm u v) (b u v)) (cm (cm u v) (d u v)) = 1

variable {x y : G}

theorem Orbit.edge (H : Orbit x y) (p : Basis x y u v) : Adm (cm u v) (b u v) := by
  refine ⟨cm_one_iff.mp (H.A p), ?_⟩
  have h := cm_one_iff.mp (H.A (p.reverse.inner (u^2)))
  rw [show cm (cj u⁻¹ (u^2)) (cj v (u^2)) = (b u v)⁻¹ by
        unfold b cm cj; group,
      show b (cj u⁻¹ (u^2)) (cj v (u^2)) = (cm u v)⁻¹ by
        unfold b cm cj; group] at h
  have k := cm_inv_both_of_left h
  rw [cm_swap (cm u v)] at k
  exact Commute.inv_left_iff.mp k

theorem Orbit.other (H : Orbit x y) (p : Basis x y u v) : Adm (cm u v) (d u v) := by
  have h := (H.edge p.swap).inv
  rwa [show (cm v u)⁻¹ = cm u v by unfold cm cj; group,
       show (b v u)⁻¹ = d u v by unfold b d cm cj; group; simp [sq, mul_assoc]] at h

theorem Orbit.oblique (H : Orbit x y) (p : Basis x y u v) : Adm (f u v) (d u v) := by
  have h := (H.edge (p.swap.reverse.shear.reverse.swap.inner v)).symm
  simp only [inv_inv] at h
  rwa [show cm (cj (v⁻¹ * u) v) (cj v v) = d u v by unfold d cm cj; group,
       show b (cj (v⁻¹ * u) v) (cj v v) = f u v by unfold f b cm cj; group] at h

theorem Orbit.corner (H : Orbit x y) (p : Basis x y u v) :
    Commute (cm (cm u v) (f u v)) (cm (cm u v) (d u v)) := by
  have h := H.edge p
  have k := cj_cm (cm u v) (b u v) (cm u v)
  rw [cj_fix h.1,cj_fix (Commute.refl _)] at k
  unfold f
  rw [← k]
  exact cm_one_iff.mp (H.Z p)

theorem Orbit.rawTriangle (H : Orbit x y) (p : Basis x y u v) :
    Tri (cm u v) (f u v) (d u v) := by
  have af := (H.edge p).conjugate (cm u v)
  rw [cj_fix (Commute.refl _)] at af
  have ad := H.other p
  have fd := H.oblique p
  have atF := H.corner ((p.reverse.shear.inner (u^2)).inner (b u v * cm u v))
  let r := cj (cj u⁻¹ (u^2)) (b u v * cm u v)
  let s := cj (cj (u⁻¹ * v) (u^2)) (b u v * cm u v)
  change Commute (cm (cm r s) (f r s)) (cm (cm r s) (d r s)) at atF
  rw [show cm r s = (f u v)⁻¹ by unfold r s f b cm cj; group,
      show f r s = (cm u v)⁻¹ by unfold r s f b cm cj; group,
      show d r s = (d u v)⁻¹ by unfold r s d b cm cj; group] at atF
  have atD := H.corner ((p.swap.inner (cm u v)).reverse.shear.inner ((cj v (cm u v))^2) |>.inner
    (b (cj v (cm u v)) (cj u (cm u v)) * cm (cj v (cm u v)) (cj u (cm u v))))
  let r' := cj v (cm u v)
  let s' := cj u (cm u v)
  have sw₁ : cm r' s' = (cm u v)⁻¹ := by unfold r' s' cm cj; group
  have sw₂ : f r' s' = (d u v)⁻¹ := by unfold r' s' f b d cm cj; group
  have sw₃ : d r' s' = (f u v)⁻¹ := by unfold r' s' d f b cm cj; group
  let t := cj (cj r'⁻¹ (r'^2)) (b r' s' * cm r' s')
  let z := cj (cj (r'⁻¹ * s') (r'^2)) (b r' s' * cm r' s')
  change Commute (cm (cm t z) (f t z)) (cm (cm t z) (d t z)) at atD
  have turn (i j : G) :
      let t := cj (cj i⁻¹ (i^2)) (b i j * cm i j)
      let z := cj (cj (i⁻¹ * j) (i^2)) (b i j * cm i j)
      cm t z = (f i j)⁻¹ ∧ f t z = (cm i j)⁻¹ ∧ d t z = (d i j)⁻¹ := by
    dsimp
    unfold f d b cm cj
    refine ⟨?_,?_,?_⟩ <;> group
  obtain ⟨h₁,h₂,h₃⟩ := turn r' s'
  change cm t z = _ at h₁
  change f t z = _ at h₂
  change d t z = _ at h₃
  rw [h₁,h₂,h₃,sw₁,sw₂,sw₃, inv_inv,inv_inv,inv_inv] at atD
  change Adm (cm u v) (f u v) at af
  rw [af.symm.cm_inv,fd.cm_inv,cm_swap (cm u v)] at atF
  rw [cm_swap (f u v)] at atD
  refine ⟨af,fd,ad.symm,Commute.inv_left_iff.mp atF,
    (Commute.inv_right_iff.mp atD).symm,?_⟩
  rw [cm_swap (cm u v)]
  exact (H.corner p).symm.inv_left


theorem comm_cm (h : Commute g u) (k : Commute g v) : Commute g (cm u v) :=
  h.inv_right.mul_right ((k.inv_right.mul_right h).mul_right k)

theorem cm_mul_left (u v w : G) : cm (u*v) w = cj (cm u w) v * cm v w := by
  unfold cm cj
  group

/-- A change of generator by a power of its edge commutator. -/
theorem Tri.translate (h : Tri u v w) (t : G)
    (ht : Commute t u) (hv : Commute t v)
    (hw' : Commute t (cm w u))
    (zu : Commute (cm t w) u) (zv : Commute (cm t w) v)
    (zw : Commute (cm t w) w) (zt : Commute (cm t w) t) :
    Tri (u*t) v w := by
  have huv : cm (u*t) v = cm u v := by
    rw [cm_mul_left, cj_fix (comm_cm ht hv).symm, cm_one_iff.mpr hv, mul_one]
  have hwu : cm w (u*t) = (cm t w)⁻¹ * cm w u := by
    rw [cm_swap (u*t),cm_mul_left,cm_swap w u,cj_fix hw'.symm.inv_left]
    group
  refine ⟨?_,h.vw,?_,?_,?_,?_⟩
  · unfold Adm
    rw [huv]
    exact ⟨h.uv.1.mul_right (comm_cm ht hv).symm, h.uv.2⟩
  · unfold Adm
    rw [hwu]
    exact ⟨zw.inv_left.mul_left h.wu.1,
      (zu.inv_left.mul_right zt.inv_left).mul_left (h.wu.2.mul_right hw'.symm)⟩
  · rw [huv]
    exact h.uv_vw
  · rw [hwu]
    exact (comm_cm zv zw).symm.inv_right.mul_right h.vw_wu
  · rw [huv,hwu]
    exact (comm_cm zu zv).inv_left.mul_left h.wu_uv

theorem Tri.shift (h : Tri u v w) : Tri (cj u v) v w := by
  rw [show cj u v = u * cm u v by unfold cm; group]
  exact h.translate _ h.uv.1 h.uv.2 h.wu_uv.symm
    h.first h.second h.third (comm_cm h.first h.second)

theorem Tri.unshift (h : Tri u v w) : Tri (cj u v⁻¹) v w := by
  rw [cj_inv_shift h.uv.2]
  have h₁ := comm_cm h.first h.second
  apply h.translate _ h.uv.1.inv_left h.uv.2.inv_left h.wu_uv.symm.inv_left
  · rw [cm_inv_left h₁]; exact h.first.inv_left
  · rw [cm_inv_left h₁]; exact h.second.inv_left
  · rw [cm_inv_left h₁]; exact h.third.inv_left
  · rw [cm_inv_left h₁]; exact h₁.inv_left.inv_right

theorem Tri.last_two (h : Tri u v w) : Tri u w v := h.flip.rotate

theorem Orbit.triangle (H : Orbit x y) (p : Basis x y u v) :
    Tri (cm u v) (b u v) (d u v) := by
  have h := (H.rawTriangle p).flip.unshift.flip
  rwa [show cj (f u v) (cm u v)⁻¹ = b u v by unfold f cj; group] at h

/-- Exactly the four triangles and two product pairs used by the
finite-index computations. -/
structure Square (a b d e : G) : Prop where
  abd : Tri a b d
  abe : Tri a b e
  ade : Tri a d e
  fde : Tri (cj b a) d e
  hor : Adm (b * a) (e * d)
  ver : Adm (a * d) (b * cj e a⁻¹)

theorem Orbit.square (H : Orbit x y) (p : Basis x y u v) :
    Square (cm u v) (b u v) (d u v) (e u v) := by
  refine ⟨H.triangle p,?_,?_,?_,?_,?_⟩
  · have h := H.triangle p.shear
    rwa [show cm u (u*v) = cm u v by unfold cm cj; group,
         show b u (u*v) = b u v by unfold b cm cj; group,
         show d u (u*v) = e u v by unfold d e cm cj; group] at h
  · have h := H.triangle p.swap.shear.swap
    rw [show cm (v*u) v = cm u v by unfold cm cj; group,
        show b (v*u) v = cj (e u v) (cm u v)⁻¹ by unfold b e cm cj; group,
        show d (v*u) v = d u v by unfold d cm cj; group] at h
    have r := h.flip.shift.flip.last_two
    rwa [show cj (cj (e u v) (cm u v)⁻¹) (cm u v) = e u v by unfold cj; group] at r
  · have h := H.triangle (p.swap.reverse.swap.shear.swap.inner (v^2))
    rw [show cm (cj (u*v⁻¹) (v^2)) (cj u (v^2)) = d u v by unfold d cm cj; group; simp [sq, mul_assoc],
        show b (cj (u*v⁻¹) (v^2)) (cj u (v^2)) = cj (b u v) (cm u v) by
           unfold b cm cj; group,
        show d (cj (u*v⁻¹) (v^2)) (cj u (v^2)) = cj (e u v) (d u v) by
           unfold d e cm cj; group; simp [sq, mul_assoc]] at h
    have r := h.rotate.rotate.unshift.rotate.rotate.last_two
    rwa [show cj (cj (e u v) (d u v)) (d u v)⁻¹ = e u v by unfold cj; group] at r
  · have h := H.other p.square
    rwa [show cm (u^2) v = b u v * cm u v by unfold b cm cj; group; simp [sq, mul_assoc],
         show d (u^2) v = e u v * d u v by unfold d e cm cj; group; simp [sq, mul_assoc]] at h
  · have h := H.edge p.swap.square.swap
    rwa [show cm u (v^2) = cm u v * d u v by unfold d cm cj; group; simp [sq, mul_assoc],
         show b u (v^2) = b u v * cj (e u v) (cm u v)⁻¹ by unfold b e cm cj; group; simp [sq, mul_assoc]] at h


/-- The subgroups used in the three finite-index computations are generated
by these six elements. -/
def Dgen (a v i j z : G) : Prop :=
  z = a ∨ z = v ∨ z = cm a i ∨ z = cm v i ∨ z = cm a j ∨ z = cm v j

theorem centralizer {a i j z : G} (h : Tri a v i) (k : Tri a v j)
    (hz : Dgen a v i j z) : Commute (cm a v) z := by
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.uv.1
  · exact h.uv.2
  · rw [cm_swap i]
    exact h.wu_uv.symm.inv_right
  · exact h.uv_vw
  · rw [cm_swap j]
    exact k.wu_uv.symm.inv_right
  · exact k.uv_vw

section WeightFour

variable {L : Type*} [AddCommGroup L]

/-- The degree-four argument uses just these properties of the map
(u,v,w,t) ↦ [u,v,w,t] modulo the fifth lower central subgroup.
The fourth coordinate is used only up to conjugacy. -/
structure Fourth (G L : Type*) [Group G] [AddCommGroup L] where
  B : G → G → G → G → L
  mul₁ : ∀ a b c d t, B (a*b) c d t = B a c d t + B b c d t
  mul₂ : ∀ a b c d t, B a (b*c) d t = B a b d t + B a c d t
  mul₃ : ∀ a b c d t, B a b (c*d) t = B a b c t + B a b d t
  mul₄ : ∀ a b c d t, B a b c (d*t) = B a b c d + B a b c t
  skew : ∀ a b c t, B b a c t = -B a b c t
  jacobi : ∀ a b c t, B a b c t + B b c a t + B c a b t = 0
  vanish : ∀ {a b c t}, Commute (cm (cm a b) c) t → B a b c t = 0

namespace Fourth
variable (F : Fourth G L)

theorem cj₁ (u v w t g : G) : F.B (cj u g) v w t = F.B u v w t := by
  apply add_left_cancel (a := F.B g v w t)
  rw [← F.mul₁, show g * cj u g = u*g by unfold cj; group, F.mul₁, add_comm]

theorem cj₂ (u v w t g : G) : F.B u (cj v g) w t = F.B u v w t := by
  apply add_left_cancel (a := F.B u g w t)
  rw [← F.mul₂, show g * cj v g = v*g by unfold cj; group, F.mul₂, add_comm]

theorem cj₃ (u v w t g : G) : F.B u v (cj w g) t = F.B u v w t := by
  apply add_left_cancel (a := F.B u v g t)
  rw [← F.mul₃, show g * cj w g = w*g by unfold cj; group, F.mul₃, add_comm]

theorem exponent (h : Five G) (u v w t : G) : 5 • F.B u v w t = 0 := by
  have he : F.B 1 v w t = 0 := by
    have hh := F.mul₁ 1 1 v w t
    rw [one_mul] at hh
    exact add_left_cancel (hh.symm.trans (add_zero _).symm)
  have hp : F.B (u ^ 5) v w t = 5 • F.B u v w t := by
    rw [show u^5 = u*u*u*u*u by simp [pow_succ]]
    simp only [F.mul₁]
    abel
  rw [← hp, h u, he]

def Product (i j k l : G) : Prop :=
  ∀ t, F.B (i*j) (k*l) (i*j) t = 0 ∧ F.B (k*l) (i*j) (k*l) t = 0

theorem diagonal (h : Adm u v) (t : G) : F.B u v u t = 0 := by
  apply F.vanish
  rw [cm_one_iff.mpr h.1]
  exact Commute.one_left _

theorem product {i j k l : G} (h : Adm (i*j) (k*l)) : F.Product i j k l :=
  fun t => ⟨F.diagonal h t,F.diagonal h.symm t⟩

theorem product_cj {i j k l : G} (g : G) (h : Adm (i*j) (k*cj l g)) :
    F.Product i j k l := by
  intro t
  have he := F.product h t
  simp only [F.mul₁,F.mul₂,F.mul₃,F.cj₁,F.cj₂,F.cj₃] at he ⊢
  exact he

variable {F} {i j k l : G}
theorem Product.symm (p : F.Product i j k l) : F.Product k l i j :=
  fun t => (p t).symm

theorem Product.left (p : F.Product i j k l) : F.Product j i k l := by
  intro t
  have he := p t
  constructor
  · refine Eq.trans ?_ he.1
    simp only [F.mul₁,F.mul₃]
    abel
  · refine Eq.trans ?_ he.2
    rw [F.mul₂,F.mul₂ (k*l) i j,add_comm]

theorem Product.right (p : F.Product i j k l) : F.Product i j l k :=
  p.symm.left.symm

/-- Only two of the triple equalities for each face are needed when
the middle and last letters coincide. -/
def Mid (F : Fourth G L) (i l j : G) : Prop :=
  F.B i l j l = 0 ∧ F.B j l i l = 0

theorem Mid.symm (h : F.Mid i l j) : F.Mid j l i := And.symm h

theorem middle (F : Fourth G L) (h : Tri i l j) : F.Mid i l j :=
  ⟨F.vanish h.second,F.vanish h.rotate.rotate.last_two.second⟩

theorem middle_cj (F : Fourth G L) (h : Tri (cj i g) l j) : F.Mid i l j := by
  have he := F.middle h
  unfold Mid at he
  rwa [F.cj₁,F.cj₃] at he


theorem cj₄ (F : Fourth G L) (u v w t g : G) :
    F.B u v w (cj t g) = F.B u v w t := by
  apply add_left_cancel (a := F.B u v w g)
  rw [← F.mul₄, show g * cj t g = t*g by unfold cj; group, F.mul₄, add_comm]

theorem Product.polarize (p : F.Product i j k l)
    (ik : Adm i k) (il : Adm i l) (jk : Adm j k) (jl : Adm j l)
    (mid : F.Mid i l j) : F.B i k j l + F.B j k i l = 0 := by
  have he := (p l).1
  simp only [F.mul₁,F.mul₂,F.mul₃,F.diagonal ik,F.diagonal il,F.diagonal jk,
    F.diagonal jl,mid.1,mid.2,add_zero,zero_add] at he
  exact he

theorem eliminate {a b c : L} (h₁ : b + c = 0) (h₂ : a + -c = 0)
    (jac : a + c + -b = 0) (five : 5 • c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have he₁ : b = -c := eq_neg_of_add_eq_zero_left h₁
  have he₂ : a = c := by simpa using eq_neg_of_add_eq_zero_left h₂
  rw [he₁,he₂,neg_neg] at jac
  have hc : c = 0 := by
    calc
      c = (c+c+c)+(c+c+c) - 5 • c := by abel
      _ = 0 := by rw [jac, five]; abel
  simp [he₁,he₂,hc]

def Cross (F : Fourth G L) (i j k l : G) : Prop :=
  F.B i j k l = 0 ∧ F.B i k j l = 0 ∧ F.B j k i l = 0

theorem cross (five : Five G)
    (p : F.Product i j k l) (q : F.Product i k j l)
    (ij : Adm i j) (ik : Adm i k) (il : Adm i l)
    (jk : Adm j k) (jl : Adm j l) (kl : Adm k l)
    (m : F.Mid i l j) (n : F.Mid i l k) : F.Cross i j k l := by
  have h₁ := p.polarize ik il jk jl m
  have h₂ := q.polarize ij il jk.symm kl n
  rw [F.skew j k] at h₂
  have hj := F.jacobi i j k l
  rw [F.skew i k] at hj
  exact eliminate h₁ h₂ hj (F.exponent five j k i l)


theorem middle_cj₂ (F : Fourth G L) (h : Tri i (cj l g) j) : F.Mid i l j := by
  have he := F.middle h
  unfold Mid at he
  simp only [F.cj₂,F.cj₄] at he
  exact he

theorem Cross.reverse (h : F.Cross i j k l) : F.B j i k l = 0 := by
  rw [F.skew i j,h.1,neg_zero]

end Fourth

/-- All multilinear degree-four brackets with four different letters
vanish. Each Cross covers six orders of its first three letters by skew. -/
theorem Square.multilinear {a b d e : G} (h : Square a b d e)
    (five : Five G) (F : Fourth G L) :
    F.Cross e d b a ∧ F.Cross d e a b ∧ F.Cross b a e d ∧ F.Cross a b d e := by
  have p := F.product h.hor
  have q := F.product_cj _ h.ver
  have ab := h.abd.uv
  have ad := h.ade.uv
  have ae := h.ade.wu.symm
  have bd := h.abd.vw
  have be := h.abe.vw
  have de := h.ade.vw
  refine ⟨?_,?_,?_,?_⟩
  · exact Fourth.cross five p.symm q.symm.left.right de.symm be.symm ae.symm
      bd.symm ad.symm ab.symm (F.middle h.ade.rotate.rotate)
      (F.middle h.abe.rotate.rotate)
  · exact Fourth.cross five p.symm.left.right q.left.right de ad.symm bd.symm
      ae.symm be.symm ab (F.middle_cj₂ h.fde.flip) (F.middle h.abd).symm
  · exact Fourth.cross five p q.symm ab.symm be bd ae ad de.symm
      (F.middle h.abd.rotate) (F.middle_cj h.fde)
  · exact Fourth.cross five p.left.right q ab ad ae bd be de
      (F.middle h.abe.last_two) (F.middle h.ade.last_two)

theorem Orbit.multilinear (H : Orbit x y) (five : Five G) (F : Fourth G L) :
    let a := cm x y
    F.Cross (e x y) (d x y) (b x y) a ∧ F.Cross (d x y) (e x y) a (b x y) ∧
    F.Cross (b x y) a (e x y) (d x y) ∧ F.Cross a (b x y) (d x y) (e x y) :=
  (H.square .start).multilinear five F

end WeightFour
end Burnside.Triangle

end Burnside5
