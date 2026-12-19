-- Burnside5/Core/ShearEdges.lean
import Burnside5.Core.ShearFirst
import Burnside5.Core.Triangle

namespace Burnside5

/-! The two signs of the first change of shift control the commutators
of neighboring edges. The second identity below compares the two edges
one step beyond a common vertex. -/

namespace Burnside.Row
variable {G : Type*} [Group G] {a b c d e y : G}

private theorem half {u v w : G} (p : Commute (v*u) w) (q : Commute (u*v) w)
    (s : Commute (v*w) u) : cm u v = (cm u w)⁻¹ := by
  have fix : Commute (cm u v) w := by
    rw [show cm u v = (v*u)⁻¹ * (u*v) by unfold cm cj; group]
    exact p.inv_left.mul_left q
  calc
    cm u v = cj (cm u v) w := (Triangle.cj_fix fix).symm
    _ = (cj u w)⁻¹ * cj u (v*w) := by unfold cm cj; group
    _ = (cm u w)⁻¹ := by rw [Triangle.cj_fix s.symm]; unfold cm; group

private theorem turn {u v w : G} (p : Commute (v*u) w) (q : Commute (u*v) w)
    (s : Commute (v⁻¹*w⁻¹) u⁻¹) (t : Commute (w⁻¹*v⁻¹) u⁻¹) :
    cm u v = cm v w ∧ cm u v = (cm u w)⁻¹ := by
  have wv : Commute (w*v) u := by simpa only [mul_inv_rev,inv_inv] using s.inv_left.inv_right
  have vw : Commute (v*w) u := by simpa only [mul_inv_rev,inv_inv] using t.inv_left.inv_right
  have f := half p q vw
  have g := half vw wv p
  rw [Triangle.cm_swap v w,Triangle.cm_swap u w,inv_inv] at g
  exact ⟨f.trans (by rw [← g,inv_inv]),f⟩

private theorem outside {u w b : G} (p : u*b⁻¹*w = w*b⁻¹*u) (q : Commute u w) :
    cm w b = cm u b := by
  calc
    cm w b = (u*w)⁻¹ * (u*b⁻¹*w) * b := by unfold cm cj; group
    _ = (w*u)⁻¹ * (w*b⁻¹*u) * b := by rw [p,q.eq]
    _ = cm u b := by unfold cm cj; group

theorem Cycle.edges (r : Cycle a b c d e y) (h : Five G) :
    cm (cm a b) (cm b c) = cm (cm b c) (cm c d) ∧
    cm (cm a b) (cm b c) = (cm (cm a b) (cm c d))⁻¹ := by
  obtain ⟨p,q⟩ := (r.first h).2
  obtain ⟨s,t⟩ := (r.rev.rot.first h).2
  rw [Triangle.cm_swap c d,Triangle.cm_swap b c,Triangle.cm_swap a b] at s t
  exact turn p q s t

theorem Cycle.near (r : Cycle a b c d e y) (h : Five G)
    (ht : cm (cm a b) (cm b c) = 1) : cm (cm e a) b = cm (cm c d) b := by
  have eq := (r.rot.rot.products h).1.symm.trans (r.rot.rot.products h).2
  have z := (r.rot.rot.edges h).2.symm.trans ((r.rot.edges h).1.symm.trans
    ((r.edges h).1.symm.trans ht))
  exact outside eq (Triangle.cm_one_iff.mp (inv_eq_one.mp z))

end Burnside.Row

end Burnside5
