-- Burnside5/Core/ShearSecond.lean
import Burnside5.Core.ShearEdges

namespace Burnside5

/-! The second change of shift, from y to y b, fixes the first two
entries and three edges. Comparing the two product identities gives
the change in the opposite edge. -/
namespace Burnside.Row

open Triangle
variable {G : Type*} [Group G] {a b c d e y : G}

private theorem Cycle.second_edges (r : Cycle a b c d e y) (h : Five G)
    (ht : cm (cm a b) (cm b c) = 1) :
    Commute (cm c d) (cm b c) ∧ Commute (cm c d) (cm e a) := by
  have cv := (r.edges h).1.symm.trans ht
  have cw := (r.rot.edges h).1.symm.trans cv
  have cz := (r.rot.rot.edges h).2.symm.trans cw
  exact ⟨(cm_one_iff.mp cv).symm, cm_one_iff.mp (inv_eq_one.mp cz)⟩

private theorem Cycle.second_data (r : Cycle a b c d e y) (h : Five G)
    (ht : cm (cm a b) (cm b c) = 1) :
    Commute (cm (cm e a) b) c ∧ Commute (cm (cm e a) b) d ∧
    Commute (cm (cm e a) b) b := by
  let v := cm b c
  let w := cm c d
  let z := cm e a
  let C := cj c b
  let D := cj C (y*b)
  let E := cj e a⁻¹
  let W := cm C D
  let p := cm z b
  have q : Cycle a b C D E (y*b) := by
    refine Cycle.close h ?_ ?_ rfl ?_ r.ua r.ub
    · rw [←r.ab]; unfold cj; group
    · unfold C; rw [←r.bc]; unfold cj; group
    · unfold E; rw [←r.ab,←r.ea]; unfold cj; group
  have sc : C = c * v⁻¹ := by unfold C v cm cj; group
  have se : E = e * z⁻¹ := cj_inv_shift r.rot.rot.rot.rot.ub
  have sv : cm b C = v := by
    calc
      _ = cj (cm b c) b := by unfold C cm cj; group
      _ = _ := cj_fix r.rot.ua
  have sz : cm E a = z := by
    calc
      _ = cj (cm e a) a⁻¹ := by unfold E cm cj; group
      _ = _ := cj_fix r.rot.rot.rot.rot.ub.inv_right
  have ht' : cm (cm a b) (cm b C) = 1 := by rw [sv]; exact ht
  have si : E⁻¹ = e⁻¹ * z := by
    rw [se,mul_inv_rev,inv_inv]
    exact r.rot.rot.rot.rot.ua.inv_right.eq
  have sq : C * D = c * d * z := by
    apply mul_left_cancel (a := a*b)
    rw [q.norm h,←mul_assoc,r.norm h,si]
  have sd : D = v * d * z := by
    apply mul_left_cancel (a := C)
    rw [sq,sc]
    group
  have zw : z * W = w * cj z b := by
    apply mul_left_cancel (a := cm a b * e⁻¹)
    calc
      _ = (C * D) * (a * b) := by
        rw [(q.products h).1,si]
        unfold W
        group
      _ = ((c * d) * (a * b)) * cj z b := by
        rw [sq, mul_assoc (c*d), ←mul_assoc z,
          show z * a = a * z from r.rot.rot.rot.rot.ub.eq]
        unfold cj
        group
      _ = _ := by rw [(r.products h).1,mul_assoc (cm a b * e⁻¹)]
  have sw : W = w * p := by
    apply mul_left_cancel (a := z)
    rw [zw,←mul_assoc,show z * w = w * z from (r.second_edges h ht).2.symm.eq]
    change w * cj z b = w * z * (z⁻¹ * cj z b)
    group
  obtain ⟨Wv,Wz⟩ := q.second_edges h ht'
  rw [sv] at Wv
  rw [sz] at Wz
  have wc : Commute W c := by
    rw [show c = C * v by rw [sc,inv_mul_cancel_right]]
    exact q.rot.rot.ua.mul_right Wv
  have wd : Commute W d := by
    rw [show d = v⁻¹ * D * z⁻¹ by rw [sd]; group]
    exact (Wv.inv_right.mul_right q.rot.rot.ub).mul_right Wz.inv_right
  have wp : p = w⁻¹ * W := by rw [sw,inv_mul_cancel_left]
  refine ⟨?_,?_,?_⟩
  · change Commute p c
    rw [wp]
    exact r.rot.rot.ua.inv_left.mul_left wc
  · change Commute p d
    rw [wp]
    exact r.rot.rot.ub.inv_left.mul_left wd
  · have t : cm (cm E a) b = cm W b := q.near h ht'
    rw [sz,sw] at t
    have hp : p = cj p b := by
      calc
        _ = cm (w*p) b := t
        _ = p⁻¹ * cm w b * cj p b := by unfold cm cj; group
        _ = cj p b := by
          rw [show cm w b = p from (r.near h ht).symm,inv_mul_cancel,one_mul]
    change Commute p b
    exact cm_one_iff.mp (by rw [cm,←hp,inv_mul_cancel])

theorem Cycle.second (r : Cycle a b c d e y) (h : Five G)
    (ht : cm (cm a b) (cm b c) = 1) :
    Commute (cm (cm e a) b) c ∧ Commute (cm (cm e a) b) d := by
  obtain ⟨pc,pd,_⟩ := r.second_data h ht
  exact ⟨pc,pd⟩

theorem Cycle.second_b (r : Cycle a b c d e y) (h : Five G)
    (ht : cm (cm a b) (cm b c) = 1) : Commute (cm (cm e a) b) b :=
  (r.second_data h ht).2.2

end Burnside.Row

end Burnside5
