-- Burnside5/Core/Reversal.lean
import Burnside5.Core.Short
import Burnside5.Core.AxisClass

namespace Burnside5

/-! A six-letter reversal in the first two Engel terms. -/
namespace Burnside.Reversal
open Subgroup Residual Engel
variable {G : Type*} [Group G]

def Rev (a d : G) : Prop := a * d * a * a * d * d = d * d * a * a * d * a

theorem axis (a d : G) : Axis.w true a (a*d) = 1 ↔ Rev a d := by
  have hw (b : G) : Axis.w true a b =
      a*b*a*b*a⁻¹*b*a⁻¹*b⁻¹*a⁻¹*b⁻¹*a*b⁻¹ := by
    change a*(b*(a*(b*(a⁻¹*(b*(a⁻¹*(b⁻¹*(a⁻¹*(b⁻¹*(a*(b⁻¹*1))))))))))) = _
    simp only [mul_assoc,mul_one]
  rw [hw]
  have e : a*(a*d)*a*(a*d)*a⁻¹*(a*d)*a⁻¹*(a*d)⁻¹*a⁻¹*(a*d)⁻¹*a*(a*d)⁻¹ =
      a * ((a*d*a*a*d*d) * (d*d*a*a*d*a)⁻¹) * a⁻¹ := by group
  rw [e, mul_inv_eq_one, mul_eq_left, mul_inv_eq_one]
  rfl

theorem finite_of_rev (h : Five G) {x y : G} (e : Rev (cm y x) (cm (cm y x) x)) :
    Finite (closure ({x,y} : Set G)) := by
  rw [Set.pair_comm]
  apply (Engel.step h y x).mp
  apply (Single.adjacent h (cm y x) x).mp
  let S := closure ({cm y x, cj (cm y x) x} : Set G)
  let a : S := ⟨cm y x,subset_closure (Set.mem_insert _ _)⟩
  let b : S := ⟨cj (cm y x) x,subset_closure (by simp)⟩
  have gen : closure ({a,b} : Set S) = ⊤ := by
    apply (Subgroup.map_injective S.subtype_injective)
    rw [MonoidHom.map_closure, Set.image_insert_eq,Set.image_singleton,Subgroup.map_top,
      Subgroup.range_subtype]
    rfl
  apply Axis.finite (fun g : S => Subtype.ext (h g.val)) gen (i := true)
  have ea : Rev a (a⁻¹*b) := by
    unfold Rev
    exact Subtype.ext e
  simpa only [mul_inv_cancel_left] using (axis a (a⁻¹*b)).mpr ea

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 32768 in
theorem products :
    PC.entry 2 1 = [3] ∧ PC.entry 3 1 = [4] ∧
    PC.pcMul [] [3,4,3,3,4,4] = PC.pcMul [] [4,4,3,3,4,3] := by decide +kernel

theorem rev_finite {H : Type} [Group H] [Finite H] (h : Five H) (x y : H) :
    Rev (cm y x) (cm (cm y x) x) := by
  obtain ⟨g,rfl,rfl,_,_,m⟩ := PC.Good.of_finite PC.step H h x y
  obtain ⟨p,q,r⟩ := products
  have u := m 2 1 (by decide)
  have v := m 3 1 (by decide)
  rw [p,PC.vcons,show PC.value g [] = 1 from rfl, mul_one] at u
  rw [q,PC.vcons,show PC.value g [] = 1 from rfl, mul_one] at v
  have t := congrArg (PC.value g) r
  rw [PC.pcMul_ok h m,PC.pcMul_ok h m] at t
  rw [u,v]
  simpa only [Rev, PC.vcons, show PC.value g [] = 1 from rfl, mul_one,one_mul,mul_assoc] using t

end Burnside.Reversal

end Burnside5
