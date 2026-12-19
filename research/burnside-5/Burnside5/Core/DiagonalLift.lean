-- Burnside5/Core/DiagonalLift.lean
import Burnside5.Core.FC
import Burnside5.Core.LiftGenerating

namespace Burnside5

/-!
For a finitely generated group, surjectivity modulo the union of finite
normal subgroups guarantees finite index. In exponent five, finite
Frattini theory then reduces the lifting question to abelianization.
-/
namespace Burnside.FC
open Subgroup Residual

variable {B : Type*} [Group B] [Group.FG B] {H : Subgroup B}

theorem finite_index_of_surj (sur : H.map (QuotientGroup.mk' (radical B)) = ⊤) :
    H.FiniteIndex := by
  obtain ⟨s,gen,hs⟩ := Group.fg_iff.mp (inferInstance : Group.FG B)
  have pick (x : B) : ∃ h ∈ H, h⁻¹ * x ∈ radical B := by
    let π := QuotientGroup.mk' (radical B)
    have hx : π x ∈ H.map π := by rw [show H.map π = ⊤ from sur]; exact mem_top _
    obtain ⟨h,hh,eq⟩ := mem_map.mp hx
    exact ⟨h,hh,QuotientGroup.eq.mp eq⟩
  choose h hh hr using pick
  let z : B → B := fun x => (h x)⁻¹ * x
  have incl : z '' s ⊆ radical B := by
    rintro _ ⟨x, _, rfl⟩
    exact hr x
  obtain ⟨M,hn,hf,hM⟩ := finite_normal_cover (hs.image z) incl
  have total : M ⊔ H = ⊤ := by
    apply top_unique
    rw [← gen]
    apply (closure_le _).mpr
    intro x hx
    rw [sup_comm]
    exact mem_sup_of_normal_right.mpr ⟨h x,hh x,z x,hM ⟨x,hx,rfl⟩,by simp [z]⟩
  apply finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_surjective (fun m : M => (QuotientGroup.mk m.val : B ⧸ H))
  intro q
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
  have hx : x ∈ M ⊔ H := by rw [total]; exact mem_top _
  obtain ⟨m,hm,h',hh',rfl⟩ := mem_sup_of_normal_left.mp hx
  exact ⟨⟨m,hm⟩, (QuotientGroup.mk_mul_of_mem m hh').symm⟩

theorem lift_subgroup (five : Five B) {H : Subgroup B}
    (sur : H.map (QuotientGroup.mk' (radical B)) = ⊤)
    (ab : H ⊔ _root_.commutator B = ⊤) : H = ⊤ := by
  have : H.FiniteIndex := finite_index_of_surj sur
  let q := QuotientGroup.mk' H.normalCore
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have g : H.map q ⊔ _root_.commutator (B ⧸ H.normalCore) = ⊤ := by
    have h := congrArg (Subgroup.map q) ab
    rw [Subgroup.map_sup, _root_.map_commutator_eq, Subgroup.map_top,
      MonoidHom.range_eq_top.mpr hq] at h
    exact h
  have e := finite_frattini (five_of_surjective five q hq) g
  have t := congrArg (Subgroup.comap q) e
  rw [Subgroup.comap_map_eq, Subgroup.comap_top, show q.ker = H.normalCore from QuotientGroup.ker_mk' _,
    sup_eq_left.mpr H.normalCore_le] at t
  exact t

end Burnside.FC

end Burnside5
