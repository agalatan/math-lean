-- codex-2f29. Every finite test admits a fifth-power replacement of each handle.
import SignLength
namespace Burnside5.Burnside.Cycles
open Subgroup Free Residual

theorem verbalEq : fifthWords = Free.relations := by
  let S := Set.range fun w : Words => w^5
  have n : (closure S).Normal := by
    constructor
    intro x hx g
    let f := (MulAut.conj g).toMonoidHom
    have le : closure S ≤ (closure S).comap f := by
      apply (closure_le _).mpr
      rintro _ ⟨w,rfl⟩
      change f (w^5) ∈ closure S
      rw [map_pow]
      exact subset_closure ⟨_,rfl⟩
    exact le hx
  change closure S = normalClosure S
  exact le_antisymm closure_le_normalClosure (normalClosure_le_normal subset_closure)

def preResidual : Subgroup Words := (K B).comap Free.π

theorem fifthLePre : fifthWords ≤ preResidual := by
  rw [verbalEq]
  intro w hw
  change Free.π w ∈ K B
  have e : Free.π w = 1 := (QuotientGroup.eq_one_iff _).mpr hw
  rw [e]
  exact one_mem _

theorem replaceModulo (L : Subgroup Words) [L.FiniteIndex] (w : Words)
    (hw : w ∈ preResidual) : ∃ t ∈ fifthWords, w * t⁻¹ ∈ L := by
  have : (L.map Free.π).FiniteIndex :=
    FiniteIndex.map_of_surjective L (QuotientGroup.mk'_surjective Free.relations)
  change Free.π w ∈ K B at hw
  obtain ⟨u,hu,eq⟩ := K_le (L.map Free.π) hw
  refine ⟨u⁻¹*w,?_,?_⟩
  · rw [verbalEq]
    apply (QuotientGroup.eq_one_iff _).mp
    change Free.π (u⁻¹*w) = 1
    rw [map_mul,map_inv,eq,inv_mul_cancel]
  · rw [mul_inv_rev,inv_inv,mul_inv_cancel_left]; exact hu

theorem replaceFinite {D : Type*} [Group D] [Finite D] (f : Words →* D)
    (w : Words) (hw : w ∈ preResidual) : ∃ t ∈ fifthWords, f t = f w := by
  obtain ⟨t,ht,eq⟩ := replaceModulo f.ker w hw
  rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one] at eq
  exact ⟨t,ht,eq.symm⟩

theorem replaceInside (hi : (K B).FiniteIndex) {D : Type*} [Group D] [Finite D]
    (f : preResidual →* D) (w : preResidual) :
    ∃ t : preResidual, t.val ∈ fifthWords ∧ f t = f w := by
  have : preResidual.FiniteIndex := by unfold preResidual; infer_instance
  let L := f.ker.map preResidual.subtype
  have : L.FiniteIndex := by
    unfold L
    rw [finiteIndex_iff,index_map_subtype]
    exact mul_ne_zero f.ker.index_ne_zero preResidual.index_ne_zero
  obtain ⟨t,ht,u,hu,eq⟩ := replaceModulo L w.val w.property
  let v : preResidual := ⟨t,fifthLePre ht⟩
  have e : u = w*v⁻¹ := Subtype.ext eq
  change u ∈ f.ker at hu
  rw [e,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one] at hu
  exact ⟨v,ht,hu.symm⟩

#print axioms verbalEq
#print axioms fifthLePre
#print axioms replaceModulo
#print axioms replaceFinite
#print axioms replaceInside
end Burnside5.Burnside.Cycles
