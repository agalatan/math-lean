-- Burnside5/Core/EdgeTwoInternal.lean
import Burnside5.Core.TwoEdge
import Burnside5.Core.EdgeOrbit

namespace Burnside5.Burnside.TwoEdge
open Subgroup Residual
variable {G : Type} [Group G] {a t : G}

def edgeWords (a t : G) : Set G :=
  let b := cj a t
  let c := cj b t
  let d := Engel.seq c b 6
  {d, cj d b⁻¹}

def two (a t : G) : Set G := cm a '' edgeWords a t

/-- Both conjugators already lie in the residual of the next edge. -/
theorem edge_mem (h : Five G) (a t : G) (E : Subgroup G)
    (eq : E = closure ({cj a t,cj (cj a t) t} : Set G)) :
    edgeWords a t ⊆ (K E).map E.subtype := by
  let b : E := ⟨cj a t,by rw [eq]; exact subset_closure (by simp)⟩
  let c : E := ⟨cj (cj a t) t,by rw [eq]; exact subset_closure (by simp)⟩
  let d := Engel.seq c b 6
  have he : Five E := fun g => Subtype.ext (h g.val)
  have hd : d ∈ K E := Engel.six_mem_any he _ _
  have act (u : E) : cj d u ∈ K E := by
    simpa only [cj,inv_inv] using (inferInstance : (K E).Normal).conj_mem d hd u⁻¹
  simp only [edgeWords,Set.insert_subset_iff,Set.singleton_subset_iff]
  exact ⟨⟨d,hd,rfl⟩,⟨cj d b⁻¹,act b⁻¹,rfl⟩⟩

theorem inK (h : Five G) (a t : G) : two a t ⊆ K G := by
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨k,hk,rfl⟩ := edge_mem h a t _ rfl hw
  exact Axis.differences_le a (subset_closure ⟨k.val,K_le_comap (closure ({cj a t,cj (cj a t) t} : Set G)).subtype hk,rfl⟩)

theorem quotient_two (h : Five G) (gen : closure ({a,t} : Set G) = ⊤) :
    Finite (G ⧸ normalClosure (two a t)) := by
  let L := normalClosure (two a t)
  let q := QuotientGroup.mk' L
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective L
  have all (w : G) (hw : w ∈ edgeWords a t) : Commute (q a) (q w) := by
    have kill : q (cm a w) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure ⟨w,hw,rfl⟩)
    have z : cm (q a) (q w) = 1 := by
      simpa only [cm,cj,map_inv,map_mul] using kill
    exact (cm_eq_one_iff.mp z).symm
  let b := cj a t
  let c := cj b t
  let d := Engel.seq c b 6
  have v := all d (by simp [edgeWords,d,b,c])
  have vp := all (cj d b⁻¹) (by simp [edgeWords,d,b,c])
  simp only [d,c,b,cj,Engel.naturality,map_mul,map_inv] at v vp
  have fin := finite_of_two (five_of_surjective h q sur) (q a) (q t) v vp
  rw [generated_of_surjective gen q sur] at fin
  exact Finite.of_surjective (⊤ : Subgroup (G ⧸ L)).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

theorem ordinary (h : Five G) (gen : closure ({a,t} : Set G) = ⊤) :
    normalClosure (two a t) = K G := by
  have := finiteIndex_iff_finite_quotient.mpr (quotient_two h gen)
  exact le_antisymm (normalClosure_le_normal (inK h a t)) (K_le _)

/-- The two commutators normally generate the residual internally. -/
theorem internal (h : Five G) (gen : closure ({a,t} : Set G) = ⊤) :
    normalClosure ((K G).subtype ⁻¹' two a t) = ⊤ := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  apply (JI.ambient_iff_internal h _).mp
  have e : (K G).subtype '' ((K G).subtype ⁻¹' two a t) = two a t := by
    refine Set.image_preimage_eq_of_subset ?_
    intro z hz
    exact ⟨⟨z,inK h a t hz⟩,rfl⟩
  rw [e]
  exact quotient_two h gen

end Burnside5.Burnside.TwoEdge
