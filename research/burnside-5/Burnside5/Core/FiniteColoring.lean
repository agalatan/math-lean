-- Burnside5/Core/FiniteColoring.lean
import Burnside5.Core.Coloring
import Burnside5.Core.FiniteSupport
import Mathlib.Topology.Compactness.Compact

namespace Burnside5

namespace Burnside.Fibers
open Subgroup Residual LF
variable {G : Type} [Group G] {I : Type} [Fintype I] {u v : G}

def pairs (E : Set G) (c : G → I) (i : I) : Set (K G) :=
  {z | ∃ p ∈ E, ∃ q ∈ E, c p = i ∧ c q = i ∧ p⁻¹*q = z.val}

private theorem finite_points [Group.FG G] [(K G).FiniteIndex] (h : Five G)
    (hu : differences u (K G) = K G) (hv : differences v (K G) = K G)
    (a : G) (c : G → I) :
    ∃ E : Set G, E ⊆ values u v a ∧ E.Finite ∧ ∃ i, normalClosure (pairs E c i) = ⊤ := by
  obtain ⟨i,hi⟩ := monochromatic h hu hv a c
  obtain ⟨s,hs,fs,gen⟩ := finite_support hi
  let : Finite s := Set.finite_coe_iff.mpr fs
  have witnesses (z : s) : ∃ p q : G, p ∈ values u v a ∧ q ∈ values u v a ∧
      c p = i ∧ c q = i ∧ p⁻¹*q = z.val.val := by
    obtain ⟨p,hp,q,hq,eq⟩ := hs z.property
    exact ⟨p,q,hp,hq,eq⟩
  choose p q hp hq he using witnesses
  refine ⟨Set.range p ∪ Set.range q,Set.union_subset ?_ ?_,
    (Set.finite_range p).union (Set.finite_range q),i,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact hp z
  · rintro _ ⟨z,rfl⟩
    exact hq z
  apply top_unique
  refine gen.ge.trans (normalClosure_mono ?_)
  intro z hz
  let w : s := ⟨z,hz⟩
  exact ⟨p w,Set.mem_union_left _ (Set.mem_range_self w),q w,
    Set.mem_union_right _ (Set.mem_range_self w),he w⟩

/-- The order of quantifiers is uniform. Choose the finite set before
seeing the coloring, with no bound assumed on the size of the residual. -/
theorem finite_pattern [Group.FG G] [(K G).FiniteIndex] (h : Five G)
    (hu : differences u (K G) = K G) (hv : differences v (K G) = K G)
    (a : G) (I : Type) [Fintype I] :
    ∃ E : Set G, E ⊆ values u v a ∧ E.Finite ∧
      ∀ c : G → I, ∃ i, normalClosure (pairs E c i) = ⊤ := by
  classical
  let : TopologicalSpace I := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  let : CompactSpace I := Finite.compactSpace
  choose E sub fin i gen using fun c : G → I => finite_points h hu hv a c
  let U := fun c : G → I => ⋂ z : E c, {d : G → I | d z.val = c z.val}
  have op (c : G → I) : IsOpen (U c) := by
    have := Set.finite_coe_iff.mpr (fin c)
    apply isOpen_iInter_of_finite
    intro z
    have e : Continuous (fun d : G → I => d z.val) := continuous_apply _
    exact (isOpen_discrete ({c z.val} : Set I)).preimage e
  have covers : Set.univ ⊆ ⋃ c, U c := by
    intro c _
    exact Set.mem_iUnion.mpr ⟨c,Set.mem_iInter.mpr (fun z => rfl)⟩
  obtain ⟨L,hl⟩ := isCompact_univ.elim_finite_subcover U op covers
  refine ⟨⋃ c ∈ (L : Set (G → I)), E c,?_,L.finite_toSet.biUnion (fun c _ => fin c),?_⟩
  · intro p hp
    obtain ⟨c,_,he⟩ := Set.mem_iUnion₂.mp hp
    exact sub c he
  intro d
  obtain ⟨c,hc,hd⟩ := Set.mem_iUnion₂.mp (hl (Set.mem_univ d))
  refine ⟨i c,top_unique ((gen c).ge.trans (normalClosure_mono ?_))⟩
  have eq (z : G) (hz : z ∈ E c) : d z = c z :=
    Set.mem_iInter.mp hd ⟨z,hz⟩
  rintro z ⟨p,hp,q,hq,cp,cq,e⟩
  exact ⟨p,Set.mem_iUnion₂.mpr ⟨c,hc,hp⟩,q,Set.mem_iUnion₂.mpr ⟨c,hc,hq⟩,
    (eq p hp).trans cp,(eq q hq).trans cq,e⟩

theorem self_pattern (h : Five G) {x y : G} (gen : closure ({x,y} : Set G) = ⊤)
    (I : Type) [Fintype I] :
    ∃ E : Set G, E ⊆ cm x '' (cj x '' (K G : Set G)) ∧ E.Finite ∧
      ∀ c : G → I, ∃ i, normalClosure (pairs E c i) = ⊤ := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  simpa only [values,mul_one,Set.image_image,Function.comp_def] using
    finite_pattern h (generator h gen) (generator h gen) 1 I

end Burnside.Fibers

end Burnside5
