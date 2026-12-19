-- Burnside5/Core/AxisConclusion.lean
import Burnside5.Core.AxisResidual
import Burnside5.Core.AxisWeight

namespace Burnside5

namespace Burnside.Axis
open Subgroup Residual LF TwoRows
variable {G : Type} [Group G] {x y : G}

theorem generate (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (i : Bool) {H : Subgroup G} (s : H.IsSubnormal) (m : w i x y ∈ H) (le : H ≤ N (w i x y)) :
    normalClosure (errors (w i x y) H) = K G := by
  have := finite_mod h gen s m
  have : (normalClosure (errors (w i x y) H)).FiniteIndex := finiteIndex_of_finite_quotient
  apply le_antisymm _ (K_le _)
  apply normalClosure_le_normal
  exact fun _ ha => upper h gen (weight h i x y) (errors_upper _ le ha)

theorem triple (h : Five G) (gen : closure ({x,y} : Set G) = ⊤) (i : Bool) :
    ⁅⁅N (w i x y),N (w i x y)⁆,N (w i x y)⁆ = K G := by
  apply le_antisymm (upper h gen (weight h i x y))
  have s := (inferInstance : (N (w i x y)).Normal).isSubnormal
  rw [← generate h gen i s (mem _) le_rfl]
  exact normalClosure_le_normal (errors_upper _ le_rfl)

theorem internal (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (i : Bool) {H : Subgroup G} (s : H.IsSubnormal) (m : w i x y ∈ H) (le : H ≤ N (w i x y)) :
    normalClosure ((K G).subtype ⁻¹' errors (w i x y) H) = ⊤ := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  apply (JI.ambient_iff_internal h _).mp
  have e : (K G).subtype '' ((K G).subtype ⁻¹' errors (w i x y) H) = errors (w i x y) H := by
    refine Set.image_preimage_eq_of_subset ?_
    intro z hz
    have hz' : z ∈ K G := upper h gen (weight h i x y) (errors_upper _ le hz)
    exact ⟨⟨z,hz'⟩,rfl⟩
  rw [e]
  exact finite_mod h gen s m

theorem test (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (i : Bool) {H : Subgroup G} (s : H.IsSubnormal) (m : w i x y ∈ H) (le : H ≤ N (w i x y)) :
    Finite G ↔ ∀ a ∈ H, cm (w i x y) (cj (w i x y) a) = 1 := by
  constructor
  · intro fin a ha
    have e : cm (w i x y) (cj (w i x y) a) ∈ K G :=
      upper h gen (weight h i x y) (errors_upper _ le ⟨a,ha,rfl⟩)
    exact MonoidHom.mem_ker.mp (finite_image_kills_K (MonoidHom.id G) e)
  intro e
  apply finite_of_local h gen (i:=i)
  apply errors_force h s m
  rintro _ ⟨a,ha,rfl⟩
  change cm (w i x y) (cj (w i x y) a) ∈ radical G
  exact (e a ha).symm ▸ (radical G).one_mem

end Burnside.Axis

end Burnside5
