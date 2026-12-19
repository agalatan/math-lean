-- Burnside5/Core/Fibers.lean
import Burnside5.Core.AxisDifferences

namespace Burnside5

namespace Burnside.Fibers
open Subgroup Residual LF Axis
variable {G : Type} [Group G]

def shifts (u v a : G) : Set G :=
  (fun k => (cm u (cj v a))⁻¹ * cm u (cj v (k*a))) '' (K G : Set G)

theorem shift_identity (u v a k : G) :
    (cm u (cj v a))⁻¹ * cm u (cj v (k*a)) =
      cm (cj u (cj v a)) (cj (cm v k) a) := by
  unfold cm cj
  group

theorem shift_mem (u v a : G) : shifts u v a ⊆ K G := by
  rintro _ ⟨k,hk,rfl⟩
  have ht : cm v k ∈ K G := differences_le v (subset_closure ⟨k,hk,rfl⟩)
  change (cm u (cj v a))⁻¹ * cm u (cj v (k*a)) ∈ K G
  rw [shift_identity]
  exact differences_le _ (subset_closure ⟨_,(inferInstance : (K G).Normal).conj_mem' _ ht a,rfl⟩)

theorem conj_generate {u : G} (hu : differences u (K G) = K G) (a : G) :
    differences (cj u a) (K G) = K G := by
  have inc : K G ≤ (differences (cj u a) (K G)).comap (MulAut.conj a⁻¹).toMonoidHom := by
    conv_lhs => rw [← hu]
    apply (closure_le _).mpr
    rintro _ ⟨k,hk,rfl⟩
    change a⁻¹ * cm u k * (a⁻¹)⁻¹ ∈ differences (cj u a) (K G)
    exact subset_closure ⟨_,(inferInstance : (K G).Normal).conj_mem' _ hk a,by unfold cm cj; group⟩
  apply le_antisymm (differences_le _)
  intro k hk
  have e := inc ((inferInstance : (K G).Normal).conj_mem _ hk a)
  change a⁻¹ * (a*k*a⁻¹) * (a⁻¹)⁻¹ ∈ differences (cj u a) (K G) at e
  rwa [show a⁻¹ * (a*k*a⁻¹) * (a⁻¹)⁻¹ = k by group] at e

theorem mixed {u v : G} (hu : differences u (K G) = K G)
    (hv : differences v (K G) = K G) (a : G) : normalClosure (shifts u v a) = K G := by
  let L := normalClosure (shifts u v a)
  let f := QuotientGroup.mk' L
  let z := cj u (cj v a)
  let C := (centralizer ({f z} : Set _)).comap f
  have inc : K G ≤ C.comap (MulAut.conj a⁻¹).toMonoidHom := by
    conv_lhs => rw [← hv]
    apply (closure_le _).mpr
    rintro _ ⟨k,hk,rfl⟩
    have mem : cm z (cj (cm v k) a) ∈ L := by
      rw [show z = cj u (cj v a) from rfl,← shift_identity]
      exact subset_normalClosure ⟨k,hk,rfl⟩
    have he : f (cm z (cj (cm v k) a)) = 1 := (QuotientGroup.eq_one_iff _).mpr mem
    change f (a⁻¹ * cm v k * (a⁻¹)⁻¹) ∈ centralizer ({f z} : Set _)
    apply mem_centralizer_singleton_iff.mpr
    apply Commute.symm
    apply Square.cm_eq_one.mp
    simpa only [cm,cj,inv_inv,map_inv,map_mul] using he
  apply le_antisymm (normalClosure_le_normal (shift_mem _ _ _))
  conv_lhs => rw [← conj_generate hu (cj v a)]
  apply (closure_le _).mpr
  rintro _ ⟨k,hk,rfl⟩
  have e := inc ((inferInstance : (K G).Normal).conj_mem _ hk a)
  change a⁻¹ * (a*k*a⁻¹) * (a⁻¹)⁻¹ ∈ C at e
  rw [show a⁻¹ * (a*k*a⁻¹) * (a⁻¹)⁻¹ = k by group] at e
  have h := Square.cm_eq_one.mpr (mem_centralizer_singleton_iff.mp
    (show f k ∈ centralizer ({f z} : Set _) from e)).symm
  apply (QuotientGroup.eq_one_iff _).mp
  change f (cm z k) = 1
  simpa only [cm,cj,map_inv,map_mul] using h

end Burnside.Fibers

end Burnside5
