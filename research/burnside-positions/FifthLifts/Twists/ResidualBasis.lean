-- codex-2f29, #164. Explicit ordinary generating lists in both signs of #163.
import Kernel

namespace Fifth.Kernel
open Subgroup Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients
open Syllable Table Residual

variable (pos : Bool)

private theorem subset {G : Type} [Group G] (x y : G)
    (φ : G →* Model3125) (mx : φ x = modelU0) (my : φ y = modelA0) :
    closure {g | g ∈ generators pos x y} ≤ φ.ker := by
  apply (closure_le _).mpr
  intro g hg
  change g ∈ generators pos x y at hg
  rw [generators,List.mem_cons] at hg
  change φ g = 1
  rcases hg with rfl | hg
  · rw [FortyTwo.naturality,mx,my]
    exact (eval_W model3125_five modelU0 modelA0).symm.trans closes_W
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    have e : φ (cm y (cj y x)) = 1 := by
      simp only [cm,cj,map_inv,map_mul,mx,my]
      exact Triangle.cm_one_iff.mpr model3125_commute_adj
    dsimp only [conjugate]
    rw [map_mul,map_mul,map_inv,e,mul_one,mul_inv_cancel]

def basis : List (TwistGroup (exponent pos)) :=
  generators pos (twistU (exponent pos)) (twistA (exponent pos))

theorem ordinary :
    closure {g | g ∈ basis pos} = K (TwistGroup (exponent pos)) := by
  let j := exponent pos
  obtain ⟨ha,hu,_⟩ := twistGroup_lift_spec j model3125_five modelA0 modelU0
    (model3125_twistTest j)
  rw [twistGroup_K_eq_toModel_ker]
  refine le_antisymm (subset pos (twistU j) (twistA j) (twistGroupToModel j) hu ha) ?_
  exact generate pos (twistU j) (twistA j) (twistGroup_five j) (twistGroup_twistTest j)
    (by rw [Set.pair_comm,twistGroup_generated]) (twistGroupToModel j) hu ha

theorem positive :
    (basis true).length = 13 ∧
    closure {g | g ∈ basis true} = K (TwistGroup 2) :=
  ⟨by simp [basis,generators,starts],ordinary true⟩

theorem negative :
    (basis false).length = 15 ∧
    closure {g | g ∈ basis false} = K (TwistGroup (-2)) :=
  ⟨by simp [basis,generators,starts],ordinary false⟩

#print axioms ordinary
#print axioms positive
#print axioms negative
end Fifth.Kernel
