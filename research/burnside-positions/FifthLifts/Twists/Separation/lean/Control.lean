-- codex-2f29. A positive control with provable eventual collapse.
import SingleMark
import Separation

namespace Fifth.Separation
open Kernel Syllable Subgroup Burnside5.Burnside Residual
open Burnside5.Burnside.TwistTwoResidualAndQuotients

def edge : F :=
  let e := cm y (cj y x)
  cm e (cj e (cj y x))

def control (pos : Bool) (n : ℕ) :=
  stage pos ∅ n ⊔ closure {w | ∃ g, ball n g ∧ w = g * edge * g⁻¹}

variable (pos : Bool)
local notation "j" => exponent pos
local notation "T" => TwistGroup j

/-- The extra word alone normally generates the whole finite residual. -/
theorem edge_normal : normalClosure ({proj pos edge} : Set T) = K T := by
  let L := normalClosure ({proj pos edge} : Set T)
  let f := QuotientGroup.mk' L
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective L
  have ee : ∀ {H : Type} [Group H] (v : T →* H),
      v (proj pos edge) =
        let a := v (twistA j)
        let b := cj a (v (twistU j))
        cm (cm a b) (cj (cm a b) b) := by
    intro H _ v
    simp only [edge,cj,cm,map_mul,map_inv]
    rfl
  have ez : f (proj pos edge) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  rw [ee] at ez
  have gen : closure ({twistU j,twistA j} : Set T) = ⊤ := by
    rw [Set.pair_comm,twistGroup_generated]
  have finite := finite_of_mark_edge (five_of_surjective (twistGroup_five j) f sur)
    (f (twistU j)) (f (twistA j)) (Triangle.cm_one_iff.mp ez)
  rw [generated_of_surjective gen f sur] at finite
  have ft : Finite (T ⧸ L) :=
    Finite.of_surjective (⊤ : Subgroup (T ⧸ L)).subtype (fun g => ⟨⟨g,mem_top _⟩,rfl⟩)
  have := finiteIndex_iff_finite_quotient.mpr ft
  refine le_antisymm ?_ (K_le L)
  apply normalClosure_le_normal
  apply Set.singleton_subset_iff.mpr
  change proj pos edge ∈ K T
  rw [twistGroup_K_eq_toModel_ker,MonoidHom.mem_ker,ee]
  obtain ⟨ha,hu,_⟩ := twistGroup_lift_spec j model3125_five modelA0 modelU0
    (model3125_twistTest j)
  change twistGroupToModel j (twistA j) = modelA0 at ha
  change twistGroupToModel j (twistU j) = modelU0 at hu
  simp only [ha,hu,Triangle.cm_one_iff.mpr model3125_commute_adj]
  exact Triangle.cm_one_iff.mpr (Commute.one_left _)

/-- The control eventually kills each commutator, including the 26 under study. -/
theorem control_closes (s : String) : ∃ n, test s ∈ control pos n := by
  have inc : Monotone (control pos) := by
    intro a b hab
    refine sup_le_sup (grows pos ∅ hab) (closure_mono ?_)
    rintro w ⟨g,⟨l,hl,e⟩,hg⟩
    exact ⟨g,⟨l,hl.trans hab,e⟩,hg⟩
  rw [← mem_iSup_of_directed inc.directed_le]
  let M := ⨆ n, control pos n
  have ker : (proj pos).ker ≤ M := by
    intro g hg
    have hg' : g ∈ full pos ∅ := by
      rw [quotient_test,MonoidHom.mem_ker.mp hg]
      exact one_mem _
    obtain ⟨n,hn⟩ := (stage_iff pos ∅ g).mp hg'
    have l : stage pos ∅ n ≤ control pos n := le_sup_left
    exact le_iSup (control pos) n (l hn)
  have sub : K T ≤ M.map (proj pos) := by
    have sur : Function.Surjective (proj pos) :=
      (QuotientGroup.mk'_surjective (TwistRel j)).comp
        (QuotientGroup.mk'_surjective Free.relations)
    rw [← edge_normal,← Set.image_singleton,← map_normalClosure _ _ sur]
    apply map_mono
    rw [normalClosure]
    apply (closure_le _).mpr
    intro z hz
    obtain ⟨v,hv,hz'⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    obtain ⟨g,rfl⟩ := isConj_iff.mp hz'
    rw [Set.mem_singleton_iff.mp hv]
    obtain ⟨n,hn⟩ := exhaust g
    apply le_iSup (control pos) n
    have r : closure {w | ∃ u, ball n u ∧ w = u * edge * u⁻¹} ≤ control pos n := le_sup_right
    exact r (subset_closure ⟨g,hn,rfl⟩)
  have mem : test s ∈ (M.map (proj pos)).comap (proj pos) := by
    apply sub
    rw [proj_test,twistGroup_K_eq_toModel_ker,MonoidHom.mem_ker]
    obtain ⟨ha,hu,_⟩ := twistGroup_lift_spec j model3125_five modelA0 modelU0
      (model3125_twistTest j)
    change twistGroupToModel j (twistA j) = modelA0 at ha
    change twistGroupToModel j (twistU j) = modelU0 at hu
    have e : twistGroupToModel j (cm (twistA j) (cj (twistA j) (twistU j))) = 1 := by
      simp only [cm,cj,map_inv,map_mul,hu,ha]
      exact Triangle.cm_one_iff.mpr model3125_commute_adj
    have eq : twistGroupToModel j (testElement pos s) = 1 := by
      dsimp only [testElement]
      rw [map_mul,map_mul,e,mul_one,map_inv,mul_inv_cancel]
    simp only [cm,cj,map_inv,map_mul,eq,inv_one,one_mul,mul_one,inv_mul_cancel]
  rwa [comap_map_eq,sup_eq_left.mpr ker] at mem

#print axioms edge_normal
#print axioms control_closes

end Fifth.Separation
