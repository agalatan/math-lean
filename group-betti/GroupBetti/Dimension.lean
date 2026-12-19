-- group-betti/GroupBetti/Dimension.lean
import GroupBetti.DimModel
import GroupBetti.DimLattice
import GroupBetti.DimRank

/-! # Realization of all the dimension rules by the regular trace -/
noncomputable section
namespace GroupBetti.MW.BP

def canonical (G : Type*) [Group G] : Dimension G where
  dim U := dim (liftPair U)
  mono := fun _ _ h => dim_mono (Submodule.comap_mono h)
  meet U V hu hv hcu hcv := by
    rw [lift_inf]
    exact dim_meet rank _ _ (lift_inv hu) (lift_inv hv) (lift_closed hcu) (lift_closed hcv)
  join U V hu hv := by
    rw [lift_sup]
    exact dim_join rank _ _ (lift_inv hu) (lift_inv hv)
  trace U _ := lift_trace U
  image := image_bound rank dim_mono

theorem bad_of_trace {G : Type*} [Group G] {a b : G} {l : ℕ} (hp : l.Prime)
    (hg : IsPGroup l G) (hgen : Subgroup.closure ({a,b} : Set G) = ⊤)
    (hd : 2 - 1 / (l:ℝ) < dim (liftPair (Z a b))) :
    BadRegular G ∧ ¬ BPzero G := by
  have H := large_pair (canonical G) hp hg hgen hd
  exact ⟨H,H.not_BPzero⟩

end GroupBetti.MW.BP
