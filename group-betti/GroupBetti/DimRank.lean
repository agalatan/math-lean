-- group-betti/GroupBetti/DimRank.lean
import GroupBetti.DimTrace
import GroupBetti.DimKernel
import GroupBetti.DimGraphLimit

/-! # Rank–nullity in two columns
Cyclically exchanging the regularized inverse and the operator shows
that the sum of the two regularized traces is exactly two, before passing
to the limit. No closed range hypothesis is required.
-/
noncomputable section
namespace GroupBetti.MW.BP
open Filter
open scoped RealInnerProductSpace Topology
variable {G : Type*} [Group G]

private theorem rank_regularized (T : Op G) (ht : Eqv T)
    (A : ℕ → Op G) (ha : ∀ n, Eqv (A n))
    (hk : ∀ v : E G, Tendsto (fun n : ℕ => ⟪v - (n:ℝ) • A n (T v),v⟫)
      atTop (𝓝 ⟪π T.ker v,v⟫))
    (hr : ∀ v : E G, Tendsto (fun n : ℕ => ⟪(n:ℝ) • T (A n v),v⟫)
      atTop (𝓝 ⟪π T.range v,v⟫)) :
    dim T.ker + dim T.range = 2 := by
  have h := ((hk (d₁ G)).add (hk (d₂ G))).add ((hr (d₁ G)).add (hr (d₂ G)))
  apply tendsto_nhds_unique h
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  have h₁ : ⟪d₁ G,d₁ G⟫ = 1 := by simp [d₁,δ]
  have h₂ : ⟪d₂ G,d₂ G⟫ = 1 := by simp [d₂,δ]
  have hc := cyclic ht (ha n)
  simp only [tr,ContinuousLinearMap.comp_apply] at hc
  simp only [inner_sub_left,real_inner_smul_left,h₁,h₂]
  linarith only [congrArg (fun x : ℝ => (n:ℝ)*x) hc]


theorem rank (T : Op G) (ht : Eqv T) : dim T.ker + dim T.range = 2 :=
  rank_regularized T ht (S T) (S_eqv ht) (kernel_limit T) (graph_limit T)

end GroupBetti.MW.BP
