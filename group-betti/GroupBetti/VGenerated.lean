-- group-betti/GroupBetti/VGenerated.lean
import GroupBetti.VClosed

/-! # Concrete subgroup von Neumann algebras

The algebra is defined by the bicommutant of the left translations
on the ambient Hilbert space. Fourier support is used to prove an
equality of bundled von Neumann algebras.
-/

noncomputable section
namespace GroupBetti.MW.VN
open scoped lp Classical Pointwise

variable {G : Type*} [Group G] {N : VonNeumannAlgebra (V G)}

private def subgroupCommutant (H : Subgroup G) : VonNeumannAlgebra (V G) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (lhs '' (H : Set G))
  centralizer_centralizer' := by
    let A := StarSubalgebra.centralizer ℂ (lhs '' (H : Set G))
    change Set.centralizer (Set.centralizer (A : Set (Op G))) = (A : Set (Op G))
    unfold A
    rw [StarSubalgebra.coe_centralizer,Set.centralizer_centralizer_centralizer]

/-- The copy of the subgroup algebra on ℓ²(G). -/
def groupVN (H : Subgroup G) : VonNeumannAlgebra (V G) :=
  (subgroupCommutant H).commutant

theorem coe_groupVN (H : Subgroup G) :
    (groupVN H : Set (Op G)) = Set.centralizer (Set.centralizer (lhs '' (H : Set G))) := by
  have hs : star (lhs '' (H : Set G)) ⊆ lhs '' (H : Set G) := by
    intro a ha
    obtain ⟨g,hg,he⟩ := Set.mem_star.mp ha
    refine ⟨g⁻¹,H.inv_mem hg,?_⟩
    rw [← lhs_star,he,star_star]
  rw [groupVN,VonNeumannAlgebra.coe_commutant]
  change Set.centralizer (StarSubalgebra.centralizer ℂ (lhs '' (H : Set G)) : Set (Op G)) = _
  rw [StarSubalgebra.coe_centralizer,Set.union_eq_self_of_subset_right hs]

theorem lhs_mem_groupVN {H : Subgroup G} {g : G} (hg : g ∈ H) : lhs g ∈ groupVN H := by
  rw [← SetLike.mem_coe,coe_groupVN]
  exact Set.subset_centralizer_centralizer ⟨g,hg,rfl⟩

/-- The universal property relative to the ambient representation. -/
theorem groupVN_le {H : Subgroup G} (h : ∀ g ∈ H, lhs g ∈ N) : groupVN H ≤ N := by
  have hs : lhs '' (H : Set G) ⊆ (N : Set (Op G)) := by
    rintro _ ⟨g,hg,rfl⟩
    exact h g hg
  change (groupVN H : Set (Op G)) ⊆ (N : Set (Op G))
  rw [coe_groupVN]
  exact (Set.centralizer_subset (Set.centralizer_subset hs)).trans
    (VonNeumannAlgebra.centralizer_centralizer N).subset

/-- An ℓ² vector is in a closed subspace if the latter contains each
basis vector in the support. No countability hypothesis is needed. -/
theorem space_of_support {v : V G} (h : ∀ g, v g ≠ 0 → e g ∈ space N) : v ∈ space N := by
  refine HasSum.mem (s:=space N) (columns N).isClosed_topologicalClosure ?_
    (lp.hasSum_single ENNReal.ofNat_ne_top v)
  intro x
  by_cases hx : v x = 0
  · rw [hx,lp.single_zero]
    exact (space N).zero_mem
  have hu := (space N).smul_mem (v x) (h x hx)
  rw [e,← lp.single_smul,smul_eq_mul,mul_one] at hu
  exact hu

theorem eq_groupVN (hs : Standard N) (H : Subgroup G)
    (h1 : ∀ a ∈ N, ∀ g, vec a g ≠ 0 → g ∈ H)
    (h2 : ∀ g ∈ H, lhs g ∈ N) : N = groupVN H := by
  have hle := groupVN_le h2
  have hstd : Standard (groupVN H) := fun a ha => hs a (hle ha)
  refine le_antisymm ?_ hle
  intro a ha
  apply (in_iff hstd (hs a ha)).mpr
  exact space_of_support fun g hg =>
    (lhs_mem_iff hstd g).mp (lhs_mem_groupVN (h1 a ha g hg))

end GroupBetti.MW.VN
