-- group-betti/GroupBetti/VClosed.lean
import GroupBetti.VAlgebra

/-! # Recovering algebra membership from a single column

Column convergence implies convergence on every basis vector for the
operators and their adjoints. To pass to the bicommutant it suffices to
test against pairs of basis vectors. No uniform operator norm estimate
on the approximants is required.
-/

namespace GroupBetti.MW.VN
open Filter
open scoped lp Classical Topology ComplexInnerProductSpace

variable {G : Type*} [Group G] {N : VonNeumannAlgebra (V G)}

theorem mem_columns_iff {v : V G} : v ∈ columns N ↔ ∃ a : Op G, a ∈ N ∧ vec a = v := by
  exact Submodule.mem_map

theorem vec_mem {a : Op G} (ha : a ∈ N) : vec a ∈ space N :=
  (columns N).le_topologicalClosure (mem_columns_iff.mpr ⟨a,ha,rfl⟩)

theorem mem_space_iff {v : V G} :
    v ∈ space N ↔ ∃ a : ℕ → Op G, (∀ n, a n ∈ N) ∧
      Tendsto (fun n => vec (a n)) atTop (𝓝 v) := by
  change v ∈ closure (columns N : Set (V G)) ↔ _
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨w,hw,hv⟩
    choose a ha he using fun n => mem_columns_iff.mp (hw n)
    exact ⟨a,ha,by simpa only [he]⟩
  · rintro ⟨a,ha,hv⟩
    exact ⟨_,fun n => mem_columns_iff.mpr ⟨a n,ha n,rfl⟩,hv⟩

omit [Group G] in
private theorem basis_read (h : G) (v : V G) : ⟪e h, v⟫ = v h := by
  rw [e,lp.inner_single_left,RCLike.inner_apply,map_one,mul_one]

omit [Group G] in
/-- Passing commutation to a limit on the basis. This applies to any
sequence of operators converging together with its adjoint on that basis. -/
theorem commute_basis_limit {a T : Op G} {x : ℕ → Op G}
    (hT : ∀ n, x n * T = T * x n)
    (hx : ∀ g, Tendsto (fun n => x n (e g)) atTop (𝓝 (a (e g))))
    (hy : ∀ h, Tendsto (fun n => star (x n) (e h)) atTop (𝓝 (star a (e h))))
    (g : G) : (T*a) (e g) = (a*T) (e g) := by
  apply lp.ext
  funext h
  have he (n : ℕ) : ⟪e h, T (x n (e g))⟫ = ⟪star (x n) (e h), T (e g)⟫ := by
    rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
    change ⟪e h, (T*x n) (e g)⟫ = ⟪e h, (x n*T) (e g)⟫
    rw [hT]
  have hl := (tendsto_const_nhds (x:=e h)).inner (𝕜:=ℂ)
    ((T.continuous.tendsto _).comp (hx g))
  have hr := (hy h).inner (𝕜:=ℂ) (tendsto_const_nhds (x:=T (e g)))
  have eq := tendsto_nhds_unique (hl.congr' (Eventually.of_forall he)) hr
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left,
    basis_read,basis_read] at eq
  exact eq

theorem basis_limit {a : Op G} {x : ℕ → Op G}
    (ha : InLG a) (hx : ∀ n, InLG (x n))
    (h : Tendsto (fun n => vec (x n)) atTop (𝓝 (vec a))) (g : G) :
    Tendsto (fun n => x n (e g)) atTop (𝓝 (a (e g))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine h.congr' (Eventually.of_forall fun n => ?_)
  exact (column_norm g ((hx n).sub ha)).symm

theorem adj_basis_limit {a : Op G} {x : ℕ → Op G}
    (ha : InLG a) (hx : ∀ n, InLG (x n))
    (h : Tendsto (fun n => vec (x n)) atTop (𝓝 (vec a))) (g : G) :
    Tendsto (fun n => star (x n) (e g)) atTop (𝓝 (star a (e g))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have he := adj_column_norm g ((hx n).sub ha)
  rw [ContinuousLinearMap.star_eq_adjoint,map_sub] at he
  exact he.symm

/-- A bounded group convolution operator belongs to the algebra exactly
when its first column is in the Hilbert closure of the algebra's columns. -/
theorem in_iff (hs : Standard N) {a : Op G} (ha : InLG a) :
    a ∈ N ↔ vec a ∈ space N := by
  refine ⟨vec_mem,fun h => ?_⟩
  obtain ⟨x,hx,ht⟩ := mem_space_iff.mp h
  have hc : ∀ n, InLG (x n) := fun n => hs _ (hx n)
  rw [← N.commutant_commutant,VonNeumannAlgebra.mem_commutant_iff]
  intro T hT
  exact op_ext (commute_basis_limit
    (fun n => VonNeumannAlgebra.mem_commutant_iff.mp hT _ (hx n))
    (basis_limit ha hc ht) (adj_basis_limit ha hc ht))

theorem lhs_mem_iff (hs : Standard N) (g : G) :
    lhs g ∈ N ↔ e g ∈ space N := by
  rw [in_iff hs (lhs_inLG g),vec_lhs]

end GroupBetti.MW.VN
