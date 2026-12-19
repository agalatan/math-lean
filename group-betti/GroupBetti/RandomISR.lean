-- group-betti/GroupBetti/RandomISR.lean
import GroupBetti.RandomSparse
import GroupBetti.RandomApprox
import GroupBetti.RandomOff
import GroupBetti.RandomExtract

/-! # Invariant random von Neumann subalgebras
One conull set simultaneously supplies returns for all operators and decay
at all off-diagonal coordinates. No ergodicity assumption is required.
-/
noncomputable section
namespace MW.VN
open Filter MeasureTheory Fourier
open scoped ENNReal Classical Topology lp
variable {G Ω : Type*} [Group G] [Countable G] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (B : RandomVN G P)

theorem RandomVN.rigidity
    (ha : ∀ (I : Type) [Fintype I] (A : Finset G) (M : ℕ), ∃ X : I → G, Avoid X A M) :
    ∀ᵐ ω ∂P, ∃! H : Subgroup G, B.N ω = groupVN H := by
  obtain ⟨Y,hy⟩ := exists_sparse ha
  have hoff : ∀ᵐ ω ∂P, ∀ g h l : G, g ≠ 1 → h ≠ 1 → l ≠ 1 → (h,l) ≠ (g,g) →
      ∀ i : ∀ n, Ed n, Tendsto (fun n =>
        prj (B.N ω) (pair (diffAt Y n (i n)) g g) (pair (diffAt Y n (i n)) h l))
        atTop (𝓝 0) := by
    refine ae_all_iff.mpr fun g => ae_all_iff.mpr fun h => ae_all_iff.mpr fun l => ?_
    by_cases H : g ≠ 1 ∧ h ≠ 1 ∧ l ≠ 1 ∧ (h,l) ≠ (g,g)
    · exact (B.off hy g h l H.1 H.2.1 H.2.2.1 H.2.2.2).mono fun _ hh _ _ _ _ => hh
    exact Eventually.of_forall fun _ h1 h2 h3 h4 => (H ⟨h1,h2,h3,h4⟩).elim

  filter_upwards [B.approx Y,hoff] with ω hr ho
  let N := B.N ω
  have hs : Standard N := fun a hm => standard_groupVN ⊤ a (B.sub ω hm)
  have hext (a : Op G) (ha : a ∈ N) (g : G) (hag : vec a g ≠ 0) : lhs g ∈ N := by
    have h1 : lhs (1:G) ∈ N := by rw [lhs_one]; exact N.one_mem
    by_cases hg : g = 1
    · rw [hg]; exact h1
    let c := a - (vec a 1) • lhs 1
    have hc : c ∈ N := N.sub_mem ha (show (vec a 1) • lhs (1:G) ∈ N from N.toStarSubalgebra.toSubalgebra.smul_mem h1 _)
    have he (x : G) : vec c x = vec a x - vec a 1 * (if x = 1 then 1 else 0) := by
      change (vec a - (vec a 1) • vec (lhs (1:G))) x = _
      rw [vec_lhs,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,e_apply,smul_eq_mul]
    obtain ⟨i,A,C,hA,ht⟩ := hr c hc
    exact extract_return hs (hy.1 i).1 (hy.1 i).2 hc (by simp [he])
      (g:=g) (by simpa [he,hg] using hag) hA ht (fun h l hh hl hn => ho g h l hg hh hl hn i)
  let H : Subgroup G := {
    carrier := {g | lhs g ∈ N}
    one_mem' := by change lhs (1:G) ∈ N; rw [lhs_one]; exact N.one_mem
    mul_mem' := by
      intro g x hg hx
      change lhs (g*x) ∈ N
      rw [← lhs_mul]
      exact N.mul_mem hg hx
    inv_mem' := by
      intro x hx
      change lhs x⁻¹ ∈ N
      rw [← lhs_star]
      exact star_mem (show lhs x ∈ N from hx) }
  have hh : N = groupVN H := eq_groupVN hs H hext (fun _ hx => hx)
  exact ⟨H,hh,fun J hJ => groupVN_injective (hJ.symm.trans hh)⟩

theorem RandomVN.rigidity_lp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite) :
    ∀ᵐ ω ∂P, ∃! H : Subgroup G, B.N ω = groupVN H :=
  B.rigidity (fun I _ A M => ((hasLpClass_iff hp.le).mpr hne).avoid_icc hp hicc I A M)


open Burnside

theorem RandomVN.rigidity_hilbert (hc : Nontrivial (ReducedH1 (regular G)))
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite) :
    ∀ᵐ ω ∂P, ∃! H : Subgroup G, B.N ω = groupVN H := by
  let e := (MulEquiv.ofBijective (FC.proj G) (FC.proj_bijective_of_icc hicc)).symm
  exact B.rigidity (fun I _ A M =>
    avoid_of_embedding e.toMonoidHom e.injective A
      (fun x _ => e.surjective x) (fun D => (class_of_reduced hc).finite_avoid I D M))

theorem RandomVN.rigidity_beta [Group.FG G] (hc : 0 < betaOne G)
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite) :
    ∀ᵐ ω ∂P, ∃! H : Subgroup G, B.N ω = groupVN H := by
  let e := (MulEquiv.ofBijective (FC.proj G) (FC.proj_bijective_of_icc hicc)).symm
  exact B.rigidity (fun I _ A M =>
    avoid_of_embedding e.toMonoidHom e.injective A
      (fun x _ => e.surjective x) (fun D => (class_of_beta hc).finite_avoid I D M))

end MW.VN
