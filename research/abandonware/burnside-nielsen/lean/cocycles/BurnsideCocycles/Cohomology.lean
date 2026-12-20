-- BurnsideCocycles/Cohomology.lean
import BurnsideCocycles.Reduced
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The quotient in the topology of pointwise norm convergence. -/
noncomputable section
namespace Burnside
open Filter Topology
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear space of crossed homomorphisms, with the subspace topology from E^G. -/
def cocycles (π : Rep G E) : Submodule ℝ (G → E) where
  carrier := {b | Cocycle π b}
  zero_mem' := by intro g h; simp
  add_mem' := by
    intro b c (hb : Cocycle π b) (hc : Cocycle π c) g h
    simp only [Pi.add_apply, hb g h, hc g h, map_add]
    abel
  smul_mem' := by
    intro r b (hb : Cocycle π b) g h
    simp only [Pi.smul_apply, hb g h, smul_add, map_smul]

/-- The linear coboundary map with the fixed-point sign convention. -/
def coboundary (π : Rep G E) : E →ₗ[ℝ] cocycles π where
  toFun v := ⟨fun g => v - π g v, by
    intro g h
    dsimp only
    rw [map_mul, map_sub]
    change v - π g (π h v) = _
    abel⟩
  map_add' v w := by
    apply Subtype.ext
    funext g
    change v + w - π g (v + w) = (v - π g v) + (w - π g w)
    rw [map_add]
    abel
  map_smul' r v := by
    apply Subtype.ext
    funext g
    change r • v - π g (r • v) = r • (v - π g v)
    rw [map_smul, smul_sub]

abbrev ReducedH1 (π : Rep G E) :=
  (cocycles π) ⧸ (LinearMap.range (coboundary π)).topologicalClosure

theorem reducedH1_zero {π : Rep G E} (h : ∀ b, Cocycle π b → AlmostInner π b) :
    Subsingleton (ReducedH1 π) := by
  classical
  have van (x : ReducedH1 π) : x = 0 := by
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    let I := Finset G × ℕ
    have approx (i : I) := h b.val b.property i.1 (1 / ((i.2 : ℝ) + 1)) (by positivity)
    choose v hv using approx
    have lim : Tendsto (fun i => coboundary π (v i)) atTop (𝓝 b) := by
      apply tendsto_subtype_rng.mpr
      apply tendsto_pi_nhds.mpr
      intro g
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have l : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨n, hn⟩ := eventually_atTop.mp (l.eventually (gt_mem_nhds hε))
      apply eventually_atTop.mpr
      refine ⟨({g}, n), fun i hi => ?_⟩
      rw [dist_comm, dist_eq_norm]
      exact lt_trans (hv i g (hi.1 (Finset.mem_singleton_self g))) (hn i.2 hi.2)
    exact mem_closure_of_tendsto lim (Eventually.of_forall fun i => ⟨v i, rfl⟩)
  exact ⟨fun x y => (van x).trans (van y).symm⟩

end Burnside
