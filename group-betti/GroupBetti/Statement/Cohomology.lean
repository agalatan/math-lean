-- group-betti/GroupBetti/Statement/Cohomology.lean
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.Module.Basic

/-! # Reduced first cohomology with real regular coefficients

The ambient space of functions from the group to real ℓᵖ has the product
topology. Its subspace of cocycles therefore carries the topology of
convergence in norm on each finite set of group elements.
-/

noncomputable section
namespace GroupBetti.MW
open scoped ENNReal lp

variable {G : Type*} [Group G] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def lpTranslate (g : G) (v : ℓ^p(G, ℝ)) : ℓ^p(G, ℝ) :=
  ⟨fun x => v (g⁻¹*x), by
    by_cases ht : p = ∞
    · subst p
      apply memℓp_infty
      obtain ⟨C,hC⟩ := memℓp_infty_iff.mp v.property
      refine ⟨C,?_⟩
      rintro _ ⟨x,rfl⟩
      exact hC ⟨g⁻¹*x,rfl⟩
    · have h0 := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le
        (show 1 ≤ p from Fact.out))) ht
      exact (memℓp_gen_iff h0).mpr
        (((Equiv.mulLeft g⁻¹).summable_iff).mpr ((lp.memℓp v).summable h0))⟩

private def lpIso (g : G) : ℓ^p(G, ℝ) ≃ₗᵢ[ℝ] ℓ^p(G, ℝ) where
  toFun := lpTranslate g
  invFun := lpTranslate g⁻¹
  left_inv v := by
    apply lp.ext
    funext x
    change v (g⁻¹ * ((g⁻¹)⁻¹ * x)) = v x
    simp
  right_inv v := by
    apply lp.ext
    funext x
    change v ((g⁻¹)⁻¹ * (g⁻¹ * x)) = v x
    simp
  map_add' v w := by apply lp.ext; rfl
  map_smul' t v := by apply lp.ext; rfl
  norm_map' v := by
    by_cases ht : p = ∞
    · subst p
      rw [lp.norm_eq_ciSup,lp.norm_eq_ciSup v]
      exact (Equiv.mulLeft g⁻¹).iSup_comp (g:=fun x => ‖v x‖)
    have h0 := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le
      (show 1 ≤ p from Fact.out))) ht
    rw [lp.norm_eq_tsum_rpow h0,lp.norm_eq_tsum_rpow h0 v]
    congr 1
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun x => ‖v x‖ ^ p.toReal)

/-- The left regular representation, acting by `(g • v)(x) = v(g⁻¹x)`. -/
def lpRegular (G : Type*) [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    G →* (ℓ^p(G, ℝ) ≃ₗᵢ[ℝ] ℓ^p(G, ℝ)) where
  toFun := lpIso
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro v
    apply lp.ext
    funext x
    change v ((1 : G)⁻¹ * x) = v x
    simp
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro v
    apply lp.ext
    funext x
    change v ((g*h)⁻¹ * x) = v (h⁻¹ * (g⁻¹ * x))
    simp [mul_assoc]

/-- Crossed homomorphisms into the regular representation. -/
def lpCocycles (G : Type*) [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (G → ℓ^p(G, ℝ)) where
  carrier := {b | ∀ g h : G, b (g*h) = b g + lpRegular G p g (b h)}
  zero_mem' := by intro g h; simp
  add_mem' := by
    intro b c hb hc g h
    simp only [Pi.add_apply, hb g h, hc g h, map_add]
    abel
  smul_mem' := by
    intro r b hb g h
    simp only [Pi.smul_apply,hb g h,smul_add,map_smul]

/-- Every coboundary is a cocycle, with the fixed-point sign convention. -/
def lpCoboundary (G : Type*) [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ℓ^p(G, ℝ) →ₗ[ℝ] lpCocycles G p where
  toFun v := ⟨fun g => v - lpRegular G p g v, by
    intro g h
    dsimp only
    rw [map_mul,map_sub]
    change v - lpRegular G p g (lpRegular G p h v) = _
    abel⟩
  map_add' v w := by
    apply Subtype.ext
    funext g
    change v + w - lpRegular G p g (v + w) =
      v - lpRegular G p g v + (w - lpRegular G p g w)
    rw [map_add]
    abel
  map_smul' r v := by
    apply Subtype.ext
    funext g
    change r • v - lpRegular G p g (r • v) = r • (v - lpRegular G p g v)
    rw [map_smul,smul_sub]

/-- The quotient of cocycles by the closure of coboundaries. -/
abbrev ReducedLp (G : Type*) [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  lpCocycles G p ⧸ (LinearMap.range (lpCoboundary G p)).topologicalClosure

end GroupBetti.MW
