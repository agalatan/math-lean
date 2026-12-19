-- Burnside5/Core/Main.lean
import Burnside5.Core.PCStep
import Burnside5.Core.PCBound
import Burnside5.Core.PCClass
import Burnside5.Core.OrbitCertificate
import Burnside5.Core.UniformTests
import Burnside5.Core.GenUniform
import Burnside5.Core.Bridge

namespace Burnside5

/-! The conclusions below have no finite-quotient hypotheses. -/
namespace Burnside
open Free Residual Subgroup

theorem finite_of_omega (e : Words.omega x y = 1) : Finite B :=
  FC.transfer five generated free e
    (fun h gen lift rig law => rigid_collapse TC.indices h gen lift rig law)

theorem finite_verbal : Finite (B ⧸ Law.J) :=
  FC.transfer Law.J_quotient_five Law.J_quotient_generated Law.J_quotient_free
    (Law.J_quotient_law _ _)
    (fun h gen lift rig law => rigid_collapse TC.indices h gen lift rig law)

theorem finite_iff_omega : Finite B ↔ Words.omega x y = 1 := by
  refine ⟨fun _ => ?_, finite_of_omega⟩
  exact mem_bot.mp (K_le ⊥ PC.omega_mem)

theorem finite_iff_orbit : Finite B ↔ (conjugatesOf (Words.omega x y)).Finite :=
  GenLaw.free_finite_iff_marked_finite_orbit

theorem restricted_bound : (K B).FiniteIndex ∧ (K B).index ≤ 5^34 :=
  PC.residual_bound_of_step PC.step five generated

theorem table_recovered : PC.HWW := PC.hww_of_step PC.step

theorem finite_iff_centralizes : Finite B ↔ Words.omega x y ∈ C B := by
  have := restricted_bound.1
  exact finite_iff_orbit.trans mem_C_iff_fc.symm

theorem endomorphic_generation : Law.J = K B :=
  Law.J_eq_K PC.omega_mem finite_verbal

theorem internal_generation : closure (Law.Kvalues PC.omega_mem) = ⊤ :=
  Law.closure_Kvalues PC.omega_mem finite_verbal

theorem restricted_generation : closure SingleShear.autTests = K B :=
  SingleShear.autTests_generate_residual PC.omega_mem

theorem residual_gamma {G : Type} [Group G] {a b : G} (h : Five G)
    (gen : closure ({a,b} : Set G) = ⊤) :
    K G = (⊤ : Subgroup G).lowerCentralSeries 12 :=
  PC.residual_eq_of_step PC.step h gen

theorem gamma_generation {G : Type} [Group G] {a b : G} (h : Five G)
    (gen : closure ({a,b} : Set G) = ⊤) :
    closure (SingleShear.tests a b) = (⊤ : Subgroup G).lowerCentralSeries 12 :=
  (SingleShear.tests_generate_residual h gen PC.omega_mem).trans (residual_gamma h gen)

theorem generated_pair_test {G : Type*} [Group G] {a b : G}
    (h : Five G) (gen : closure ({a,b} : Set G) = ⊤) :
    Finite G ↔ ∀ u v : G, closure ({u,v} : Set G) = ⊤ → Words.omega u v = 1 :=
  GenLaw.generated_law_iff restricted_bound.1 PC.omega_mem h gen

theorem law_iff_pairs {G : Type*} [Group G] (h : Five G) :
    Law.Holds G ↔ Law.FinitePairs G :=
  Law.law_iff_pairs PC.omega_mem finite_verbal h

end Burnside

end Burnside5
