-- group-betti/GroupBetti/Separating.lean
import GroupBetti.LpGlobal
import GroupBetti.FourierSubgroup

/-! # From real regular cohomology to the separating sequence for relative ISR
ICC makes the quotient by the FC-centre canonically isomorphic to the group.
Avoidance of each finite dictionary descends through the inverse isomorphism.
Only the final diagonal argument uses countability.
-/
namespace GroupBetti.MW
open FC
open scoped ENNReal

variable {G : Type*} [Group G] {p : ℝ≥0∞}

theorem FC.proj_bijective_of_icc (hicc : ∀ g : G, g ≠ 1 → (orbit g).Infinite) :
    Function.Bijective (proj G) := by
  refine ⟨?_,onto⟩
  intro g h he
  have hf : (orbit (g⁻¹*h)).Finite := QuotientGroup.eq.mp he
  by_contra hn
  exact hicc _ (fun h1 => hn (inv_mul_eq_one.mp h1)) hf

theorem HasLpClass.avoid_icc (h : HasLpClass G p) (hp : 1 < p.toReal)
    (hicc : ∀ g : G, g ≠ 1 → (orbit g).Infinite)
    (I : Type*) [Fintype I] (A : Finset G) (M : ℕ) :
    ∃ X : I → G, Avoid X A M := by
  let e := (MulEquiv.ofBijective (proj G) (proj_bijective_of_icc hicc)).symm
  exact avoid_of_embedding e.toMonoidHom e.injective A
    (fun x _ => e.surjective x) (fun B => h.finite_avoid_global hp I B M)

/-- One sequence separates all the nonempty reduced one-variable words
in the Fourier criterion, including the substitution patterns with torsion. -/
theorem HasLpClass.separating [Countable G] (h : HasLpClass G p) (hp : 1 < p.toReal)
    (hicc : ∀ g : G, g ≠ 1 → (orbit g).Infinite) :
    ∃ t : ℕ → G, Fourier.Separates t :=
  Fourier.sequence (fun A _ M => h.avoid_icc hp hicc Unit A M)

theorem reducedLp_separating [Countable G] [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hicc : ∀ g : G, g ≠ 1 → (orbit g).Infinite) :
    ∃ t : ℕ → G, Fourier.Separates t :=
  ((hasLpClass_iff hp.le).mpr hne).separating hp hicc

end GroupBetti.MW
