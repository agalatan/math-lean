-- group-betti/GroupBetti/Separating.lean
import GroupBetti.LpGlobal

/-! # Avoidance for ICC groups with nonzero reduced regular cohomology

For an ICC group the projection to the FC quotient is an isomorphism.
Avoidance of a finite dictionary transfers back through its inverse.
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

end GroupBetti.MW
