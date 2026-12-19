-- group-betti/GroupBetti/ChainWordSequence.lean
import GroupBetti.ChainWordFree

/-! # Eventual injectivity and exact group-ring moments of a separating sequence -/

namespace GroupBetti.MW.Mixed
open Filter

variable {G I : Type*} [Group G]

def Separates (X : ℕ → I → G) : Prop :=
  ∀ u : FP G I, u ≠ 1 → ∀ᶠ n in atTop, subst (X n) u ≠ 1

variable {X : ℕ → I → G}

theorem Separates.pair (h : Separates X) (u v : FP G I) :
    ∀ᶠ n in atTop, subst (X n) u = subst (X n) v → u = v := by
  by_cases h' : u = v
  · exact Eventually.of_forall (fun _ _ => h')
  filter_upwards [h (u⁻¹*v) (mt inv_mul_eq_one.mp h')] with n hn he
  exact (hn (by rw [map_mul,map_inv,he,inv_mul_cancel])).elim

theorem Separates.inj (h : Separates X) (S : Finset (FP G I)) :
    ∀ᶠ n in atTop, Set.InjOn (subst (X n)) (S : Set (FP G I)) := by
  have h' : ∀ᶠ n in atTop, ∀ u ∈ S, ∀ v ∈ S,
      subst (X n) u = subst (X n) v → u = v :=
    (Finset.eventually_all S).mpr fun u _ =>
      (Finset.eventually_all S).mpr fun v _ => h.pair u v
  exact h'.mono fun _ hn _ hu _ hv => hn _ hu _ hv

variable {R : Type*} [Semiring R]

/-- Substitution on the actual group ring. -/
noncomputable def push (R : Type*) [Semiring R] (Y : I → G) :
    MonoidAlgebra R (FP G I) →+* MonoidAlgebra R G :=
  MonoidAlgebra.mapDomainRingHom R (subst Y)

theorem coeff_push (Y : I → G) (a : MonoidAlgebra R (FP G I)) :
    (push R Y a).coeff = Finsupp.mapDomain (subst Y) a.coeff :=
  MonoidAlgebra.coeff_mapDomain _ _

/-- Every fixed coefficient agrees eventually. No limit of complex sums is needed. -/
theorem Separates.coeff (h : Separates X) (a : MonoidAlgebra R (FP G I)) (u : FP G I) :
    ∀ᶠ n in atTop, (push R (X n) a).coeff (subst (X n) u) = a.coeff u := by
  classical
  filter_upwards [h.inj (insert u a.coeff.support)] with n hn
  rw [coeff_push]
  exact Finsupp.mapDomain_apply' _ _ (by simp) hn (by simp)

theorem Separates.trace (h : Separates X) (a : MonoidAlgebra R (FP G I)) :
    ∀ᶠ n in atTop, (push R (X n) a).coeff 1 = a.coeff 1 := by
  simpa only [map_one] using h.coeff a 1

theorem Separates.moments (h : Separates X) (a : MonoidAlgebra R (FP G I)) (j : ℕ) :
    ∀ᶠ n in atTop, ((push R (X n) a)^j).coeff 1 = (a^j).coeff 1 := by
  simpa only [map_pow] using h.trace (a^j)

end GroupBetti.MW.Mixed
