-- group-betti/GroupBetti/ChainWordSequence.lean
import GroupBetti.ChainWordFree

/-! # Discriminating sequences and exact group-ring moments

Deterministic implications. A simultaneous mixed-avoidance hypothesis yields
a single discriminating sequence when the coefficients are countable. The
variable set can have any cardinality. The trace and mass identities also
apply to any sequence with the indicated eventual kernel property.
-/

namespace GroupBetti.MW.Mixed
open Filter

variable {G I : Type*} [Group G]

def Separates (X : ℕ → I → G) : Prop :=
  ∀ u : FP G I, u ≠ 1 → ∀ᶠ n in atTop, subst (X n) u ≠ 1

/-- An exhaustion of the coefficient group suffices. -/
theorem sequence_of_avoid [Countable G]
    (h : ∀ (A : Finset G), 1 ∈ A → ∀ n : ℕ, ∃ X : I → G, Avoid X A n) :
    ∃ X : ℕ → I → G, Separates X := by
  classical
  obtain ⟨f,hf⟩ := exists_surjective_nat G
  let A := fun n => insert (1:G) ((Finset.range n).image f)
  choose X hX using fun n => h (A n) (by simp [A]) n
  refine ⟨X, ?_⟩
  intro u hu
  obtain ⟨m,hc⟩ := exists_cost (fun _ => 0) u
  obtain ⟨T,_,_,_,ha⟩ := hc.dictionary rfl (fun _ _ => le_rfl) hu
  have hsub : ∀ᶠ n in atTop, ∀ t ∈ T, t ∈ A n := by
    refine (Finset.eventually_all T).mpr ?_
    intro t _
    obtain ⟨i,rfl⟩ := hf t
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hn,rfl⟩)
  filter_upwards [hsub,eventually_ge_atTop m] with j hj hjm
  apply ha
  intro w z hw hl hr ha' hz
  exact hX j w z hw (hl.trans hjm) hr (fun a h => hj a.1 (ha' a h)) (hj z hz)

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

/-- The entire multiset of nonzero coefficient values is preserved on
each injective support. In particular all finite coefficient masses agree. -/
theorem sum_support {D : Type*} [AddCommMonoid D] (F : R → D)
    (a : MonoidAlgebra R (FP G I)) {Y : I → G}
    (hi : Set.InjOn (subst Y) (a.coeff.support : Set (FP G I))) :
    ∑ y ∈ (push R Y a).coeff.support, F ((push R Y a).coeff y) =
      ∑ u ∈ a.coeff.support, F (a.coeff u) := by
  classical
  have hc {u} (hu : u ∈ a.coeff.support) : (push R Y a).coeff (subst Y u) = a.coeff u := by
    rw [coeff_push]
    exact Finsupp.mapDomain_apply' _ _ (by rfl) hi hu
  have hs : (push R Y a).coeff.support = a.coeff.support.image (subst Y) := by
    apply Finset.Subset.antisymm
    · rw [coeff_push]
      exact Finsupp.mapDomain_support
    · intro v hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      rw [Finsupp.mem_support_iff,hc hu]
      exact Finsupp.mem_support_iff.mp hu
  rw [hs,Finset.sum_image hi]
  exact Finset.sum_congr rfl fun _ hu => congrArg F (hc hu)

theorem Separates.two_mass (h : Separates X) (a : MonoidAlgebra ℂ (FP G I)) :
    ∀ᶠ n in atTop, ∑ y ∈ (push ℂ (X n) a).coeff.support, ‖(push ℂ (X n) a).coeff y‖^2 =
      ∑ u ∈ a.coeff.support, ‖a.coeff u‖^2 := by
  filter_upwards [h.inj a.coeff.support] with n hn
  exact sum_support (fun c => ‖c‖^2) a hn

end GroupBetti.MW.Mixed
