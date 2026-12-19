-- group-betti/GroupBetti/Applications.lean
import GroupBetti.Statements
import GroupBetti.OneGlobal
import GroupBetti.Existence

/-! # Bounded exponent versus unbounded 5-power orders -/
noncomputable section
namespace MW
open Burnside Finset Overlap Filter Real BP
open scoped ENNReal Classical
variable {G : Type*} [Group G] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A virtually cyclic group of bounded exponent is finite. -/
theorem finite_of_virtually_cyclic_exponent [Group.IsVirtuallyCyclic G]
    {m : ℕ} (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1) : Finite G := by
  obtain ⟨H,_,_⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex G
  obtain ⟨x,hx⟩ := IsCyclic.exists_generator (α := H)
  have he : x ^ m = 1 := Subtype.ext (hexp x)
  have h := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,he⟩)
  rw [orderOf_eq_card_of_forall_mem_zpowers hx] at h
  have hp := Nat.mul_pos h (Subgroup.index_pos (H := H))
  rw [H.card_mul_index] at hp
  exact Nat.finite_of_card_ne_zero hp.ne'

/-- Includes the endpoint p = 1. No cardinality or generation restriction. -/
theorem bounded_exponent_zero_all (hp : 1 ≤ p.toReal) {m : ℕ} (hm : 0 < m)
    (hexp : ∀ g : G, g ^ m = 1) : Subsingleton (ReducedLp G p) := by
  rcases hp.eq_or_lt with he|hlt
  · have hpt : p ≠ ⊤ := by rintro rfl; simp at he
    have h1 : p = 1 :=
      (ENNReal.toReal_eq_toReal_iff' hpt ENNReal.one_ne_top).mp (by simpa using he.symm)
    subst p
    by_cases hn : Group.IsVirtuallyCyclic G
    · have : Finite G := finite_of_virtually_cyclic_exponent hm hexp
      apply (reducedLp_subsingleton_iff hp).mpr
      intro h
      obtain ⟨_,_,_,_,_,hi,_⟩ := h.one_tails
      exact hi (Set.toFinite _)
    apply corollary9_global hp (.inr hn) (w := (FreeGroup.of () : FreeGroup Unit)^m)
    · intro h
      have hh := congrArg (FreeGroup.lift (fun _ : Unit => Multiplicative.ofAdd (1:ℤ))) h
      rw [map_pow, map_one (FreeGroup.lift _),FreeGroup.lift_apply_of] at hh
      have hx := congrArg Multiplicative.toAdd hh
      simp at hx
      omega
    · intro X
      rw [map_pow]
      exact hexp _
  exact bounded_exponent_zero hlt hm hexp

theorem reduced_B25_all (hp : 1 ≤ p.toReal) :
    Subsingleton (ReducedLp (FreeBurnside 2 5) p) :=
  bounded_exponent_zero_all hp (by decide : 0 < 5) (FreeBurnside.pow_eq_one 2 5)

/-- The same group and pair work for every finitely supported generating walk. -/
theorem unbounded_five :
    ∃ (G : Type) (_ : Group G) (_ : Group.FG G),
      Group.ResiduallyFinite G ∧ IsPGroup 5 G ∧
      (∀ m : ℕ, 0 < m → ∃ g : G, g ^ m ≠ 1) ∧
      0 < betaOne G ∧ BadRegular G ∧ ¬ BPzero G ∧
      ∃ a b : G, Subgroup.closure ({a,b} : Set G) = ⊤ ∧
        (19:ℝ) / 10 ≤ dim (liftPair (Z a b)) ∧
        ∀ (Ω : Type*) [Fintype Ω] (μ : Law Ω) (step : Ω → G),
          Generates μ step → (∀ i, 0 < μ.w i) →
          ∃ (L : G → ℕ) (B : ℕ) (d c : ℝ), Positive.WordMetric μ step L ∧ 0 < d ∧ 0 < c ∧
            ∀ᶠ n : ℕ in atTop,
            (μ.iid (Fin n)).pr (fun ω => ¬Marking.Good L (B*n) (exp (d*n))
              (Girth.triple a b (walk step ω n))) ≤ exp (-(c*n)) := by
  obtain ⟨G,inst,hfg,hr,ht,⟨a,b,hab,hd⟩,hp,hb,hbp⟩ :=
    LO.proposition17 (l := 5) (by decide)
  refine ⟨G,inst,hfg,hr,ht,?_,hp,hb,hbp,a,b,hab,?_,?_⟩
  · intro m hm
    by_contra! h
    exact hp.ne' (betaOne_zero hm h)
  · norm_num at hd
    linarith
  · intro Ω _ μ step hg hw
    exact Positive.torsion5 hp hg hw a b hab ht
end MW
