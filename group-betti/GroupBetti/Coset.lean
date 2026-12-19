-- group-betti/GroupBetti/Coset.lean
import GroupBetti.BoundedExponent

/-! Regular cocycles and expansion under passage to a subgroup. -/

namespace GroupBetti.Burnside
open Finset
open scoped lp ENNReal Pointwise
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Restricting coordinates to one right coset of a subgroup. -/
noncomputable def cosetProj (H : Subgroup G) (x : G) : ℓ²(G,E) →+ ℓ²(H,E) where
  toFun v := ⟨fun h => v (h.val * x), by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_ofNat]; positivity
    have hi : Function.Injective (fun h : H => h.val * x) :=
      fun _ _ he => Subtype.ext (mul_right_cancel he)
    exact memℓp_gen (((lp.memℓp v).summable hp).comp_injective hi)⟩
  map_zero' := by apply lp.ext; rfl
  map_add' _ _ := by apply lp.ext; rfl

theorem cosetProj_intertwines (H : Subgroup G) (x : G) (h : H) (v : ℓ²(G,E)) :
    cosetProj H x (leftRegular G E h.val v) =
      leftRegular H E h (cosetProj H x v) := by
  apply lp.ext
  funext y
  change v ((h.val)⁻¹ * (y.val * x)) = v ((h.val)⁻¹ * y.val * x)
  rw [mul_assoc]

/-- Some right coset detects the nonzero harmonic representative. -/
theorem coset_harmonic [CompleteSpace E] (H : Subgroup G) (S : Finset H)
    (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set H) = ⊤) {b : H → ℓ²(G,E)}
    (hb : Cocycle ((leftRegular G E).comp H.subtype) b)
    (hne : ¬ AlmostInner ((leftRegular G E).comp H.subtype) b) :
    ∃ c : H → ℓ²(H,E), Cocycle (leftRegular H E) c ∧
      (∑ s ∈ S, c s = 0) ∧ ∃ g, c g ≠ 0 := by
  obtain ⟨a, ha, hz, hr⟩ := exists_harmonic S hsym hgen hb
  have hn : ∃ g x, a g x ≠ 0 := by
    by_contra! h
    have he : a = 0 := by
      funext g
      apply lp.ext
      funext x
      exact h g x
    exact hne (by rwa [he, sub_zero] at hr)
  obtain ⟨g, x, hx⟩ := hn
  refine ⟨fun h => cosetProj H x (a h), ?_, ?_, g, ?_⟩
  · intro s t
    dsimp only
    rw [ha s t, map_add]
    exact congrArg (cosetProj H x (a s) + ·) (cosetProj_intertwines H x s (a t))
  · rw [← map_sum, hz, map_zero]
  · intro h
    have hv := congrArg (fun v : ℓ²(H,E) => v 1) h
    change a g ((1 : G) * x) = 0 at hv
    exact hx (by rwa [one_mul] at hv)

/-- The same expansion constant works on the whole group. Partition the tested
finite set by right cosets and add the estimates for these disjoint parts. -/
theorem coset_gap [DecidableEq G] (H : Subgroup G) (T : Finset H) :
    Expands T → Expands (T.image H.subtype) := by
  rintro ⟨ε, hε, ht⟩
  refine ⟨ε, hε, ?_⟩
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h|⟨x, hx⟩
    · simp [h]
    let f : H → G := fun h => h.val * x
    have hi : Function.Injective f := fun _ _ he => Subtype.ext (mul_right_cancel he)
    let B := A.preimage f hi.injOn
    let C := B.image f
    let U := T.image H.subtype
    have hs : C ⊆ A := by
      intro y hy
      obtain ⟨h, hh, rfl⟩ := mem_image.mp hy
      exact mem_preimage.mp hh
    have hne : C.Nonempty := by
      refine ⟨f 1, mem_image_of_mem f (mem_preimage.mpr ?_)⟩
      simpa [f] using hx
    have hd : Disjoint (U * (A \ C)) ((T * B).image f) := by
      apply disjoint_left.mpr
      intro y hy hy'
      obtain ⟨u, hu, a, ha, rfl⟩ := mem_mul.mp hy
      obtain ⟨t, _, rfl⟩ := mem_image.mp hu
      obtain ⟨b, _, he⟩ := mem_image.mp hy'
      have hfa : f (t⁻¹*b) = a := by
        change b.val * x = t.val * a at he
        change t.val⁻¹ * b.val * x = a
        rw [mul_assoc, he, inv_mul_cancel_left]
      exact (mem_sdiff.mp ha).2 (mem_image.mpr
        ⟨t⁻¹*b, mem_preimage.mpr (hfa.symm ▸ (mem_sdiff.mp ha).1), hfa⟩)
    have hsub : U * (A \ C) ∪ (T * B).image f ⊆ U * A := by
      intro y hy
      rcases mem_union.mp hy with h|h
      · obtain ⟨u, hu, a, ha, rfl⟩ := mem_mul.mp h
        exact mem_mul.mpr ⟨u, hu, a, (mem_sdiff.mp ha).1, rfl⟩
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp h
        obtain ⟨t, ht, a, ha, rfl⟩ := mem_mul.mp hb
        exact mem_mul.mpr ⟨_, mem_image_of_mem H.subtype ht, f a, mem_preimage.mp ha,
          (mul_assoc _ _ _).symm⟩
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint hd, card_image_of_injOn hi.injOn] at hcard
    have ha : ((A \ C).card : ℝ) + (B.card : ℝ) = (A.card : ℝ) := by
      have hh := card_sdiff_add_card_eq_card hs
      rw [show C.card = B.card from card_image_of_injOn hi.injOn] at hh
      exact_mod_cast hh
    rw [← ha, mul_add]
    refine (add_le_add (ih _ (sdiff_ssubset hs hne)) (ht B)).trans ?_
    exact_mod_cast hcard

end GroupBetti.Burnside
