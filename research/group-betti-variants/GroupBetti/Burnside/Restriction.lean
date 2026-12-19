-- group-betti/GroupBetti/Burnside/Restriction.lean
import GroupBetti.Burnside.Harmonic
import GroupBetti.Burnside.Regular

/-! # Restriction to finitely generated subgroups -/

noncomputable section

/-! ## Restriction to finitely generated subgroups

A harmonic cocycle in the restriction of the regular representation is
harmonic on every orbit. Applying reduced vanishing on each orbit and
then taking harmonic representatives avoids any choice of coset representatives.
-/

namespace GroupBetti.Burnside

open scoped ENNReal lp
universe u v
variable {G : Type u} [Group G] {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Restrict a square-summable vector to one orbit Ht. -/
private def orbitMap (H : Subgroup G) (t : G) : ℓ²(G,E) →ₗ[ℝ] ℓ²(H,E) where
  toFun x := ⟨fun i => x (i.val * t), by
    have hpos : 0 < (2 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_ofNat]; positivity
    refine (memℓp_gen_iff hpos).mpr ?_
    have hi : Function.Injective (fun i : H => i.val * t) :=
      fun _ _ he => Subtype.ext (mul_right_cancel he)
    exact ((lp.memℓp x).summable hpos).comp_injective hi⟩
  map_add' _ _ := by apply lp.ext; rfl
  map_smul' _ _ := by apply lp.ext; rfl

variable [CompleteSpace E]

/-- Reduced vanishing for the regular representation on a finitely generated
subgroup implies reduced vanishing for the restriction of the whole group's
regular representation to that subgroup. -/
theorem almostInner_restrict (H : Subgroup G) [Group.FG H]
    (hH : ∀ c : H → ℓ²(H,E), Cocycle (leftRegular H E) c → AlmostInner (leftRegular H E) c)
    {b : H → ℓ²(G,E)} (hb : Cocycle ((leftRegular G E).comp H.subtype) b) :
    AlmostInner ((leftRegular G E).comp H.subtype) b := by
  obtain ⟨S, _, hsym, hgen⟩ := exists_symmetric_generators H
  refine almostInner_of_harmonic S hsym hgen ?_ hb
  intro c hc hsum g
  apply lp.ext
  funext t
  let L : ℓ²(G,E) →ₗ[ℝ] ℓ²(H,E) := orbitMap H t
  have hc' : Cocycle (leftRegular H E) (fun x => L (c x)) := by
    intro x y
    dsimp only
    rw [hc, map_add]
    congr 1
    apply lp.ext
    funext j
    change c y ((x : G)⁻¹ * ((j : G) * t)) = c y (((x : G)⁻¹ * (j : G)) * t)
    rw [mul_assoc]
  have hs : ∑ x ∈ S, L (c x) = 0 := by rw [← map_sum, hsum, map_zero]
  have hz := harmonic_almostInner_zero S hsym hgen hc' hs (hH _ hc') g
  have ht := congrArg (fun z : ℓ²(H,E) => z 1) hz
  change c g (1 * t) = 0 at ht
  rw [one_mul] at ht
  exact ht

/-- A local-to-global principle for reduced regular cohomology. Neither the
ambient group nor the multiplicity space is assumed countable. -/
theorem almostInner_of_fg_subgroups
    (hloc : ∀ H : Subgroup G, Group.FG H → ∀ c : H → ℓ²(H,E),
      Cocycle (leftRegular H E) c → AlmostInner (leftRegular H E) c)
    {b : G → ℓ²(G,E)} (hb : Cocycle (leftRegular G E) b) :
    AlmostInner (leftRegular G E) b := by
  classical
  intro T ε hε
  let H := Subgroup.closure (↑T : Set G)
  have hfg : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr
    ((Subgroup.fg_iff H).mpr ⟨↑T, rfl, T.finite_toSet⟩)
  let c : H → ℓ²(G,E) := fun x => b x.val
  have hc : Cocycle ((leftRegular G E).comp H.subtype) c :=
    fun x y => hb x.val y.val
  let liftT : T → H := fun x => ⟨x.val, Subgroup.subset_closure x.property⟩
  obtain ⟨v, hv⟩ := almostInner_restrict H (hloc H hfg) hc
    (T.attach.image liftT) ε hε
  refine ⟨v, fun g hg => ?_⟩
  exact hv (liftT ⟨g, hg⟩) (Finset.mem_image_of_mem _ (T.mem_attach _))

/-- The restriction principle for a law of bounded exponent. -/
theorem almostInner_of_exponent_fg {p : ℕ}
    (hfg : ∀ (H : Type u) [Group H] [Group.FG H], (∀ h : H, h ^ p = 1) →
      ∀ c : H → ℓ²(H,E), Cocycle (leftRegular H E) c → AlmostInner (leftRegular H E) c)
    (hexp : ∀ g : G, g ^ p = 1) {b : G → ℓ²(G,E)} (hb : Cocycle (leftRegular G E) b) :
    AlmostInner (leftRegular G E) b := by
  refine almostInner_of_fg_subgroups ?_ hb
  intro H hH
  exact hfg H (fun x => Subtype.ext (by rw [Subgroup.coe_pow, hexp]; rfl))

end GroupBetti.Burnside

end
