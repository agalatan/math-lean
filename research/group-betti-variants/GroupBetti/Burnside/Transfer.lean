-- group-betti/GroupBetti/Burnside/Transfer.lean
import GroupBetti.Burnside.Regular

/-! # Transferring square-summable rows to regular coefficients -/

noncomputable section

/-!
Scalar coefficient transfer. A single vector whose mixed coefficients with the
generator increments of a harmonic cocycle are square summable yields a harmonic
regular cocycle on the same group. This requires no uniform operator norm.
-/

namespace GroupBetti.Burnside
open scoped ENNReal lp RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {π : Rep G E} {b : G → E} {S : Finset G}

private theorem move_coeff (π : Rep G E) (x g : G) (ξ v : E) :
    ⟪π x ξ, π g v⟫ = ⟪π (g⁻¹ * x) ξ, v⟫ := by
  rw [← (π g⁻¹).inner_map_map (π x ξ) (π g v), map_mul, map_inv]
  change ⟪(π g).symm (π x ξ), (π g).symm (π g v)⟫ = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

private theorem coeff_shift (g : G) {ξ v : E}
    (h : Memℓp (fun x => ⟪π x ξ, v⟫) 2) :
    Memℓp (fun x => ⟪π x ξ, π g v⟫) 2 := by
  simp_rw [move_coeff]
  have hp : 0 < (2 : ℝ≥0∞).toReal := by rw [ENNReal.toReal_ofNat]; positivity
  exact (memℓp_gen_iff hp).mpr
    ((Equiv.mulLeft g⁻¹).summable_iff.mpr (h.summable hp))

private theorem coeff_propagate (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) {ξ : E}
    (hξ : ∀ s ∈ S, Memℓp (fun x => ⟪π x ξ, b s⟫) 2)
    (g : G) : Memℓp (fun x => ⟪π x ξ, b g⟫) 2 := by
  have h1 := hb 1 1
  simp at h1
  have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hgen]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hs => exact hξ g hs
  | one =>
    simp_rw [h1, inner_zero_right]
    exact zero_mem_ℓp'
  | mul g h _ _ hg hh =>
    simp_rw [hb g h, inner_add_right]
    exact hg.add (coeff_shift g hh)
  | inv g _ hg =>
    have hi : b g⁻¹ = -(π g⁻¹ (b g)) :=
      eq_neg_of_add_eq_zero_left (by rw [← hb, inv_mul_cancel, h1])
    simp_rw [hi, inner_neg_right]
    exact (coeff_shift g⁻¹ hg).neg

/-- A square-summable row against the generator increments annihilates the
entire harmonic cocycle, whenever all regular harmonic cocycles vanish. -/
theorem harmonic_coeff_zero (S : Finset G) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hreg : ∀ c : G → ℓ²(G,ℝ), Cocycle (regular G) c →
      ∑ s ∈ S, c s = 0 → ∀ g, c g = 0)
    (hb : Cocycle π b) (hs : ∑ s ∈ S, b s = 0) {ξ : E}
    (hξ : ∀ s ∈ S, Memℓp (fun x => ⟪π x ξ, b s⟫) 2) :
    ∀ g x : G, ⟪π x ξ, b g⟫ = 0 := by
  let c : G → ℓ²(G,ℝ) := fun g =>
    ⟨fun x => ⟪π x ξ, b g⟫, coeff_propagate hgen hb hξ g⟩
  have hc : Cocycle (regular G) c := by
    intro g h
    apply lp.ext
    funext x
    change ⟪π x ξ, b (g*h)⟫ = ⟪π x ξ, b g⟫ + ⟪π (g⁻¹*x) ξ, b h⟫
    rw [hb, inner_add_right, move_coeff]
  have hm : ∑ s ∈ S, c s = 0 := by
    apply lp.ext
    funext x
    rw [lp.coeFn_sum, Finset.sum_apply]
    change ∑ s ∈ S, ⟪π x ξ, b s⟫ = (0 : ℝ)
    rw [← inner_sum, hs, inner_zero_right]
  exact fun g x => congrArg (fun z : ℓ²(G,ℝ) => z x) (hreg c hc hm g)

end GroupBetti.Burnside

end
