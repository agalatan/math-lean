import FiveRows

/-!
Two shears of the 52-syllable comparison. The mixed-partner input is
used for two specified elements. See the accompanying note for the
construction of U and M under the assumption that B is infinite.
-/
namespace Wheel125.Shear

open FiveRows

variable {G : Type*} [Group G]

def d (c t : G) : G := t * c * t⁻¹
def plus (c t : G) : G := c^3 * d c t * (c^2)⁻¹
def minus (c t : G) : G := c⁻¹ * d c t * c^2
def u (c t : G) : G := c⁻¹ * d c t * c * (d c t)⁻¹

theorem standard (five : ∀ x : G, x^5 = 1) (a b : G) :
    let c := a * (b^2)⁻¹
    c * d c (b^2) = a^2 * b := by
  dsimp only [d]
  calc
    _ = a^2 * b * (b^5)⁻¹ := by rw [pow_two a]; group
    _ = _ := by rw [five, inv_one, mul_one]

theorem gap (five : ∀ x : G, x^5 = 1) (c t : G) :
    plus c t * (minus c t)⁻¹ = byElt (u c t) c := by
  have hc : c^3 = (c^2)⁻¹ := by
    calc
      c^3 = (c^2)⁻¹ * c^5 := by group
      _ = _ := by rw [five, mul_one]
  unfold plus minus byElt u
  have hm : (c^2)⁻¹ * (c^2)⁻¹ = c := by
    calc
      _ = c * (c^5)⁻¹ := by group
      _ = c := by rw [five, inv_one, mul_one]
  rw [hc, mul_inv_rev, mul_inv_rev, ← mul_assoc, ← mul_assoc,
    mul_assoc ((c^2)⁻¹ * d c t), hm]
  group

variable {c t : G} {s θ : G ≃* G}

theorem shift (tc : θ c = c) (tt : θ t = c * t) :
    θ (byElt (u c t) c) = u c t := by
  simp only [byElt, u, d, map_mul, map_inv, tc, tt]
  group

theorem turn (sc : s c = (byElt c t)⁻¹) (st : s t = t⁻¹) :
    s (u c t) = (byElt (u c t) (t^2))⁻¹ := by
  simp only [byElt, u, d, map_mul, map_inv, sc, st]
  group

/-- U is the finite-partner subgroup. M is the subgroup of positions
where a conjugate of u is a partner of H. -/
theorem shear_pair (U M : Subgroup G) (five : ∀ x : G, x^5 = 1)
    (gen : ∀ g : G, g ∈ pair c t)
    (sc : s c = (byElt c t)⁻¹) (st : s t = t⁻¹)
    (tc : θ c = c) (tt : θ t = c * t)
    (partners : ∀ α : G ≃* G, α (H c t) = H c t → ∀ v ∈ U, α v ∈ U)
    (adj : ∀ p q : G, Finite (pair (byElt (H c t) p) (byElt (H c t) q)) → p * q⁻¹ ∈ U)
    (link : ∀ g : G, u c t ∈ U → byElt (u c t) g ∈ U → g ∈ M)
    (proper : ¬ ∀ g : G, g ∈ M) :
    Infinite (pair (byElt (H c t) (plus c t)) (byElt (H c t) (minus c t))) := by
  apply not_finite_iff_infinite.mp
  intro small
  have huc := adj _ _ small
  rw [gap five] at huc
  have hu := partners θ (shear_H tc tt) _ huc
  rw [shift tc tt] at hu
  have hut := partners s (reflect_H five sc st) _ hu
  rw [turn sc st, U.inv_mem_iff] at hut
  have hc := link c hu huc
  have ht := M.pow_mem (link (t^2) hu hut) 3
  rw [← pow_mul, show 2 * 3 = 5 + 1 from rfl, pow_succ, five, one_mul] at ht
  have le : pair c t ≤ M := by
    apply (Subgroup.closure_le M).mpr
    exact Set.pair_subset_iff.mpr ⟨hc, ht⟩
  exact proper fun g ↦ le (gen g)

def v (c t : G) : G := c * (d c t)⁻¹ * c⁻¹ * d c t

theorem turn_v (sc : s c = (byElt c t)⁻¹) (st : s t = t⁻¹) :
    s (v c t) = (byElt (v c t) (t^2))⁻¹ := by
  simp only [byElt, v, d, map_mul, map_inv, sc, st]
  group
  have sq : t ^ (2 : ℤ) = t * t := by rw [show (2 : ℤ) = ↑(2 : ℕ) from rfl, zpow_natCast, pow_two]
  simp only [sq, mul_assoc]

/-- A fixed conjugate gives a finite partner, via adjacent ascent. -/
theorem midpoint_exclusion (U : Subgroup G) (five : ∀ x : G, x^5 = 1)
    (sc : s c = (byElt c t)⁻¹) (st : s t = t⁻¹)
    (tc : θ c = c) (tt : θ t = c * t)
    (partners : ∀ α : G ≃* G, α (H c t) = H c t → ∀ w ∈ U, α w ∈ U)
    (adj : ∀ p q : G, byElt (H c t) p = byElt (H c t) q → p * q⁻¹ ∈ U)
    (exclude : ∀ w : G, w = u c t ∨ w = v c t →
      w ∈ U → byElt w c⁻¹ ∈ U → byElt w (t^2) ∈ U → False) :
    byElt (H c t) (c * d c t) ∉ K c t ∧
    byElt (H c t) (c * d c t)⁻¹ ∉ K c t := by
  have move (w : G) (hw : w ∈ U) := partners θ (shear_H tc tt) w hw
  have forbid (w : G) (hw : w = u c t ∨ w = v c t) (inU : w ∈ U) : False := by
    have hm := move w inU
    have hr := partners s (reflect_H five sc st) w inU
    apply exclude w hw inU
    · have h : θ w = byElt w c⁻¹ := by
        rcases hw with rfl | rfl <;>
          simp only [byElt, u, v, d, map_mul, map_inv, tc, tt] <;> group
      exact h ▸ hm
    · have h : s w = (byElt w (t^2))⁻¹ := by
        rcases hw with rfl | rfl
        · exact turn sc st
        · exact turn_v sc st
      rwa [h, U.inv_mem_iff] at hr
  have mapped (p : G) : θ (byElt (H c t) p) = byElt (H c t) (θ p) := by
    simp only [byElt, map_mul, map_inv, shear_H tc tt]
  constructor
  · intro hin
    have he := shear_K tc tt hin
    have pre : θ (d c t * c) = c * d c t := by
      simp only [d, map_mul, map_inv, tc, tt]
      group
    have eq : byElt (H c t) (d c t * c) = byElt (H c t) (c * d c t) := by
      apply θ.injective
      rw [he, mapped, pre]
    have h := adj _ _ eq
    have f : d c t * c * (c * d c t)⁻¹ = θ (u c t) := by
      simp only [u, d, map_mul, map_inv, tc, tt]
      group
    rw [f] at h
    have inv := partners θ.symm (by
      apply θ.injective
      rw [MulEquiv.apply_symm_apply, shear_H tc tt]) _ h
    rw [MulEquiv.symm_apply_apply] at inv
    exact forbid _ (.inl rfl) inv
  · intro hin
    have he := shear_K tc tt hin
    rw [mapped] at he
    have h := adj _ _ he
    have f : θ ((c * d c t)⁻¹) * ((c * d c t)⁻¹)⁻¹ = v c t := by
      simp only [v, d, map_mul, map_inv, tc, tt]
      group
    rw [f] at h
    exact forbid _ (.inr rfl) h

#print axioms shear_pair
#print axioms midpoint_exclusion

end Wheel125.Shear
