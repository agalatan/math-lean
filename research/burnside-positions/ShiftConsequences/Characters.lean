-- codex-2f29. An abelian quotient cannot retain the first generator.
import Exclusion

namespace ThreeShifts
variable {G : Type*} [Group G] {K : Type*} [CommGroup K]

private theorem map_conj (φ : G →* K) (x g : G) : φ (cj x g) = φ x := by
  rw [cj,map_mul,map_mul,map_inv,mul_comm (φ g)⁻¹,mul_assoc,inv_mul_cancel,mul_one]

private theorem map_diff (φ : G →* K) (x g : G) : φ (diff x g) = 1 := by
  rw [diff,map_mul,map_inv,map_conj,inv_mul_cancel]

private theorem square_trivial {x : K} (h : x^5 = 1) (e : x*x = 1) : x = 1 := by
  simpa only [pow_succ,pow_zero,one_mul,e,one_mul] using h

/-- Handles both possibilities for W. If W vanishes we use Q ∈ ⟨L⟩.
Otherwise P ∈ ⟨W⟩. The two constant exponents after abelianization
are -1 and 2h, both units modulo five. -/
theorem first_killed (five : ∀ x : G, x^5 = 1)
    (cyc : CyclicCentralizers G) (a t u g : G) (j h : ℕ)
    (hh : 1 ≤ h ∧ h ≤ 4) (hl : diff a u ≠ 1)
    (c : Commute (cj (diff (diff a u) (((cj a t)^2)⁻¹*a)) g)
      (cj (a^h * cj (a^h) t⁻¹) (a^j)⁻¹)) (φ : G →* K) : φ a = 1 := by
  let L := diff a u
  let Q := ((cj a t)^2)⁻¹*a
  let W := cj (diff L Q) g
  let P := cj (a^h * cj (a^h) t⁻¹) (a^j)⁻¹
  by_cases hw : W = 1
  · have hq : Commute L Q := by
      have e : diff L Q = 1 := by
        calc
          _ = cj W g⁻¹ := by unfold W cj; group
          _ = 1 := by rw [hw]; simp [cj]
      rw [diff,cj,inv_mul_eq_one,mul_assoc,eq_comm,inv_mul_eq_iff_eq_mul] at e
      exact e
    obtain ⟨k, hk⟩ := cyc L Q hl hq
    have e : φ Q = 1 := by rw [hk,map_pow]; unfold L; rw [map_diff,one_pow]
    unfold Q at e
    rw [map_mul,map_inv,map_pow,map_conj,inv_mul_eq_one,pow_two] at e
    exact mul_right_cancel (show φ a * φ a = 1 * φ a by rwa [one_mul])
  · obtain ⟨k, hk⟩ := cyc W P hw c
    have e : φ P = 1 := by rw [hk,map_pow]; unfold W; rw [map_conj,map_diff,one_pow]
    unfold P at e
    rw [map_conj,map_mul,map_conj] at e
    have ep : φ (a^h) = 1 := square_trivial (by rw [← map_pow,five,map_one]) e
    exact MonoidHom.mem_ker.mp (extract (M := φ.ker) five hh (MonoidHom.mem_ker.mpr ep))

/-- Once a map kills both generators, its kernel contains every word. -/
theorem pair_killed (a t : G) (gen : Subgroup.closure ({a,t} : Set G) = ⊤)
    (φ : G →* K) (ha : φ a = 1) (ht : φ t = 1) (v : G) : φ v = 1 := by
  have eq : Subgroup.closure ({a,t} : Set G) ≤ φ.ker :=
    (Subgroup.closure_le _).mpr (Set.pair_subset_iff.mpr ⟨ha,ht⟩)
  rw [gen] at eq
  exact eq (Subgroup.mem_top v)

#print axioms first_killed
#print axioms pair_killed
end ThreeShifts
