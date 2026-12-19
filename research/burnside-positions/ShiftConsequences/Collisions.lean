-- codex-2f29. The two matches can have different starting positions.
import Three

namespace ThreeShifts
variable {G : Type*} [Group G]

def R (Y a t : G) (j : ℕ) := Y⁻¹ * (a^j * t)^2

/-- Cancel the common prefix of the two commutators and the common suffix
of the conjugating elements. This requires the ratios in this order. -/
theorem equal_iff (v Y a t : G) (j h : ℕ) :
    diff v (R Y a t j) = diff v (R Y a t (j+h)) ↔
      Commute (cj v Y⁻¹) (cj (a^h * cj (a^h) t⁻¹) (a^j)⁻¹) := by
  let r := R Y a t j
  let s := R Y a t (j+h)
  let p := cj (a^h * cj (a^h) t⁻¹) (a^j)⁻¹
  have he : s*r⁻¹ = cj p Y := by
    unfold r s R p cj
    rw [pow_add, pow_two, pow_two]
    group
  have hc : cj v r = cj v s ↔ Commute v (s*r⁻¹) := by
    constructor
    · intro hvs
      change v * (s*r⁻¹) = s*r⁻¹ * v
      calc
        _ = s * cj v s * r⁻¹ := by unfold cj; group
        _ = _ := by rw [← hvs]; unfold cj; group
    · intro hvs
      calc
        _ = s⁻¹ * (s*r⁻¹ * v) * r := by unfold cj; group
        _ = _ := by rw [← hvs.eq]; unfold cj; group
  change v⁻¹ * cj v r = v⁻¹ * cj v s ↔ Commute (cj v Y⁻¹) p
  rw [mul_left_cancel_iff, hc, he]
  constructor
  · intro hm
    change cj v Y⁻¹ * p = p * cj v Y⁻¹
    calc
      _ = Y * (v * cj p Y) * Y⁻¹ := by unfold cj; group
      _ = _ := by rw [hm.eq]; unfold cj; group
  · intro hm
    change v * cj p Y = cj p Y * v
    calc
      _ = Y⁻¹ * (cj v Y⁻¹ * p) * Y := by unfold cj; group
      _ = _ := by rw [hm.eq]; unfold cj; group

/-- After two matches at the same spacing, only the joint centralizer and
the two conclusions about the row are needed. Both are proved separately
in the accompanying argument in the FC quotient. -/
theorem two_matches (five : ∀ x : G, x^5 = 1) (v Y a t : G) (j k h : ℕ)
    (first : diff v (R Y a t j) = diff v (R Y a t (j+h)))
    (second : diff v (R Y a t (j+k)) = diff v (R Y a t (j+k+h)))
    (rigid : ∀ u, Commute u (a^k) →
      Commute u (cj (a^h * cj (a^h) t⁻¹) (a^j)⁻¹) → u = 1)
    (row : let w := cj v Y⁻¹
           let p := cj (a^h * cj (a^h) t⁻¹) (a^j)⁻¹
           Commute w p → Commute w (cj p (a^k)⁻¹) →
           Commute w (cj w (a^k)) ∧ Commute (diff (diff w (a^k)) (a^k)) (a^k)) :
    v = 1 := by
  let w := cj v Y⁻¹
  let p := cj (a^h * cj (a^h) t⁻¹) (a^j)⁻¹
  have hp : Commute w p := (equal_iff v Y a t j h).mp first
  have hq : Commute w (cj p (a^k)⁻¹) := by
    have e := (equal_iff v Y a t (j+k) h).mp second
    rw [Nat.add_comm j k, pow_add] at e
    rw [show cj p (a^k)⁻¹ = cj (a^h * cj (a^h) t⁻¹) (a^k * a^j)⁻¹ by
      unfold p cj; group]
    exact e
  obtain ⟨hc, hd⟩ := row hp hq
  have hwp : Commute (cj w (a^k)) p := by
    change cj w (a^k) * p = p * cj w (a^k)
    calc
      _ = (a^k)⁻¹ * (w * cj p (a^k)⁻¹) * a^k := by unfold cj; group
      _ = _ := by rw [hq.eq]; unfold cj; group
  have hw := short_row five w (a^k) p rigid hc hd hp hwp
  calc
    v = cj w Y := by unfold w cj; group
    _ = 1 := by rw [hw]; simp [cj]

#print axioms equal_iff
#print axioms two_matches
end ThreeShifts
