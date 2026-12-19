-- codex-2f29. Two positions in the short-row calculation.
import Engel

/-!
Two commuting positions on a short row, and three matched shifts.
Use the conventions x^a = a⁻¹ x a and [x,a] = x⁻¹ x^a.
-/

namespace ThreeShifts
variable {G : Type*} [Group G]

private theorem fix_iff (x a : G) : cj x a = x ↔ Commute x a := by
  unfold cj Commute SemiconjBy
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]

private theorem diff_one (x a : G) : diff x a = 1 ↔ Commute x a := by
  rw [diff, inv_mul_eq_one, eq_comm, fix_iff]

private theorem step {x a b : G} (h : Commute (cj x a) b) :
    diff x (a * b) = diff x a := by
  unfold diff
  rw [show cj x (a*b) = cj (cj x a) b by unfold cj; group, (fix_iff _ _).mpr h]

private theorem comp (x a b : G) : cj x (a*b) = cj (cj x a) b := by
  unfold cj
  group

private theorem fixed_square (five : ∀ x : G, x^5 = 1) {x a : G}
    (h : cj (cj x a) a = x) : Commute x a := by
  apply (fix_iff _ _).mp
  have ha : a*a*(a*a)*a = 1 := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using five a
  have hx : cj x (a*a*(a*a)*a) = x := by rw [ha]; simp [cj]
  rwa [comp, comp x (a*a), comp x a, h, comp x a, h] at hx

private theorem exchange {z a p : G}
    (h : Commute (diff z p) (a*p)) : cj (diff z p) a = (diff z p⁻¹)⁻¹ := by
  have he := (fix_iff _ _).mpr h
  rw [comp] at he
  calc
    _ = cj (cj (cj (diff z p) a) p) p⁻¹ := by rw [← comp, mul_inv_cancel]; simp [cj]
    _ = cj (diff z p) p⁻¹ := by rw [he]
    _ = _ := by unfold cj diff; unfold cj; group

private theorem vanish {z a p : G} (five : ∀ x : G, x^5 = 1)
    (rigid : ∀ v, Commute v a → Commute v p → v = 1)
    (hz : Commute z a) (h : Commute (diff z p) (a*p))
    (hi : Commute (diff z p⁻¹) (a*p⁻¹)) : z = 1 := by
  have hp := exchange h
  have hn := exchange hi
  rw [inv_inv] at hn
  have ha : Commute (diff z p) a := by
    apply fixed_square five
    rw [hp, show cj (diff z p⁻¹)⁻¹ a = (cj (diff z p⁻¹) a)⁻¹ by unfold cj; group,
        hn, inv_inv]
  have hb : Commute (diff z p) p := by
    simpa only [inv_mul_cancel_left] using ha.inv_right.mul_right h
  exact rigid z hz ((diff_one _ _).mp (rigid _ ha hb))

private theorem twisted {y a p : G} (five : ∀ x : G, x^5 = 1)
    (h : Commute y (cj y a)) (hy : Commute y p) (hy' : Commute (cj y a) p)
    (hz : Commute (diff (diff y a) a) a) :
    Commute (diff (diff (diff y a) a) p) (a*p) := by
  let x := cj y a⁻¹
  have hx : cj x a = y := by unfold x cj; group
  have adj : Commute x (cj x (a*p)) := by
    rw [comp, hx, (fix_iff _ _).mpr hy]
    change x * y = y * x
    calc
      _ = a * (y * cj y a) * a⁻¹ := by unfold x cj; group
      _ = _ := by rw [h.eq]; unfold x cj; group
  have h1 : diff x (a*p) = diff x a := step (hx.symm ▸ hy : Commute (cj x a) p)
  have he : cj (diff x a) a = diff y a := by unfold diff; rw [hx]; unfold x cj; group
  have h2 : diff (diff x a) (a*p) = diff (diff x a) a :=
    step (he.symm ▸ hy.inv_left.mul_left hy' : Commute (cj (diff x a) a) p)
  have hs : diff (diff x a) a = diff (diff y a) a := by
    have e : cj (diff (diff x a) a) a = diff (diff y a) a := by
      unfold diff; unfold x cj; group
    calc
      _ = cj (cj (diff (diff x a) a) a) a⁻¹ := by rw [← comp, mul_inv_cancel]; simp [cj]
      _ = _ := by rw [e, (fix_iff _ _).mpr hz.inv_right]
  have h3 : diff (diff (diff y a) a) (a*p) = diff (diff (diff y a) a) p := by
    let z := diff (diff y a) a
    change z⁻¹ * cj z (a*p) = z⁻¹ * cj z p
    rw [comp, (fix_iff _ _).mpr (show Commute z a from hz)]
  have hf := engel five x (a*p) adj
  rw [h1, h2, hs, h3] at hf
  exact (diff_one _ _).mp hf

/-- Two consecutive entries centralizing p on an abelian row of length at most
three force the seed to vanish if a and p have trivial joint centralizer. -/
theorem short_row (five : ∀ x : G, x^5 = 1) (y a p : G)
    (rigid : ∀ v, Commute v a → Commute v p → v = 1)
    (h : Commute y (cj y a)) (hz : Commute (diff (diff y a) a) a)
    (hy : Commute y p) (hy' : Commute (cj y a) p) : y = 1 := by
  have hd := vanish five rigid hz (twisted five h hy hy' hz)
    (twisted five h hy.inv_right hy'.inv_right hz)
  have hk := rigid _ ((diff_one _ _).mp hd) (hy.inv_left.mul_left hy')
  exact rigid y ((diff_one _ _).mp hk) hy

/-- Use only the two successive ratios of three shifted tests. -/
theorem ratios (five : ∀ x : G, x^5 = 1) (y a p r s t : G)
    (rigid : ∀ v, Commute v a → Commute v p → v = 1)
    (row : Commute y p → Commute y (cj p a⁻¹) →
      Commute y (cj y a) ∧ Commute (diff (diff y a) a) a)
    (rs : r⁻¹*s = p) (st : s⁻¹*t = cj p a⁻¹)
    (hr : Commute y r) (hs : Commute y s) (ht : Commute y t) : y = 1 := by
  have hp : Commute y p := rs ▸ hr.inv_right.mul_right hs
  have hq : Commute y (cj p a⁻¹) := st ▸ hs.inv_right.mul_right ht
  obtain ⟨h, hz⟩ := row hp hq
  apply short_row five y a p rigid h hz hp
  change cj y a * p = p * cj y a
  calc
    _ = a⁻¹ * (y * cj p a⁻¹) * a := by unfold cj; group
    _ = _ := by rw [hq.eq]; unfold cj; group

#print axioms short_row
#print axioms ratios
end ThreeShifts
