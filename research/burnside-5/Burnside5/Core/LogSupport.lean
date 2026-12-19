-- Burnside5/Core/LogSupport.lean
import Burnside5.Core.LogTarget

namespace Burnside5

namespace Burnside.TruncLog

section Normalize
variable {G R : Type*} [Group G] [Ring R] (m : Model G R)

/-- For rq = 1 mod 5 the q-th power normalizes a column of weight r. -/
theorem Model.normalize (g : G) (r q : ℤ) (hr : ∃ t : ℤ, r*q = 1 + 5*t) :
    r • m.column (g^q) = m.column g := by
  obtain ⟨t,ht⟩ := hr
  have hc : (5:ℤ) • m.column g = 0 := by
    rw [show (5:ℤ) = ↑(5:ℕ) by rfl, natCast_zsmul]
    exact m.char (m.column g)
  rw [m.column_zpow, ← mul_smul, ht, add_smul, one_smul, mul_comm (5:ℤ), mul_smul,
    hc, smul_zero, add_zero]


/-- The adjustment loses no information in the filtered representation. -/
theorem Model.adjusted_iff (l : List G) {z : G} (hz : m.p z ∈ m.D 9) :
    m.sumLog (adjusted l) = m.p z ↔ m.ρ (fifths l) = m.ρ z := by
  refine ⟨?_, m.target hz⟩
  intro h
  rw [← m.suffix_log] at h
  have hh := m.log_offset (m.fifths_deep l)
  rw [h] at hh
  have hp := m.fifths_deep l
  have hsq := m.stable_mul hp hp hh hh
  rw [Model.log, ← hsq, m.kill hz hz (by decide), nsmul_zero, sub_zero] at h
  exact sub_left_inj.mp h
end Normalize

namespace Path
abbrev F := FreeGroup Bool

def active (g : F) : Bool := decide (weight false g ≠ 0 ∨ weight true g ≠ 0)

theorem inactive {g : F} (h : active g = false) (a : Bool) : weight a g = 0 := by
  simp [active] at h
  cases a
  · exact h.1
  · exact h.2

theorem inactiveOrder {n : ℕ} (w : Fin n → Bool) (hn : n ≤ 14)
    {g : F} (h : active g = false) : (model w hn).p g ∈ band n 2 := by
  intro i j hj
  by_cases hu : j.val < i.val + 1
  · exact eval_mem w hn g i j hu
  · let k : Fin n := ⟨i.val,by omega⟩
    have hi : k.castSucc = i := Fin.ext rfl
    have hk : k.succ = j := by apply Fin.ext; rw [Fin.val_succ]; dsimp [k]; omega
    rw [← hi, ← hk, first, inactive h]

theorem inactiveFifth {g : F} (h : active g = false) :
    (pathModel keyWord (by decide : 9 ≤ 14)).ρ (g^5) = 1 := by
  let m := pathModel keyWord (by decide : 9 ≤ 14)
  have hg : m.p g ∈ band 9 2 := inactiveOrder _ _ h
  have ht : m.p (g^5) ∈ band 9 10 := by
    rw [Model.p_fifth, pow_succ, pow_succ, pow_succ, pow_two]
    exact band_mul (band_mul (band_mul (band_mul hg hg) hg) hg) hg
  exact sub_eq_zero.mp (band_cut (by decide : 9 < 10) ht)

theorem prune (l : List F) :
    let m := pathModel keyWord (by decide : 9 ≤ 14)
    m.ρ (fifths (l.filter active)) = m.ρ (fifths l) := by
  induction l with
  | nil => rfl
  | cons g t ih =>
    cases hg : active g with
    | true =>
      simp only [List.filter_cons, hg, ↓reduceIte]
      rw [show fifths (g :: t.filter active) = g^5 * fifths (t.filter active) by rfl,
        show fifths (g::t) = g^5 * fifths t by rfl, map_mul, map_mul, ih]
    | false =>
      simp only [List.filter_cons, hg, Bool.false_eq_true, ↓reduceIte]
      rw [show fifths (g::t) = g^5 * fifths t by rfl, map_mul, inactiveFifth hg, one_mul, ih]

theorem keepLine (l : List F) (f : F → K) (hf : ∀ g, active g = false → f g = 0) :
    ((l.filter active).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons g t ih =>
    cases hg : active g with
    | true => simp [hg, ih]
    | false => simp [hg, ih, hf g hg]

theorem twoActive {l : List F}
    (h : fifths l * (Short.word X Y)⁻¹ ∈ (⊤ : Subgroup F).lowerCentralSeries 9) :
    2 ≤ (l.filter active).length := by
  let m := pathModel keyWord (by decide : 9 ≤ 14)
  have hp := m.congruence (fun _ hb => band_cut (by decide : 9 < 10) hb) h
  have hne : m.ρ (Short.word X Y) ≠ 1 := by
    intro he
    have ht := coefficient
    change entry (m.ρ (Short.word X Y)-1) 0 9 = 4 at ht
    rw [he, sub_self] at ht
    exact (by decide : (0:ZMod 5) ≠ 4) ht
  have hp' : m.ρ (fifths (l.filter active)) ≠ 1 := by
    rw [prune, hp]
    exact hne
  obtain ⟨hf,hv⟩ := balancedThrough (by decide : 5 ≤ 9) h
  have hs (s : K) : ((l.filter active).map (finiteLine s)).sum = 0 := by
    rw [keepLine _ _ (by intro g hg; simp [finiteLine, inactive hg]), hf]
  have hu : ((l.filter active).map vertical).sum = 0 := by
    rw [keepLine _ _ (by intro g hg; simp [vertical, inactive hg]), hv]
  cases he : l.filter active with
  | nil =>
    rw [he, show fifths ([] : List F) = 1 by rfl, map_one] at hp'
    exact False.elim (hp' rfl)
  | cons g t =>
    cases t with
    | cons a t => simp
    | nil =>
      rw [he, show fifths [g] = g^5 by simp [fifths]] at hp'
      simp only [he, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs hu
      have hg : weight false g = 0 := by
        by_contra hn
        have hr : ∀ a b : ZMod 5, a ≠ 0 → b*a^3*a = b := by decide
        have h₀ := hs (weight true g * weight false g ^ 3)
        rw [finiteLine, hr _ _ hn, ite_eq_left rfl] at h₀
        exact hn h₀
      rw [vertical, ite_eq_left hg] at hu
      exact False.elim (hp' (inactiveFifth (by simp [active, hg, hu])))

end Path
end Burnside.TruncLog

end Burnside5
