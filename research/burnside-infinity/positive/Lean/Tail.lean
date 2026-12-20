-- codex-2f29
import Weighted
import Mathlib.Tactic.Ring

namespace Frontier
open Burnside5.Burnside Finset
def Geo (w : W) : Prop := ∀ v, len v < len w → ev w ≠ ev v
theorem geo_one : Geo 1 := fun v h => False.elim (Nat.not_lt_zero (len v) h)
theorem factors {x y : W} (h : Geo (x*y)) : Geo x ∧ Geo y := by
  constructor
  · intro z hz e
    apply h (z*y)
    · simpa only [len_mul,Nat.add_lt_add_iff_right] using hz
    · rw [map_mul,map_mul,e]
  · intro z hz e
    apply h (x*z)
    · simpa only [len_mul,Nat.add_lt_add_iff_left] using hz
    · rw [map_mul,map_mul,e]

/-- Exactly the minimal non-shortest words: deleting the first or the last
letter gives a shortest word. These are counts of spellings. -/
def Critical (d : W) : Prop :=
  ¬Geo d ∧ (∃ p i, d = p * letter i ∧ Geo p) ∧ (∃ j s, d = letter j * s ∧ Geo s)

theorem split_bad (w : W) (i : Bool) (hw : Geo w) (bad : ¬ Geo (w * letter i)) :
    ∃ u d, Geo u ∧ Critical d ∧ u * d = w * letter i := by
  suffices ∃ u d, Critical d ∧ u * d = w * letter i ∧ ∃ t, w = u*t by
    obtain ⟨u,d,hd,e,t,rfl⟩ := this
    exact ⟨u,d,(factors hw).1,hd,e⟩
  obtain ⟨l⟩ := w
  induction l with
  | nil =>
    exact ⟨1,1*letter i,⟨bad,⟨1,i,rfl,hw⟩,⟨i,1,by simp,geo_one⟩⟩,
      one_mul _,1,(one_mul _).symm⟩
  | cons j l ih =>
    let t := FreeMonoid.ofList l
    change Geo (letter j * t) at hw
    change ¬ Geo (letter j * t * letter i) at bad
    change ∃ u d, Critical d ∧ u*d = letter j*t*letter i ∧ ∃ z, letter j*t = u*z
    by_cases h : Geo (t*letter i)
    · exact ⟨1,letter j*t*letter i,⟨bad,⟨_,i,rfl,hw⟩,⟨j,_,mul_assoc _ _ _,h⟩⟩,
        one_mul _,_,(one_mul _).symm⟩
    obtain ⟨u,d,hd,e,z,ez⟩ := ih (factors hw).2 h
    change u*d = t*letter i at e
    change t = u*z at ez
    exact ⟨letter j*u,d,hd,by rw [mul_assoc,e,mul_assoc],z,by rw [mul_assoc,ez]⟩

/-- A path that hits zero stays at zero. -/
structure Weight where
  v : W → ℚ
  root : 0 < v 1
  lo : ∀ w, v w = 0 ∨ 2/5 ≤ v w
  hi : ∀ w, v w ≤ 1
  zero : ∀ u d, v u = 0 → v (u*d) = 0
  expand : ∀ w, 191/100 * v w ≤ v (w*letter true) + v (w*letter false)
  short : ∀ u d, Critical d → len d ≤ 26 → v (u*d) = 0

def Visible (v : Weight) (d : W) : Prop :=
  Critical d ∧ ∃ u, Geo u ∧ v.v (u*d) ≠ 0

/-- The outstanding hypothesis. It suffices to bound the number of visible
critical words of length k, in the ordinary Burnside group. -/
def Tail (v : Weight) : Prop :=
  ∀ k : ℕ, 27 ≤ k → ∀ T : Finset W, (∀ d ∈ T, Visible v d ∧ len d = k) →
    (T.card : ℚ) ≤ (38/25)^k

theorem toll {v : Weight} (h : Tail v) (n : ℕ) (D : Finset W)
    (hD : ∀ d ∈ D, Visible v d ∧ len d ≤ n) :
    ∑ d ∈ D, (100/87 : ℚ)*(25/46)^len d < 7/184 := by
  have large (d : W) (hd : d ∈ D) : 27 ≤ len d := by
    obtain ⟨⟨c,u,_,hu⟩,_⟩ := hD d hd
    exact Nat.le_of_not_gt fun k => hu (v.short u d c (Nat.le_of_lt_succ k))
  have maps (d : W) (hd : d ∈ D) : len d - 27 ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) (hD d hd).2))
  rw [← sum_fiberwise_of_maps_to maps]
  let r : ℚ := 19/23
  have upper : (∑ i ∈ range (n+1), r^i) ≤ 1/(1-r) := by
    have e := geom_sum_mul r (n+1)
    have hpos : 0 ≤ r^(n+1) := pow_nonneg (by unfold r; norm_num) _
    unfold r at *
    linarith
  apply lt_of_le_of_lt _ numerical
  apply le_trans (b := ∑ i ∈ range (n+1), (100/87:ℚ)*r^27*r^i)
  · apply sum_le_sum
    intro i _
    let T := D.filter (fun d => len d - 27 = i)
    have same (d : W) (hd : d ∈ T) : Visible v d ∧ len d = i+27 := by
      obtain ⟨hd,he⟩ := mem_filter.mp hd
      exact ⟨(hD d hd).1,by have := large d hd; omega⟩
    have b := h (i+27) (by omega) T same
    change (∑ d ∈ T, (100/87:ℚ)*(25/46)^len d) ≤ _
    calc
      _ = ∑ _d ∈ T, (100/87:ℚ)*(25/46)^(i+27) :=
        sum_congr rfl fun d hd => by rw [(same d hd).2]
      _ = (T.card : ℚ) * (100/87*(25/46)^(i+27)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (38/25:ℚ)^(i+27) * (100/87*(25/46)^(i+27)) :=
        mul_le_mul_of_nonneg_right b (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
      _ = _ := by
        rw [mul_left_comm,← mul_pow,show (38/25:ℚ)*(25/46)=r by unfold r; norm_num,
          pow_add]
        rw [← mul_assoc, mul_right_comm]
  · rw [← mul_sum]
    apply le_trans (mul_le_mul_of_nonneg_left upper
      (mul_nonneg (by norm_num) (pow_nonneg (by unfold r; norm_num) _)))
    rw [← mul_div_assoc, mul_one]

def score (v : Weight) (w : W) : ℚ := (25/46)^len w * v.v w
def mass (v : Weight) (w : W) : ℚ := if v.v w = 0 then 0 else (25/46)^len w
structure Potential (v : Weight) where
  z : W → ℚ
  root : z 1 = 0
  nonneg : ∀ w, 0 ≤ z w
  step : ∀ w, score v w - 87/100 * mass v w ≥
    z (w * letter true) + z (w * letter false) - z w

theorem score_grow (v : Weight) (w : W) :
    191/184 * score v w ≤ score v (w*letter true) + score v (w*letter false) := by
  simp only [score,len_mul,len_letter,pow_succ]
  have h := mul_le_mul_of_nonneg_left (v.expand w)
    (show (0:ℚ) ≤ (25/46)^(len w+1) by exact pow_nonneg (by norm_num) _)
  rw [pow_succ] at h
  linarith

theorem score_upper (v : Weight) (u d : W) :
    score v (u*d) ≤ mass v u * (25/46)^len d := by
  by_cases hu : v.v u = 0
  · simp [mass,score,hu,v.zero u d hu]
  simp only [mass,ite_eq_right hu,score,len_mul,pow_add]
  exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg (by norm_num) _)
    (pow_nonneg (by norm_num) _)) (v.hi _)
end Frontier
