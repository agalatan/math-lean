-- Burnside5/Core/LogWeights.lean
import Burnside5.Core.LogChecks
import Mathlib.Algebra.Group.TypeTags.Basic

namespace Burnside5

/-!
Weight balance on every projective line for an arbitrary number of fifth powers.
The projection uses only the six monomials with a single switch of letter.
-/
namespace Burnside.TruncLog.Path
variable {α : Type*} [DecidableEq α] {n : ℕ}

/-- Exponent sum of one letter, reduced modulo five. -/
def weight (a : α) (g : FreeGroup α) : K :=
  Multiplicative.toAdd (FreeGroup.lift
    (fun c => Multiplicative.ofAdd (if a = c then (1:K) else 0)) g)

theorem weight_mul (a : α) (g h : FreeGroup α) :
    weight a (g*h) = weight a g + weight a h := by
  rw [weight, map_mul]
  rfl

theorem weight_inv (a : α) (g : FreeGroup α) : weight a g⁻¹ = -weight a g := by
  rw [weight, map_inv]
  rfl

theorem weight_gen (a c : α) : weight a (FreeGroup.of c) = if a = c then 1 else 0 := by
  rw [weight, FreeGroup.lift_apply_of]
  rfl

theorem first_mul (w : Fin n → α) (hn : n ≤ 14) (i : Fin n) (g h : FreeGroup α) :
    (model w hn).p (g*h) i.castSucc i.succ =
    (model w hn).p g i.castSucc i.succ + (model w hn).p h i.castSucc i.succ := by
  let m := model w hn
  have hh : m.p g * m.p h ∈ band n 2 := band_mul (eval_mem w hn g) (eval_mem w hn h)
  rw [Model.p_mul, Matrix.add_apply, hh i.castSucc i.succ (by simp), add_zero,
    Matrix.add_apply]

theorem first (w : Fin n → α) (hn : n ≤ 14) (i : Fin n) (g : FreeGroup α) :
    (model w hn).p g i.castSucc i.succ = weight (w i) g := by
  induction g using FreeGroup.induction_on with
  | one => simp [weight]
  | of c => simp [p_letter, shift, weight_gen]
  | inv_of c ih =>
    have hh := first_mul w hn i (FreeGroup.of c) (FreeGroup.of c)⁻¹
    rw [mul_inv_cancel, Model.p_one, Matrix.zero_apply, ih] at hh
    rw [weight_inv]
    exact eq_neg_of_add_eq_zero_right hh.symm
  | mul g h hg hh => rw [first_mul, weight_mul, hg, hh]

theorem stride (a : A n) (ha : a ∈ band n 1) (j : Fin n) :
    (a^(j.val+1)) 0 j.succ = (a^j.val) 0 j.castSucc * a j.castSucc j.succ := by
  rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single_of_mem j.castSucc (Finset.mem_univ _)]
  intro k _ h
  by_cases hk : k.val < j.val
  · rw [band_pow ha j.val 0 k (by simpa using hk), zero_mul]
  · have hh : j.val ≠ k.val := by
      intro he
      apply h
      exact Fin.ext he.symm
    rw [ha k j.succ (by rw [Fin.val_succ]; omega), mul_zero]

/-- Leading degree-five contribution of a single root. -/
def tensor (w : Fin 5 → α) (g : FreeGroup α) : K :=
  weight (w 0) g * weight (w 1) g * weight (w 2) g * weight (w 3) g * weight (w 4) g

theorem leading (w : Fin 5 → α) (g : FreeGroup α) :
    (model w (by decide)).p (g^5) 0 (Fin.last 5) = tensor w g := by
  let m := model w (by decide)
  have he (j : Fin 5) : (m.p g ^ (j.val+1)) 0 j.succ =
      (m.p g ^ j.val) 0 j.castSucc * weight (w j) g := by
    rw [stride _ (show m.p g ∈ band 5 1 from eval_mem w _ g), first]
  rw [Model.p_fifth]
  exact ((he 4).trans (congrArg (· * weight (w 4) g) (he 3))).trans (by
    change (m.p g ^ 3) 0 (3 : Fin 5).castSucc * weight (w 3) g * weight (w 4) g = _
    have h₂ : (m.p g ^ 3) 0 (3 : Fin 5).castSucc =
        (m.p g ^ 2) 0 (2 : Fin 5).castSucc * weight (w 2) g := he 2
    have h₁ : (m.p g ^ 2) 0 (2 : Fin 5).castSucc =
        (m.p g ^ 1) 0 (1 : Fin 5).castSucc * weight (w 1) g := he 1
    have h₀ : (m.p g ^ 1) 0 (1 : Fin 5).castSucc = weight (w 0) g := by
      rw [pow_one]
      exact first w _ 0 g
    rw [h₂, h₁, h₀]
    rfl)

/-- Cross terms cannot affect the leading tensor equation. -/
theorem tensorSum (w : Fin 5 → α) (l : List (FreeGroup α)) :
    (model w (by decide)).p (fifths l) 0 (Fin.last 5) = (l.map (tensor w)).sum := by
  let m := model w (by decide)
  induction l with
  | nil => simp [fifths]
  | cons g t ih =>
    have hh : m.p (g^5) * m.p (fifths t) ∈ band 5 10 := m.mul (m.fifth g) (m.fifths_deep t)
    rw [show fifths (g::t) = g^5 * fifths t by rfl, Model.p_mul,
      band_cut (by decide : 5 < 10) hh, add_zero, Matrix.add_apply, leading, ih,
      List.map_cons, List.sum_cons]

theorem tensorZero (w : Fin 5 → α) {l : List (FreeGroup α)} {x y : FreeGroup α}
    (h : fifths l * (Short.word x y)⁻¹ ∈ (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries 5) :
    (l.map (tensor w)).sum = 0 := by
  let m := model w (by decide)
  have hp := m.congruence (fun _ hb => band_cut (by decide : 5 < 6) hb) h
  have ht : m.p (fifths l) = 0 := by
    rw [Model.p, hp]
    exact band_cut (by decide : 5 < 9) (m.word_order x y)
  rw [← tensorSum, ht, Matrix.zero_apply]

private theorem sumSub {β : Type*} (l : List β) (f g : β → K) :
    (l.map (fun v => f v - g v)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; abel

private theorem sumScale {β : Type*} (l : List β) (c : K) (f : β → K) :
    (l.map (fun v => c * f v)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

/-- Word X^i Y^(5-i), using false for x and true for y. -/
def switches (i : ℕ) (j : Fin 5) : Bool := decide (i ≤ j.val)

def finiteLine (s : K) (g : FreeGroup Bool) : K :=
  if weight true g = s * weight false g then weight false g else 0

def vertical (g : FreeGroup Bool) : K :=
  if weight false g = 0 then weight true g else 0

set_option maxHeartbeats 1500000 in
/-- Indicator for slope s, weighted by the first coordinate. -/
theorem finiteIndicator (s : K) (g : FreeGroup Bool) :
    finiteLine s g =
      tensor (switches 5) g - tensor (switches 1) g - s * tensor (switches 2) g -
      s^2 * tensor (switches 3) g - s^3 * tensor (switches 4) g -
      s^4 * tensor (switches 5) g := by
  have ht : ∀ s a b : ZMod 5, (if b = s*a then a else 0) =
      a*a*a*a*a - a*b*b*b*b - s*(a*a*b*b*b) -
      s^2*(a*a*a*b*b) - s^3*(a*a*a*a*b) - s^4*(a*a*a*a*a) := by decide
  exact ht s (weight false g) (weight true g)

theorem verticalIndicator (g : FreeGroup Bool) :
    vertical g = tensor (switches 0) g - tensor (switches 4) g := by
  have ht : ∀ a b : ZMod 5, (if a = 0 then b else 0) = b*b*b*b*b - a*a*a*a*b := by decide
  exact ht (weight false g) (weight true g)

/-- On every occupied direction the scalar weights sum to zero. -/
theorem balanced {l : List (FreeGroup Bool)} {x y : FreeGroup Bool}
    (h : fifths l * (Short.word x y)⁻¹ ∈ (⊤ : Subgroup (FreeGroup Bool)).lowerCentralSeries 5) :
    (∀ s : K, (l.map (finiteLine s)).sum = 0) ∧ (l.map vertical).sum = 0 := by
  constructor
  · intro s
    rw [funext (finiteIndicator s)]
    simp only [sumSub, sumScale, tensorZero _ h, mul_zero, sub_zero]
  · rw [funext verticalIndicator, sumSub, tensorZero _ h, tensorZero _ h, sub_zero]

theorem balancedThrough {l : List (FreeGroup Bool)} {x y : FreeGroup Bool}
    {d : ℕ} (hd : 5 ≤ d)
    (h : fifths l * (Short.word x y)⁻¹ ∈ (⊤ : Subgroup (FreeGroup Bool)).lowerCentralSeries d) :
    (∀ s : K, (l.map (finiteLine s)).sum = 0) ∧ (l.map vertical).sum = 0 :=
  balanced (x := x) (y := y) ((⊤ : Subgroup (FreeGroup Bool)).lowerCentralSeries_antitone hd h)

end Burnside.TruncLog.Path

end Burnside5
