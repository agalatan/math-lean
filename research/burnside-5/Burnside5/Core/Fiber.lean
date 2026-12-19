-- Burnside5/Core/Fiber.lean
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

namespace Burnside5

namespace Burnside.Fiber
abbrev K := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev Col := Fin 5 → Fin 3 → K
def u (i : Fin 5) : K := i.val
def a : Col := fun i _ => u i
def cell (w v : Col) (i : Fin 5) : K :=
  w i 0 * v i 0 + w i 1 * v i 1 + w i 2 * v i 2
def m (w v : Col) : K := ∑ i, cell w v i

lemma pair {p q x y : K} (hp : p ≠ 0) (h : p+q=0) (hx : p*x+q*y=0) : x=y := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show p*(x-y)=0 by linear_combination hx - y*h)).resolve_left hp

lemma triple {p q r x y z : K} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (h : p+q+r=0) (hx : p*x+q*y+r*z=0) (hx2 : p*(x*x)+q*(y*y)+r*(z*z)=0) :
    x=y ∧ x=z := by
  have hh : p*(x-y)*(x-z)=0 := by linear_combination hx2 - (y+z)*hx + y*z*h
  rcases mul_eq_zero.mp hh with h₁ | h₂
  · have e := sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hp)
    subst y
    exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp
      (show r*(x-z)=0 by linear_combination x*h-hx)).resolve_left hr)⟩
  · have e := sub_eq_zero.mp h₂
    subst z
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp
      (show q*(x-y)=0 by linear_combination x*h-hx)).resolve_left hq), rfl⟩

lemma affine (v : Fin 5 → K)
    (h₀ : ∑ i, v i = 0)
    (h₁ : ∑ i, u i * v i = 0)
    (h₂ : ∑ i, u i * u i * v i = 0) :
    ∃ α δ : K, ∀ i, v i = α * u i + δ := by
  simp [Fin.sum_univ_succ, u] at h₀ h₁ h₂
  refine ⟨v 1 - v 0, v 0, ?_⟩
  intro i
  fin_cases i <;> simp [u]
  all_goals have h5 : (5:K) = 0 := by decide
  · apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (2:K)*(v 2-((v 1-v 0)*2+v 0))=0 by
      linear_combination 12*h₀-7*h₁+h₂-(2*v 0+2*v 1)*h5)).resolve_left (by decide)
  · linear_combination -8*h₀+6*h₁-h₂+2*v 0*h5
  · apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (2:K)*(v 4-((v 1-v 0)*4+v 0))=0 by
      linear_combination 6*h₀-5*h₁+h₂-2*v 1*h5)).resolve_left (by decide)

lemma onFibres (w f : Col)
    (h0 : ∀ i, w i 0 ≠ 0) (h1 : ∀ i, w i 1 ≠ 0)
    (h2 : w 0 2 ≠ 0) (pad : ∀ i, i ≠ 0 → w i 2 = 0)
    (mass : ∀ i, cell w 1 i = 0) (hf : ∀ i, cell w f i = 0)
    (hf2 : m w (f*f) = 0) :
    ∀ i j, w i j ≠ 0 → f i j = f i 0 := by
  have P (i) (hi : i ≠ 0) : f i 0 = f i 1 := by
    apply pair (h0 i) (q := w i 1)
    · simpa [cell, pad i hi] using mass i
    · simpa [cell, pad i hi] using hf i
  have Q (i) (hi : i ≠ 0) : cell w (f*f) i = 0 := by
    have e : w i 0 + w i 1 = 0 := by simpa [cell, pad i hi] using mass i
    simp [cell, pad i hi, P i hi, ← add_mul, e]
  have hs : cell w (f*f) 0 = 0 := by
    unfold m at hf2
    rw [Finset.sum_eq_single 0 (fun i _ hi => Q i hi) (by simp)] at hf2
    exact hf2
  have A := triple (h0 0) (h1 0) h2 (by simpa [cell] using mass 0)
    (x := f 0 0) (y := f 0 1) (z := f 0 2) (hf 0) hs
  intro i j h
  by_cases hi : i = 0
  · subst i
    fin_cases j
    · rfl
    · exact A.1.symm
    · exact A.2.symm
  · fin_cases j
    · rfl
    · exact (P i hi).symm
    · exact (h (pad i hi)).elim

lemma scaleCell (w g f : Col) (v : Fin 5 → K)
    (h : ∀ i j, w i j ≠ 0 → f i j = v i) (i : Fin 5) :
    cell w (g*f) i = cell w g i * v i := by
  have E (j) : w i j * (g*f) i j = w i j * g i j * v i := by
    by_cases hw : w i j = 0
    · simp [hw]
    · simp [h i j hw, mul_assoc]
  simp only [cell, E, add_mul]

lemma multAffine (w g f : Col) (α δ : K)
    (h : ∀ i j, w i j ≠ 0 → f i j = α * u i + δ) :
    m w (g*f) = α * m w (a*g) + δ * m w g := by
  unfold m
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [scaleCell w g f (fun i => α * u i + δ) h i, mul_comm a g,
    scaleCell w g a u (fun _ _ _ => rfl) i]
  ring

/-- The last eleven-row obstruction. The absent twelfth through fifteenth
slots have weight zero. The column bb can be arbitrary subject to its
three specified moments. For the application bb is choose(b,2). -/
theorem obstruction (w b d f bb : Col) (β : K)
    (h0 : ∀ i, w i 0 ≠ 0) (h1 : ∀ i, w i 1 ≠ 0)
    (h2 : w 0 2 ≠ 0) (pad : ∀ i, i ≠ 0 → w i 2 = 0)
    (mass : ∀ i, cell w 1 i = 0) (hb : ∀ i, cell w b i = β) (hβ : β ≠ 0)
    (hf : ∀ i, cell w f i = 0) (hf2 : m w (f*f) = 0)
    (bf : m w (b*f) = 0) (abf : m w (a*(b*f)) = 0)
    (aabf : m w (a*(a*(b*f))) = 0)
    (hbb : m w bb = 2) (habb : m w (a*bb) = 0) (hbbf : m w (bb*f) = 0)
    (hd : m w d = 0) (had : m w (a*d) = 1) (hdf : m w (d*f) = 0)
    (hbdf : m w (b*d*f) = 2) : False := by
  let v : Fin 5 → K := fun i => f i 0
  have he : ∀ i j, w i j ≠ 0 → f i j = v i :=
    onFibres w f h0 h1 h2 pad mass hf hf2
  have E (i) : cell w (b*f) i = β * v i := by rw [scaleCell w b f v he, hb]
  have F (g : Col) (i) : cell w (a*g) i = cell w g i * u i := by
    rw [mul_comm a g, scaleCell w g a u (fun _ _ _ => rfl)]
  have cancel (t : Fin 5 → K) (h : ∑ i, β * t i = 0) : ∑ i, t i = 0 := by
    rw [← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left hβ
  have p : ∑ i, v i = 0 := by
    apply cancel
    simpa only [m, E] using bf
  have q : ∑ i, u i * v i = 0 := by
    apply cancel
    unfold m at abf
    simp only [F, E] at abf
    convert abf using 1
    apply Finset.sum_congr rfl
    intros
    ring
  have r : ∑ i, u i * u i * v i = 0 := by
    apply cancel
    unfold m at aabf
    simp only [F, E] at aabf
    convert aabf using 1
    apply Finset.sum_congr rfl
    intros
    ring
  obtain ⟨α, δ, H⟩ := affine v p q r
  have L (g : Col) := multAffine w g f α δ (fun i j hw => (he i j hw).trans (H i))
  rw [L, had, hd, mul_one, mul_zero, add_zero] at hdf
  rw [L, habb, hbb, mul_zero, zero_add] at hbbf
  have hδ := (mul_eq_zero.mp hbbf).resolve_right (by decide)
  rw [L, hdf, hδ, zero_mul, zero_mul, add_zero] at hbdf
  exact (by decide : (0 : K) ≠ 2) hbdf


/-- Horizontal binomial moments in the fibre coordinate. -/
def M (w g : Col) (j : ℕ) : K := ∑ i, (Nat.choose i.val j : K) * cell w g i

lemma invert (w g : Col) (h0 : M w g 0 = 0) (h1 : M w g 1 = 0)
    (h2 : M w g 2 = 0) (h3 : M w g 3 = 0) :
    ∀ i, cell w g i = M w g 4 := by
  simp [M, Fin.sum_univ_succ, Nat.choose] at h0 h1 h2 h3
  intro i
  fin_cases i <;> simp [M, Fin.sum_univ_succ, Nat.choose]
  all_goals have h5 : (5:K) = 0 := by decide
  · linear_combination h0-h1+h2-h3
  · linear_combination h1-2*h2+3*h3-cell w g 4*h5
  · linear_combination h2-3*h3+cell w g 4*h5
  · linear_combination h3-cell w g 4*h5

lemma Mzero (w g : Col) : M w g 0 = m w g := by simp [M, m]

lemma Mone (w g : Col) : M w g 1 = m w (a*g) := by
  unfold M m
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm a g, scaleCell w g a u (fun _ _ _ => rfl)]
  simp [u, mul_comm]

lemma Mtwo (w g : Col) : m w (a*(a*g)) = 2*M w g 2 + M w g 1 := by
  unfold M m
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have E (q : Col) : cell w (a*q) i = cell w q i * u i := by
    rw [mul_comm a q, scaleCell w q a u (fun _ _ _ => rfl)]
  rw [E, E]
  have e : u i * u i = 2 * (Nat.choose i.val 2 : K) + (Nat.choose i.val 1 : K) := by
    fin_cases i <;> decide
  linear_combination cell w g i * e

def bin2 (f : Col) : Col := fun i j => 3 * f i j * (f i j - 1)

lemma square (w f : Col) : m w (f*f) = 2 * m w (bin2 f) + m w f := by
  unfold m
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e (x : K) : x*x = 2*(3*x*(x-1)) + x := by
    have h5 : (5:K) = 0 := by decide
    linear_combination (x-x*x)*h5
  simp only [cell, Pi.mul_apply, bin2]
  linear_combination w i 0 * e (f i 0) + w i 1 * e (f i 1) + w i 2 * e (f i 2)

/-- The final obstruction directly from binomial moments.
The five fibres are indexed by their quadratic digit. -/
theorem binomial_obstruction (w b d f : Col)
    (h0 : ∀ i, w i 0 ≠ 0) (h1 : ∀ i, w i 1 ≠ 0)
    (h2 : w 0 2 ≠ 0) (pad : ∀ i, i ≠ 0 → w i 2 = 0)
    (mass : ∀ j ≤ 4, M w 1 j = 0)
    (hb : ∀ j ≤ 3, M w b j = 0) (hβ : M w b 4 ≠ 0)
    (hf : ∀ j ≤ 4, M w f j = 0) (hff : m w (bin2 f) = 0)
    (bf : ∀ j ≤ 2, M w (b*f) j = 0)
    (hbb : m w (bin2 b) = 2) (habb : M w (bin2 b) 1 = 0)
    (hbbf : m w (bin2 b*f) = 0)
    (hd : m w d = 0) (had : M w d 1 = 1) (hdf : m w (d*f) = 0)
    (hbdf : m w (b*d*f) = 2) : False := by
  have inv (g : Col) (h : ∀ j ≤ 4, M w g j = 0) (i) : cell w g i = 0 :=
    (invert w g (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))
      (h 3 (by decide)) i).trans (h 4 (by decide))
  have hB := invert w b (hb 0 (by decide)) (hb 1 (by decide))
    (hb 2 (by decide)) (hb 3 (by decide))
  have hs : m w (f*f) = 0 := by
    rw [square, hff, ← Mzero, hf 0 (by decide), mul_zero, zero_add]
  have hs' : m w (a*(a*(b*f))) = 0 := by
    rw [Mtwo, bf 2 (by decide), bf 1 (by decide), mul_zero, zero_add]
  rw [Mone] at habb had
  exact obstruction w b d f (bin2 b) (M w b 4) h0 h1 h2 pad
    (inv 1 mass) hB hβ (inv f hf) hs
    (by rw [← Mzero, bf 0 (by decide)]) (by rw [← Mone, bf 1 (by decide)])
    hs' hbb habb hbbf hd had hdf hbdf

end Burnside.Fiber

end Burnside5
