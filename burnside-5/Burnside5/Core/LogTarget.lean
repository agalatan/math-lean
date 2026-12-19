-- Burnside5/Core/LogTarget.lean
import Burnside5.Core.LogWeights
import Burnside5.Core.Depth

namespace Burnside5

/-! Locating the 50-letter word in the lower central series by an explicit coefficient. -/
namespace Burnside.TruncLog
set_option maxHeartbeats 150000

section Leading
variable {G R : Type*} [Group G] [Ring R] (m : Model G R)

theorem Model.commLeading {i j : ℕ} {a b : G} (ha : m.p a ∈ m.D i) (hb : m.p b ∈ m.D j) :
    m.p (cm a b) - br (m.p a) (m.p b) ∈ m.D (i+j+1) := by
  have h : m.ρ (b*a) * m.p (cm a b) = br (m.p a) (m.p b) := by
    have hc : b*a*cm a b = a*b := by unfold cm cj; group
    unfold p br
    rw [mul_sub, ← map_mul, hc, map_mul, map_mul]
    noncomm_ring
  have hx := m.mul (m.aug (b*a)) (m.comm_order ha hb)
  rw [Nat.add_comm, sub_mul, one_mul, h] at hx
  simpa only [neg_sub] using (m.D _).neg_mem hx

theorem engelDepth (x y : G) (d : ℕ) : Depth.At d (Engel.seq y x d) := by
  induction d with
  | zero => exact Depth.at_zero y
  | succ d ih =>
    exact Depth.cm_mem (i := d) (j := 0) (a := Engel.seq y x d) (b := x) ih (Depth.at_zero x)

theorem wordDepth (x y : G) : Short.word x y ∈ (⊤ : Subgroup G).lowerCentralSeries 8 := by
  have hx : cm (Engel.seq y x 3) (Engel.seq y x 4) ∈
      (⊤ : Subgroup G).lowerCentralSeries 8 :=
    Depth.cm_mem (i := 3) (j := 4) (a := Engel.seq y x 3) (b := Engel.seq y x 4)
      (engelDepth x y 3) (engelDepth x y 4)
  rw [Short.expansion] at hx
  have ht := Subgroup.Normal.conj_mem _ hx (x^3)
  rw [show (x^3) * cj (Short.word x y) (x^3) * (x^3)⁻¹ = Short.word x y by unfold cj; group] at ht
  exact ht

end Leading

namespace Path
variable {n : ℕ}

def entry (a : A n) (i j : ℕ) : K :=
  if h : i ≤ n ∧ j ≤ n then a ⟨i,by omega⟩ ⟨j,by omega⟩ else 0

theorem leadingMul {a b : A n} {d e : ℕ} (ha : a ∈ band n d) (hb : b ∈ band n e)
    (i j : ℕ) (hj : j = i+d+e) (hn : j ≤ n) :
    entry (a*b) i j = entry a i (i+d) * entry b (i+d) j := by
  unfold entry
  rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left (by omega), Matrix.mul_apply]
  apply Finset.sum_eq_single_of_mem (⟨i+d,by omega⟩ : Fin (n+1)) (Finset.mem_univ _)
  intro k _ h
  by_cases hk : k.val < i+d
  · rw [ha _ k hk, zero_mul]
  · have hh : k.val ≠ i+d := by intro he; exact h (Fin.ext he)
    rw [hb k _ (by dsimp; omega), mul_zero]

variable (w : ℕ → Bool) (hn : n ≤ 14)

def pathModel := model (fun j : Fin n => w j.val) hn

def term (g : FreeGroup Bool) (i j : ℕ) := entry ((pathModel w hn).p g) i j

theorem leadingBracket {g h : FreeGroup Bool} {d e : ℕ}
    (hg : (pathModel w hn).p g ∈ band n d) (hh : (pathModel w hn).p h ∈ band n e)
    (i j : ℕ) (hj : j = i+d+e) (hlt : j ≤ n) :
    term w hn (cm g h) i j =
      term w hn g i (i+d) * term w hn h (i+d) j -
      term w hn h i (i+e) * term w hn g (i+e) j := by
  let m := pathModel w hn
  have hu : m.p (cm g h) - br (m.p g) (m.p h) ∈ band n (d+e+1) :=
    m.commLeading (i := d) (j := e) hg hh
  have hv := hu ⟨i,by omega⟩ ⟨j,by omega⟩ (by dsimp; omega)
  rw [Matrix.sub_apply, sub_eq_zero, br, Matrix.sub_apply] at hv
  unfold term
  rw [← leadingMul hg hh i j hj hlt, ← leadingMul hh hg i j (by omega) hlt]
  unfold entry
  rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
  exact hv

def X : FreeGroup Bool := FreeGroup.of false
def Y : FreeGroup Bool := FreeGroup.of true

theorem letterTerm (a : Bool) (i : ℕ) (h : i+1 ≤ n) :
    term w hn (FreeGroup.of a) i (i+1) = if w i = a then 1 else 0 := by
  unfold term pathModel entry
  rw [p_letter, dite_eq_left (by omega), shift, Matrix.of_apply, dite_eq_left (by dsimp; omega)]
  simp

/-- Recursion for the leading Engel coefficient along a segment of w. -/
def eng (w : ℕ → Bool) : ℕ → ℕ → K
  | 0, i => if w i = true then 1 else 0
  | d+1, i => eng w d i * (if w (i+(d+1)) = false then 1 else 0) -
      (if w i = false then 1 else 0) * eng w d (i+1)

theorem engelTerm (d i : ℕ) (h : i+(d+1) ≤ n) :
    term w hn (Engel.seq Y X d) i (i+(d+1)) = eng w d i := by
  induction d generalizing i with
  | zero => exact letterTerm w hn true i h
  | succ d ih =>
    rw [Engel.seq, leadingBracket w hn (d := d+1) (e := 1)
      ((pathModel w hn).engel_order X Y d) ((pathModel w hn).aug X) _ _ (by omega) h]
    rw [ih i (by omega)]
    have hx : term w hn (Engel.seq Y X d) (i+1) (i+(d+1+1)) = eng w d (i+1) := by
      rw [show i+(d+1+1) = i+1+(d+1) by omega]
      exact ih (i+1) (by omega)
    rw [hx, eng, X, letterTerm w hn false i (by omega)]
    rw [show i+(d+1+1) = (i+(d+1))+1 by omega, letterTerm w hn false _ (by omega)]

theorem targetTerm (w : ℕ → Bool) :
    term w (by decide : 9 ≤ 14) (Short.word X Y) 0 9 =
    eng w 3 0 * eng w 4 4 - eng w 4 0 * eng w 3 5 := by
  let m := pathModel w (by decide : 9 ≤ 14)
  have hc : m.p (cj (Short.word X Y) (X^3)) - m.p (Short.word X Y) ∈ band 9 10 :=
    m.action_order (i := 9) (j := 1) (m.word_order X Y) (m.aug _)
  rw [← Short.expansion] at hc
  have he := sub_eq_zero.mp (band_cut (by decide : 9 < 10) hc)
  have hu : term w (by decide : 9 ≤ 14) (Short.word X Y) 0 9 =
      term w (by decide : 9 ≤ 14) (cm (Engel.seq Y X 3) (Engel.seq Y X 4)) 0 9 :=
    congrArg (fun a => entry a 0 9) he.symm
  rw [hu, leadingBracket w _ (d := 4) (e := 5) (m.engel_order X Y 3) (m.engel_order X Y 4)
    0 9 rfl (by decide)]
  exact congrArg₂ (· - ·)
    (congrArg₂ (· * ·) (engelTerm w _ 3 0 (by decide)) (engelTerm w _ 4 4 (by decide)))
    (congrArg₂ (· * ·) (engelTerm w _ 4 0 (by decide)) (engelTerm w _ 3 5 (by decide)))

/-- The selected word is X^3 Y Y X^4. -/
def keyWord (i : ℕ) := decide (i = 3 ∨ i = 4)

theorem coefficient :
    term keyWord (by decide : 9 ≤ 14) (Short.word X Y) 0 9 = 4 := by
  rw [targetTerm]
  decide

theorem exactDepth :
    Short.word X Y ∈ (⊤ : Subgroup (FreeGroup Bool)).lowerCentralSeries 8 ∧
    Short.word X Y ∉ (⊤ : Subgroup (FreeGroup Bool)).lowerCentralSeries 9 := by
  refine ⟨wordDepth X Y, ?_⟩
  intro h
  let m := pathModel keyWord (by decide : 9 ≤ 14)
  have hh : m.p (Short.word X Y) ∈ band 9 10 := m.lower 9 h
  have ht := coefficient
  change entry (m.p (Short.word X Y)) 0 9 = 4 at ht
  rw [band_cut (by decide : 9 < 10) hh] at ht
  exact (by decide : (0:ZMod 5) ≠ 4) ht

end Path
end Burnside.TruncLog

end Burnside5
