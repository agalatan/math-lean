-- Burnside5/Core/MagnusPath.lean
import Burnside5.Core.LogCriterion
import Mathlib.Data.Matrix.Mul
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.ZMod.Basic

namespace Burnside5

/-!
For a word w of length n ≤ 14, represent each letter by 1 plus the
superdiagonal supported on its positions. The top right entry selects
the Magnus coefficient of w. This works over the field of five elements.
-/
namespace Burnside.TruncLog.Path

abbrev K := ZMod 5
abbrev A (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) K

variable {α : Type*} [DecidableEq α] {n : ℕ}

def band (n d : ℕ) : AddSubgroup (A n) where
  carrier := {a | ∀ i j : Fin (n+1), j.val < i.val + d → a i j = 0}
  add_mem' := by
    intro a b ha hb i j h
    rw [Matrix.add_apply, ha i j h, hb i j h, add_zero]
  zero_mem' := by intro i j _; rfl
  neg_mem' := by
    intro a ha i j h
    rw [Matrix.neg_apply, ha i j h, neg_zero]

theorem band_anti (n : ℕ) : Antitone (band n) := by
  intro i j hij a ha k l h
  exact ha k l (by omega)

theorem band_mul {i j : ℕ} {a b : A n} (ha : a ∈ band n i) (hb : b ∈ band n j) :
    a*b ∈ band n (i+j) := by
  intro k l h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro m _
  by_cases hm : m.val < k.val + i
  · rw [ha k m hm, zero_mul]
  · rw [hb m l (by omega), mul_zero]

theorem band_cut {i : ℕ} {a : A n} (hi : n < i) (ha : a ∈ band n i) : a = 0 := by
  ext k l
  exact ha k l (by omega)

theorem band_char (a : A n) : (5:ℕ) • a = 0 := by
  ext i j
  rw [Matrix.smul_apply, Matrix.zero_apply]
  exact (by decide : ∀ t : ZMod 5, (5:ℕ) • t = 0) _

theorem band_pow {a : A n} (ha : a ∈ band n 1) (k : ℕ) : a^k ∈ band n k := by
  induction k with
  | zero =>
    rw [pow_zero]
    intro i j h
    exact Matrix.one_apply_ne (by intro he; subst j; omega)
  | succ k ih =>
    rw [pow_succ]
    exact band_mul ih ha

theorem unip_mul {a b : A n} (ha : a-1 ∈ band n 1) (hb : b-1 ∈ band n 1) :
    a*b-1 ∈ band n 1 := by
  rw [show a*b-1 = (a-1) + (b-1) + (a-1)*(b-1) by noncomm_ring]
  exact (band n 1).add_mem ((band n 1).add_mem ha hb)
    (band_anti n (by decide : 1 ≤ 1+1) (band_mul ha hb))

theorem unip_pow {a : A n} (ha : a-1 ∈ band n 1) (k : ℕ) : a^k - 1 ∈ band n 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact unip_mul ih ha

theorem fifth_shift (a : A n) : (1+a)^5 = 1 + a^5 := by
  calc
    _ = 1 + a^5 + (5:ℕ) • (a + (2:ℕ) • a^2 + (2:ℕ) • a^3 + a^4) := by noncomm_ring
    _ = _ := by rw [band_char, add_zero]

theorem period (hn : n ≤ 14) {a : A n} (ha : a ∈ band n 1) : (1+a)^25 = 1 := by
  rw [show 25 = 5*5 from rfl, pow_mul, fifth_shift, fifth_shift, ← pow_mul,
    band_cut (by omega : n < 5*5) (band_pow ha _), add_zero]

/-- Matrix of one noncommuting variable, with no constant term. -/
def shift (w : Fin n → α) (c : α) : A n :=
  Matrix.of fun i j =>
    if h : i.val < n then
      if j.val = i.val+1 ∧ w ⟨i.val,h⟩ = c then 1 else 0
    else 0

theorem shift_mem (w : Fin n → α) (c : α) : shift w c ∈ band n 1 := by
  intro i j h
  rw [shift, Matrix.of_apply]
  split
  · split
    · omega
    · rfl
  · rfl

/-- The inverse can be written as the 24th power. -/
def generator (w : Fin n → α) (hn : n ≤ 14) (c : α) : (A n)ˣ where
  val := 1 + shift w c
  inv := (1 + shift w c)^24
  val_inv := by rw [← pow_succ']; exact period hn (shift_mem w c)
  inv_val := by rw [← pow_succ]; exact period hn (shift_mem w c)

def eval (w : Fin n → α) (hn : n ≤ 14) : FreeGroup α →* A n :=
  (Units.coeHom _).comp (FreeGroup.lift (generator w hn))

theorem eval_letter (w : Fin n → α) (hn : n ≤ 14) (c : α) :
    eval w hn (FreeGroup.of c) = 1 + shift w c := by
  rw [eval, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
  rfl

theorem eval_inverse (w : Fin n → α) (hn : n ≤ 14) (c : α) :
    eval w hn (FreeGroup.of c)⁻¹ = (1 + shift w c)^24 := by
  rw [eval, MonoidHom.comp_apply, map_inv, FreeGroup.lift_apply_of]
  rfl

theorem eval_mem (w : Fin n → α) (hn : n ≤ 14) (g : FreeGroup α) :
    eval w hn g - 1 ∈ band n 1 := by
  induction g using FreeGroup.induction_on with
  | one => simp
  | of c => rw [eval_letter, add_sub_cancel_left]; exact shift_mem w c
  | inv_of c ih => rw [eval_inverse]; rw [eval_letter] at ih; exact unip_pow ih _
  | mul g h hg hh => rw [map_mul]; exact unip_mul hg hh

def model (w : Fin n → α) (hn : n ≤ 14) : Model (FreeGroup α) (A n) where
  ρ := eval w hn
  D := band n
  down := band_anti n
  mul := band_mul
  cutoff := band_cut (by omega)
  char := band_char
  aug := eval_mem w hn

theorem shift_zero (w : Fin n → α) (c : α) (M : A n) (i : Fin (n+1)) :
    (M * shift w c) i 0 = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [show shift w c j 0 = 0 from shift_mem w c j 0 (by simp), mul_zero]

theorem shift_step (w : Fin n → α) (c : α) (M : A n) (i : Fin (n+1)) (j : Fin n) :
    (M * shift w c) i j.succ = if w j = c then M i j.castSucc else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j.castSucc (Finset.mem_univ _)]
  · simp [shift, j.isLt]
  · intro l _ hl
    have hu : j.val ≠ l.val := by
      intro he
      apply hl
      exact Fin.ext he.symm
    simp [shift, hu]

/-- Evaluate a monomial in the noncommuting augmentation variables. -/
def monomial (w : Fin n → α) (l : List α) : A n := (l.map (shift w)).prod

theorem prefix_entry (w : Fin n → α) (l : List α) (j : Fin (n+1)) :
    monomial w l 0 j = if (List.ofFn w).take j.val = l then 1 else 0 := by
  induction l using List.reverseRec generalizing j with
  | nil =>
    rw [monomial, List.map_nil, List.prod_nil, Matrix.one_apply]
    have he : (0 : Fin (n+1)) = j ↔ (List.ofFn w).take j.val = [] := by
      constructor
      · intro h
        rw [← h]
        rfl
      · intro h
        have hlen := congrArg List.length h
        simp only [List.length_take, List.length_ofFn, List.length_nil] at hlen
        apply Fin.ext
        simp
        omega
    simp only [he]
  | append_singleton l c ih =>
    rw [show monomial w (l++[c]) = monomial w l * shift w c by simp [monomial]]
    cases j using Fin.cases with
    | zero => simp [shift_zero]
    | succ k =>
      have hk : k.val < (List.ofFn w).length := by simp
      rw [shift_step, ih, Fin.val_succ, Fin.val_castSucc,
        List.take_succ_eq_append_getElem hk, List.getElem_ofFn]
      simp only [List.append_singleton_inj]
      split_ifs <;> simp_all

theorem extract (w : Fin n → α) (l : List α) :
    monomial w l 0 (Fin.last n) = if List.ofFn w = l then 1 else 0 := by
  have hw : (List.ofFn w).take n = List.ofFn w := by
    simpa only [List.length_ofFn] using List.take_length (l := List.ofFn w)
  rw [prefix_entry, Fin.val_last, hw]

/-- The order-n Magnus coefficient equation for the short word. -/
theorem shortCoefficient (w : Fin n → α) (hn : n ≤ 14)
    {l : List (FreeGroup α)} {x y : FreeGroup α}
    (he : fifths l * (Short.word x y)⁻¹ ∈ (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries n) :
    (model w hn).sumLog (adjusted l) 0 (Fin.last n) =
    (eval w hn (Short.word x y) - 1) 0 (Fin.last n) := by
  rw [(model w hn).shortCriterion (fun _ h => band_cut (Nat.lt_succ_self n) h) he]
  rfl

end Burnside.TruncLog.Path

end Burnside5
