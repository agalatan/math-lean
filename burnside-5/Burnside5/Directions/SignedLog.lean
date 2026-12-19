-- Burnside5/Directions/SignedLog.lean
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Group.Hom.Basic

namespace Burnside.SignedLog
variable {R : Type*} [Ring R] {G : Type*} [Group G]

structure Filtration (R : Type*) [Ring R] where
  mem : ℕ → R → Prop
  zero : ∀ n, mem n 0
  mono : ∀ {i j a}, i ≤ j → mem j a → mem i a
  add : ∀ {i a b}, mem i a → mem i b → mem i (a+b)
  sub : ∀ {i a b}, mem i a → mem i b → mem i (a-b)
  mul : ∀ {i j a b}, mem i a → mem j b → mem (i+j) (a*b)
  trunc : ∀ {a}, mem 15 a → a = 0

def aug (ρ : G →* R) (x : G) : R := ρ x - 1
def log2 (a : R) : R := a + a*a + a*a
def ell (ρ : G →* R) (x : G) : R := log2 ((aug ρ x)^5)
def triple (a : R) := a + a + a

def fifths : List G → G
  | [] => 1
  | g :: gs => g^5 * fifths gs

def adjusted : List G → List G
  | [] => []
  | g :: gs => let h := (fifths gs)^3
               h⁻¹ * g * h :: adjusted gs

theorem aug_mul (ρ : G →* R) (x y : G) :
    aug ρ (x*y) = aug ρ x + aug ρ y + aug ρ x * aug ρ y := by
  simp only [aug, map_mul]
  noncomm_ring

theorem aug_conj (ρ : G →* R) (x y : G) :
    ρ y * log2 (aug ρ (y⁻¹*x*y)) = log2 (aug ρ x) * ρ y := by
  have h : ρ y * aug ρ (y⁻¹*x*y) = aug ρ x * ρ y := by
    simp only [aug,mul_sub,sub_mul,mul_one,one_mul,← map_mul,← mul_assoc, mul_inv_cancel]
  simp only [log2, mul_add, add_mul, ← mul_assoc, h]
  rw [mul_assoc, h, ← mul_assoc]

theorem cube (F : Filtration R) {a b c : R}
    (ha : F.mem 5 a) (hb : F.mem 5 b) (hc : F.mem 5 c) : a*b*c=0 :=
  F.trunc (F.mul (F.mul ha hb) hc)

theorem amp (F : Filtration R) (ρ : G →* R) {x y : G}
    (ha : F.mem 5 (aug ρ x)) (hb : F.mem 5 (aug ρ y)) :
    log2 (aug ρ ((y^3)⁻¹*x*y^3)) =
      log2 (aug ρ x) + triple (aug ρ x * aug ρ y) - triple (aug ρ y * aug ρ x) := by
  have z : ρ (y^3) = 1 + triple (aug ρ y) + triple (aug ρ y * aug ρ y) := by
    have e : ρ y = 1 + aug ρ y := by unfold aug; abel
    rw [map_pow, e]
    simp only [triple, pow_succ, pow_zero, one_mul, mul_one, add_mul, mul_add,
      cube F hb hb hb]
    abel
  have inj : Function.Injective (fun t : R => ρ (y^3) * t) := by
    intro u v e
    have f := congrArg (fun t => ρ ((y^3)⁻¹) * t) e
    simpa only [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] using f
  apply inj
  dsimp only
  rw [aug_conj,z]
  simp only [log2, triple, add_mul, mul_add, mul_sub, ← mul_assoc,
    cube F ha ha hb, cube F hb ha ha, cube F ha hb hb, cube F hb hb ha,
    cube F hb ha hb, cube F hb hb hb, zero_mul, one_mul, mul_one]
  abel

variable [CharP R 5]
theorem char_five (a : R) : a+a+a+a+a=0 := by
  have h := congrArg (fun r : R => r * a) (CharP.cast_eq_zero R 5)
  simpa only [Nat.cast_ofNat, zero_mul, show (5:R) = 1+1+1+1+1 by norm_num,
    add_mul,one_mul] using h

theorem aug_fifth (ρ : G →* R) (g : G) : aug ρ (g^5) = (aug ρ g)^5 := by
  let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have e : ρ g = aug ρ g + 1 := by unfold aug; abel
  change ρ (g^5) - 1 = _
  rw [map_pow,e,add_pow_char_of_commute 5 (Commute.one_right _),one_pow,add_sub_cancel_right]

theorem log_step (F : Filtration R) (ρ : G →* R) {x y : G}
    (ha : F.mem 5 (aug ρ x)) (hb : F.mem 5 (aug ρ y)) :
    log2 (aug ρ (x*y)) =
      log2 (aug ρ ((y^3)⁻¹*x*y^3)) + log2 (aug ρ y) := by
  rw [amp F ρ ha hb, aug_mul]
  simp only [log2, triple, add_mul, mul_add, ← mul_assoc,
    cube F ha hb ha, cube F ha hb hb, cube F ha ha hb, cube F hb ha hb, zero_mul]
  have h := char_five (aug ρ y * aug ρ x)
  apply sub_eq_zero.mp
  refine Eq.trans ?_ h
  abel

theorem fifth_high (F : Filtration R) (ρ : G →* R) (h : ∀ g, F.mem 1 (aug ρ g))
    (g : G) : F.mem 5 (aug ρ (g^5)) := by
  rw [aug_fifth]
  have z := h g
  simpa only [pow_succ, pow_zero, one_mul] using
    F.mul (F.mul (F.mul (F.mul z z) z) z) z

theorem suffix_high (F : Filtration R) (ρ : G →* R) (h : ∀ g, F.mem 1 (aug ρ g))
    (l : List G) : F.mem 5 (aug ρ (fifths l)) := by
  induction l with
  | nil => simpa [fifths, aug] using F.zero 5
  | cons g gs ih =>
    rw [fifths, aug_mul]
    have hg := fifth_high F ρ h g
    exact F.add (F.add hg ih) (F.mono (by decide : 5 ≤ 5+5) (F.mul hg ih))

theorem conj_power (x y : G) (k : ℕ) : y⁻¹*x^k*y = (y⁻¹*x*y)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,← ih]
    simp only [mul_assoc, mul_inv_cancel_left]

def total (ρ : G →* R) : List G → R
  | [] => 0
  | g :: gs => ell ρ g + total ρ gs

/-- Suffix conjugation absorbs all ordered cross terms in a product of fifths. -/
theorem signed_sum (F : Filtration R) (ρ : G →* R) (h : ∀ g, F.mem 1 (aug ρ g))
    (l : List G) : log2 (aug ρ (fifths l)) = total ρ (adjusted l) := by
  induction l with
  | nil => simp [fifths,aug,log2,adjusted,total]
  | cons g gs ih =>
    rw [fifths, log_step F ρ (fifth_high F ρ h g) (suffix_high F ρ h gs),
      conj_power, aug_fifth, ih]
    rfl

theorem target_sum (F : Filtration R) (ρ : G →* R) (h : ∀ g, F.mem 1 (aug ρ g))
    {l : List G} {z : G} (hz : F.mem 9 (aug ρ z)) (e : ρ z = ρ (fifths l)) :
    aug ρ z = total ρ (adjusted l) := by
  rw [← signed_sum F ρ h l]
  have d : aug ρ (fifths l) = aug ρ z := congrArg (· - (1:R)) e.symm
  have sq := F.trunc (F.mono (by decide : 15 ≤ 9+9) (F.mul hz hz))
  rw [d, log2, sq, add_zero, add_zero]

omit [CharP R 5] in
theorem power_high (F : Filtration R) (ρ : G →* R) {x : G}
    (hx : F.mem 5 (aug ρ x)) (k : ℕ) : F.mem 5 (aug ρ (x^k)) := by
  induction k with
  | zero => simpa [aug] using F.zero 5
  | succ k ih =>
    rw [pow_succ, aug_mul]
    exact F.add (F.add ih hx) (F.mono (by decide : 5 ≤ 5+5) (F.mul ih hx))

/-- Multipliers in the normalization act by ordinary repeated addition. -/
theorem ell_power (F : Filtration R) (ρ : G →* R) (h : ∀ g, F.mem 1 (aug ρ g))
    (x : G) (k : ℕ) : ell ρ (x^k) = k • ell ρ x := by
  have t := fifth_high F ρ h x
  have step (i : ℕ) : log2 (aug ρ ((x^5)^i)) = i • log2 (aug ρ (x^5)) := by
    induction i with
    | zero => simp [aug,log2]
    | succ i ih =>
      have c : ((x^5)^3)⁻¹*(x^5)^i*(x^5)^3 = (x^5)^i := by
        rw [mul_assoc, ← pow_add, Nat.add_comm, pow_add, inv_mul_cancel_left]
      rw [pow_succ,log_step F ρ (power_high F ρ t i) t,c,ih,add_smul,one_smul]
  unfold ell
  rw [← aug_fifth, ← aug_fifth, ← pow_mul, Nat.mul_comm k 5, pow_mul]
  exact step k

/-- None of the coordinates through degree five changes in this conjugation. -/
theorem unchanged (F : Filtration R) (ρ : G →* R) (h : ∀ g, F.mem 1 (aug ρ g))
    (x : G) (l : List G) :
    let y := (fifths l)^3
    F.mem 6 (ρ (y⁻¹*x*y) - ρ x) := by
  let y := (fifths l)^3
  have hy := power_high F ρ (suffix_high F ρ h l) 3
  have c : F.mem 6 (aug ρ x * aug ρ y - aug ρ y * aug ρ x) :=
    F.sub (F.mul (h x) hy) (F.mul hy (h x))
  have a : aug ρ x * aug ρ y - aug ρ y * aug ρ x = ρ x * ρ y - ρ y * ρ x := by
    unfold aug
    noncomm_ring
  rw [a] at c
  have z := F.add (F.mono (by decide : 6 ≤ 1+6) (F.mul (h y⁻¹) c)) c
  rw [aug,sub_mul,one_mul,sub_add_cancel,mul_sub,←mul_assoc,←mul_assoc,
      ←map_mul,←map_mul,←map_mul,inv_mul_cancel,map_one,one_mul] at z
  exact z

end Burnside.SignedLog
#print axioms Burnside.SignedLog.target_sum
#print axioms Burnside.SignedLog.ell_power
#print axioms Burnside.SignedLog.unchanged
