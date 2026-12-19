-- Burnside5/Directions/Linked.lean
import Burnside5.Directions.Leading
import Burnside5.Directions.PowerDivided

namespace Burnside.Magnus
open SignedLog
variable {d : ℕ}

theorem int_C (f g : W → ℤ) (w : W) :
    C f g w = Divided.conv f g w := by
  induction w generalizing f with
  | nil => simp [C,Divided.conv]
  | cons x w ih => simp only [C,Divided.conv,ih]

def Models (d : ℕ) (g : G) (a : Divided.A) :=
  ∀ w : W, w.length ≤ d → (A d g).cf w = a w

theorem Models.mul {g h : G} {a b : Divided.A}
    (hg : Models d g a) (hh : Models d h b) : Models d (g*h) (Divided.mul a b) := by
  intro w hw
  change (aug (rho d ℤ) (g*h)).cf w = _
  rw [aug_mul,Series.add_cf,Series.add_cf,Series.mul_cf _ _ hw]
  change (A d g).cf w + (A d h).cf w + C (A d g).cf (A d h).cf w = _
  rw [hg w hw, hh w hw, C_congr _ a _ b w (fun t ht => hg t (ht.trans hw))
    (fun t ht => hh t (ht.trans hw)), int_C]
  rfl

theorem Models.pow {g : G} {a : Divided.A}
    (hg : Models d g a) (n : ℕ) : Models d (g^n) (Divided.pow a n) := by
  induction n with
  | zero => intro w _; simp [A,aug,Divided.pow,Divided.empty]
  | succ n ih =>
    rw [pow_succ,Divided.pow]
    exact ih.mul hg

abbrev coeff (d : ℕ) (g : G) := (A d g).cf

theorem reflects (d : ℕ) (g : G) : Models d g (coeff d g) := fun _ _ => rfl

theorem powers (d : ℕ) (l : List G) :
    Models d (FreeBridge.powers l) (Divided.product (l.map (coeff d))) := by
  induction l with
  | nil => intro w _; simp [FreeBridge.powers,A,aug,Divided.product]
  | cons x l ih =>
    rw [List.map_cons,Divided.product,Divided.fifth_pow]
    exact ((reflects d x).pow 5).mul ih

theorem actual_roots (d : ℕ) (l : List G) : Divided.roots (l.map (coeff d)) := by
  intro a ha
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  exact pos x [] (by decide)


theorem power_reweight (lo : 9 ≤ d) (x : G) (k : ℕ) :
    (∀ w : W, w.length ≤ 4 → 5 ∣ Divided.log4 (coeff d (x^k)) w -
      (k:ℤ)*Divided.log4 (coeff d x) w) ∧
    5 ∣ Divided.charge (Divided.fifth (coeff d (x^k))) -
      (k:ℤ)*Divided.charge (Divided.fifth (coeff d x)) := by
  refine Divided.power_scaling _ _ (pos x [] (by decide)) (pos (x^k) [] (by decide)) k ?_
  intro w hw
  rw [Divided.repeats, Divided.fifth_pow, ← (reflects d x).pow (5*k) w (hw.trans lo),
    ← (reflects d (x^k)).pow 5 w (hw.trans lo), ← pow_mul, Nat.mul_comm k 5]

theorem divided_equations (lo : 9 ≤ d) (hi : d ≤ 14) (l : List G) (h : rel d l) :
    (∀ w : W, w.length ≤ 4 →
       5 ∣ (l.map (fun x => Divided.log4 (coeff d x) w)).sum) ∧
    (l.map (fun x => Divided.charge (Divided.fifth (coeff d x)))).sum % 5 = 1 := by
  have E : ∀ w : W, w.length ≤ 9 →
      Divided.product (l.map (coeff d)) w = coeff d FreeBridge.target w := by
    intro w hw
    rw [← powers d l w (hw.trans lo)]
    simp only [coeff,A,aug,integral (K := ℤ) hi l h]
  constructor
  · intro w hw
    have t := Divided.divided_zero _ (actual_roots d l) w hw
      ((E w (by omega)).trans ((target_jet lo hi).vanish w (by omega)))
    simpa only [List.map_map,Function.comp_def] using t
  · have t := Divided.charge_target _ (actual_roots d l) _ E (by
      unfold coeff
      rw [charge_actual lo hi]
      decide)
    simpa only [List.map_map,Function.comp_def] using t

end Burnside.Magnus
#print axioms Burnside.Magnus.power_reweight
#print axioms Burnside.Magnus.divided_equations
