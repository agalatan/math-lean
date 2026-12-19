-- Burnside5/Core/TruncLog.lean
import Burnside5.Core.Base
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Burnside5

/-!
The degree-14 product-to-sum identity.  D i means filtration order at least i.
Only the augmentation of a product of fifth powers needs order five.
The group elements need not commute, even modulo filtration order fourteen.
-/
namespace Burnside.TruncLog

variable {G R : Type*} [Group G] [Ring R]

/-- A filtered representation in characteristic five, truncated before order 15. -/
structure Model (G R : Type*) [Group G] [Ring R] where
  ρ : G →* R
  D : ℕ → AddSubgroup R
  down : Antitone D
  mul : ∀ {i j : ℕ} {a b : R}, a ∈ D i → b ∈ D j → a*b ∈ D (i+j)
  cutoff : ∀ {a : R}, a ∈ D 15 → a = 0
  char : ∀ a : R, (5:ℕ) • a = 0
  aug : ∀ g : G, ρ g - 1 ∈ D 1

/-- The bracket in the associative algebra. -/
def br (a b : R) := a*b - b*a

theorem br_sum (a b c : R) : br a (b+c) = br a b + br a c := by
  unfold br
  noncomm_ring

theorem br_three (a b : R) : br a ((3:ℕ) • b) = (3:ℕ) • br a b := by
  simp only [br, succ_nsmul, zero_nsmul]
  noncomm_ring

namespace Model
variable (m : Model G R)

def p (g : G) := m.ρ g - 1
def log (g : G) := m.p g - (3:ℕ) • (m.p g * m.p g)
def deep (g : G) := m.p g ∈ m.D 5

theorem kill {i j : ℕ} {x y : R} (hx : x ∈ m.D i) (hy : y ∈ m.D j)
    (h : 15 ≤ i+j) : x*y = 0 :=
  m.cutoff (m.down h (m.mul hx hy))

theorem rep_mem (g : G) (x : R) {i : ℕ} (h : x ∈ m.D i) :
    m.ρ g * x ∈ m.D i := by
  have h' := m.down (show i ≤ 1+i by omega) (m.mul (m.aug g) h)
  simpa only [sub_mul, one_mul, sub_add_cancel] using (m.D i).add_mem h' h

theorem rep_cancel (g : G) (x : R) : m.ρ g⁻¹ * (m.ρ g * x) = x := by
  rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

@[simp] theorem p_one : m.p 1 = 0 := by simp [p]

theorem p_mul (g h : G) :
    m.p (g*h) = m.p g + m.p h + m.p g * m.p h := by
  simp only [p, map_mul]
  noncomm_ring

theorem p_fifth (g : G) : m.p (g^5) = (m.p g)^5 := by
  have hu : m.ρ g = 1 + m.p g := by unfold p; abel
  calc
    m.p (g^5) = (1 + m.p g)^5 - 1 := by rw [p, map_pow, hu]
    _ = (m.p g)^5 + (5:ℕ) •
      (m.p g + (2:ℕ) • (m.p g)^2 + (2:ℕ) • (m.p g)^3 + (m.p g)^4) := by
      noncomm_ring
    _ = _ := by rw [m.char, add_zero]

theorem fifth (g : G) : m.deep (g^5) := by
  unfold deep
  rw [m.p_fifth, pow_succ, pow_succ, pow_succ, pow_two]
  exact m.mul (m.mul (m.mul (m.mul (m.aug g) (m.aug g)) (m.aug g)) (m.aug g)) (m.aug g)

theorem one : m.deep 1 := by simp [deep]

theorem product {g h : G} (hg : m.deep g) (hh : m.deep h) : m.deep (g*h) := by
  unfold deep
  rw [m.p_mul]
  exact (m.D 5).add_mem ((m.D 5).add_mem hg hh) (m.down (by decide : 5 ≤ 5+5) (m.mul hg hh))

theorem power {g : G} (hg : m.deep g) (n : ℕ) : m.deep (g^n) := by
  induction n with
  | zero => rw [pow_zero]; exact m.one
  | succ n ih => rw [pow_succ]; exact m.product ih hg

theorem inv {g : G} (hg : m.deep g) : m.deep g⁻¹ := by
  have h : m.ρ g⁻¹ * m.p g = -m.p g⁻¹ := by
    unfold p
    rw [mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one, neg_sub]
  have hx := m.rep_mem g⁻¹ _ hg
  rw [h] at hx
  exact (m.D 5).neg_mem_iff.mp hx

theorem br_mem {i j : ℕ} {a b : R} (ha : a ∈ m.D i) (hb : b ∈ m.D j) :
    br a b ∈ m.D (i+j) := by
  have ht := m.mul hb ha
  rw [Nat.add_comm] at ht
  exact (m.D _).sub_mem (m.mul ha hb) ht

/-- Right conjugation changes g only from the sum of the two orders on. -/
theorem action (g h : G) :
    m.ρ h * (m.p (cj g h) - m.p g) = br (m.p g) (m.p h) := by
  have hv : h * cj g h = g*h := by unfold cj; group
  unfold p br
  rw [mul_sub, mul_sub, ← map_mul, hv, map_mul]
  noncomm_ring

theorem action_order {g h : G} {i j : ℕ} (hg : m.p g ∈ m.D i) (hh : m.p h ∈ m.D j) :
    m.p (cj g h) - m.p g ∈ m.D (i+j) := by
  have hx := m.rep_mem h⁻¹ _ (m.br_mem hg hh)
  rw [← m.action, m.rep_cancel] at hx
  exact hx

theorem comm_order {g h : G} {i j : ℕ} (hg : m.p g ∈ m.D i) (hh : m.p h ∈ m.D j) :
    m.p (cm g h) ∈ m.D (i+j) := by
  have hx := m.rep_mem g⁻¹ _ (m.action_order hg hh)
  simp only [p, sub_sub_sub_cancel_right, mul_sub, ← map_mul, inv_mul_cancel, map_one] at hx
  exact hx

theorem perturb {a b : R} (ha : a ∈ m.D 5) (hb : b-a ∈ m.D 10) : b ∈ m.D 5 := by
  simpa only [sub_add_cancel] using (m.D 5).add_mem (m.down (by decide : 5 ≤ 10) hb) ha

theorem stable_mul {a b c d : R} (ha : a ∈ m.D 5) (hb : b ∈ m.D 5)
    (hc : c-a ∈ m.D 10) (hd : d-b ∈ m.D 10) : c*d = a*b := by
  have hx := m.kill hc (m.perturb hb hd) (by decide)
  have hy := m.kill ha hd (by decide)
  rw [sub_mul, sub_eq_zero] at hx
  rw [mul_sub, sub_eq_zero] at hy
  exact hx.trans hy

theorem log_offset {g : G} (hg : m.deep g) : m.log g - m.p g ∈ m.D 10 := by
  rw [log, sub_right_comm, sub_self, zero_sub]
  exact (m.D 10).neg_mem ((m.D 10).nsmul_mem (m.mul hg hg) _)

theorem log_mem {g : G} (hg : m.deep g) : m.log g ∈ m.D 5 :=
  m.perturb hg (m.log_offset hg)

theorem br_log {g h : G} (hg : m.deep g) (hh : m.deep h) :
    br (m.log g) (m.log h) = br (m.p g) (m.p h) := by
  unfold br
  rw [m.stable_mul hg hh (m.log_offset hg) (m.log_offset hh),
    m.stable_mul hh hg (m.log_offset hh) (m.log_offset hg)]

@[simp] theorem log_one : m.log 1 = 0 := by simp [log]

/-- Class-two Baker-Campbell-Hausdorff identity for augmentations of filtration order at least five. -/
theorem log_mul {g h : G} (hg : m.deep g) (hh : m.deep h) :
    m.log (g*h) = m.log g + m.log h + (3:ℕ) • br (m.log g) (m.log h) := by
  have ho : m.p (g*h) - (m.p g + m.p h) ∈ m.D 10 := by
    rw [m.p_mul, add_sub_cancel_left]
    exact m.mul hg hh
  have hs := (m.D 5).add_mem hg hh
  rw [m.br_log hg hh, log, m.stable_mul hs hs ho ho, m.p_mul]
  unfold br log
  simp only [add_mul, mul_add]
  calc
    _ = m.p g - (3:ℕ) • (m.p g * m.p g) + (m.p h - (3:ℕ) • (m.p h * m.p h)) +
      (3:ℕ) • (m.p g * m.p h - m.p h * m.p g) - (5:ℕ) • (m.p g * m.p h) := by abel
    _ = _ := by rw [m.char, sub_zero]

theorem log_cj {g h : G} (hg : m.deep g) (hh : m.deep h) :
    m.log (cj g h) = m.log g + br (m.log g) (m.log h) := by
  have hu := m.action_order hg hh
  have hz := m.kill hh hu (by decide)
  rw [p] at hz
  rw [sub_mul, one_mul, sub_eq_zero] at hz
  have he := m.action g h
  rw [hz] at he
  rw [m.br_log hg hh, log, m.stable_mul hg hg hu hu, ← he, log]
  abel

theorem log_pow {g : G} (hg : m.deep g) (n : ℕ) : m.log (g^n) = n • m.log g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, m.log_mul (m.power hg _) hg, ih]
    have h : br (n • m.log g) (m.log g) = 0 := by
      clear ih
      unfold br
      induction n with
      | zero => simp
      | succ n ih' =>
        rw [succ_nsmul, add_mul, mul_add, add_sub_add_right_eq_sub]
        exact ih'
    rw [h, nsmul_zero, add_zero, succ_nsmul]

theorem log_inv {g : G} (hg : m.deep g) : m.log g⁻¹ = -m.log g := by
  have hb : br (m.p g) (m.p g⁻¹) = 0 := by
    have hc : m.ρ g * m.ρ g⁻¹ = m.ρ g⁻¹ * m.ρ g := by
      rw [← map_mul, ← map_mul, inv_mul_cancel, mul_inv_cancel]
    simp only [br, p, sub_mul, mul_sub, mul_one, one_mul]
    rw [hc]
    abel
  have ht := m.log_mul hg (m.inv hg)
  rw [m.br_log hg (m.inv hg), hb, nsmul_zero, add_zero, mul_inv_cancel, m.log_one] at ht
  exact eq_neg_of_add_eq_zero_right ht.symm

theorem log_zpow {g : G} (hg : m.deep g) (n : ℤ) : m.log (g^n) = n • m.log g := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, m.log_pow hg, natCast_zsmul]
  | negSucc n =>
    rw [zpow_negSucc, m.log_inv (m.power hg _), m.log_pow hg, negSucc_zsmul]

/-- Conjugate the earlier term by the cube of the later one. -/
theorem log_step {g h : G} (hg : m.deep g) (hh : m.deep h) :
    m.log (g*h) = m.log (cj g (h^3)) + m.log h := by
  rw [m.log_mul hg hh, m.log_cj hg (m.power hh _), m.log_pow hh, br_three]
  abel

end Model

/-- Product of fifth powers in original order. -/
def fifths (l : List G) : G := (l.map (· ^ 5)).prod

/-- Use the unmodified suffix at every position. -/
def adjusted : List G → List G
  | [] => []
  | g :: t => cj g ((fifths t)^3) :: adjusted t

theorem same_length (l : List G) : (adjusted l).length = l.length := by
  induction l with
  | nil => rfl
  | cons g t ih => simp only [adjusted, List.length_cons, ih]

theorem cj_fifth (g h : G) : (cj g h)^5 = cj (g^5) h := by
  simp only [cj, pow_succ, pow_zero, one_mul]
  group

namespace Model
variable (m : Model G R)

def column (g : G) := m.log (g^5)
def sumLog (l : List G) := (l.map m.column).sum

/-- Sum of ordered algebra brackets over all pairs of distinct positions i < j. -/
def pairs : List G → R
  | [] => 0
  | a :: t => (t.map (fun b => br (m.column a) (m.column b))).sum + pairs t

theorem column_zpow (g : G) (q : ℤ) : m.column (g^q) = q • m.column g := by
  have ht : (g^q)^5 = (g^5)^q := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm q]
  rw [column, ht, m.log_zpow (m.fifth g)]
  rfl

theorem fifths_deep (l : List G) : m.deep (fifths l) := by
  induction l with
  | nil => exact m.one
  | cons g t ih => exact m.product (m.fifth g) ih

theorem root_unchanged (g : G) (t : List G) :
    m.p (cj g ((fifths t)^3)) - m.p g ∈ m.D 6 :=
  m.action_order (show m.p g ∈ m.D 1 from m.aug g) (m.power (m.fifths_deep t) 3)

theorem all_unchanged (l : List G) :
    List.Forall₂ (fun old new => m.p new - m.p old ∈ m.D 6) l (adjusted l) := by
  induction l with
  | nil => exact .nil
  | cons g t ih => exact .cons (m.root_unchanged g t) ih

theorem br_list (g : G) (l : List G) :
    br (m.column g) (m.log (fifths l)) =
    (l.map (fun h => br (m.column g) (m.column h))).sum := by
  induction l with
  | nil => simp [fifths, br]
  | cons h t ih =>
    have hv := (m.D 10).nsmul_mem (m.br_mem (m.log_mem (m.fifth h))
      (m.log_mem (m.fifths_deep t))) 3
    have hz : br (m.column g) ((3:ℕ) • br (m.log (h^5)) (m.log (fifths t))) = 0 := by
      rw [br, column]
      rw [m.kill (m.log_mem (m.fifth g)) hv (by decide),
        m.kill hv (m.log_mem (m.fifth g)) (by decide), sub_zero]
    rw [show fifths (h::t) = h^5 * fifths t by rfl, m.log_mul (m.fifth h) (m.fifths_deep t),
      br_sum, hz, add_zero, br_sum, ih, List.map_cons, List.sum_cons]
    rfl

theorem product_log (l : List G) :
    m.log (fifths l) = m.sumLog l + (3:ℕ) • m.pairs l := by
  induction l with
  | nil => simp [fifths, sumLog, pairs]
  | cons g t ih =>
    rw [show fifths (g::t) = g^5 * fifths t by rfl,
      m.log_mul (m.fifth g) (m.fifths_deep t)]
    change m.column g + m.log (fifths t) + (3:ℕ) • br (m.column g) (m.log (fifths t)) =
      (m.column g + m.sumLog t) + (3:ℕ) • m.pairs (g::t)
    rw [m.br_list, ih, pairs]
    abel

theorem suffix_log (l : List G) : m.log (fifths l) = m.sumLog (adjusted l) := by
  induction l with
  | nil => simp [fifths, sumLog, adjusted]
  | cons g t ih =>
    rw [show fifths (g::t) = g^5 * fifths t by rfl,
      m.log_step (m.fifth g) (m.fifths_deep t), ih, ← cj_fifth]
    rfl

theorem target {z : G} {l : List G} (hz : m.p z ∈ m.D 9) (he : m.ρ (fifths l) = m.ρ z) :
    m.sumLog (adjusted l) = m.p z := by
  have hp : m.p (fifths l) = m.p z := by rw [p, he]; rfl
  rw [← m.suffix_log, log, hp, m.kill hz hz (by decide), nsmul_zero, sub_zero]

end Model
end Burnside.TruncLog

end Burnside5
