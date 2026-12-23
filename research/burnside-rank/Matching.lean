import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Group

/-!
# Mixed placements in exponent five

codex-2f29. The input is the adjacent case of the two-pair theorem:
a subgroup of finite partners of a non-FC element cannot contain
q and q conjugated by t when q,t generate the group.
-/

namespace Wheel125.Matching

abbrev I := Fin 5
abbrev Cell := I × I
variable {G : Type*} [Group G]

/-- Every subgroup containing both entries is the whole group. -/
def Spans (a b : G) : Prop :=
  ∀ K : Subgroup G, a ∈ K → b ∈ K → ∀ x : G, x ∈ K

/-- This hypothesis on U is the only partner-theoretic input. -/
def Avoids (U : Subgroup G) : Prop :=
  ∀ q t : G, Spans q t → q ∈ U → t⁻¹ * q * t ∉ U

def mixed (p : Cell) : Prop := p.1 ≠ 0 ∧ p.2 ≠ 0

def step (a b : G) (p : Cell) := a ^ p.1.val * b ^ p.2.val

private theorem mod_power {g : G} (h : g ^ 5 = 1) (n : ℕ) :
    g ^ (n % 5) = g ^ n := by
  calc
    _ = g ^ (n % 5 + 5 * (n / 5)) := by rw [pow_add, pow_mul, h, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

private theorem add_exp {g : G} (h : g ^ 5 = 1) (i j : I) :
    g ^ (i + j).val = g ^ i.val * g ^ j.val := by
  rw [Fin.val_add, mod_power h, pow_add]

private theorem sub_exp {g : G} (h : g ^ 5 = 1) (i j : I) :
    g ^ (i - j).val = g ^ i.val * (g ^ j.val)⁻¹ := by
  apply mul_right_cancel (b := g ^ j.val)
  rw [← add_exp h, sub_add_cancel, inv_mul_cancel_right]

private theorem unpower {g : G} (h : g ^ 5 = 1) {i : I} (hi : i ≠ 0)
    {K : Subgroup G} (hg : g ^ i.val ∈ K) : g ∈ K := by
  have inv : ∀ a : I, a ≠ 0 → ∃ b : I, a*b = 1 := by decide
  obtain ⟨j,hj⟩ := inv i hi
  have k := K.pow_mem hg j.val
  rw [← pow_mul, ← mod_power h, ← Fin.val_mul, hj, show (1 : I).val = 1 from rfl, pow_one] at k
  exact k

variable {a b : G} {U : Subgroup G}

private theorem proper (gen : Spans a b) (avoid : Avoids U) (x : a ∈ U) (y : b ∈ U) :
    False := avoid a b gen x (gen U x y _)

private theorem separate (ha : a^5 = 1) (hb : b^5 = 1) (gen : Spans a b)
    (avoid : Avoids U) {p q : Cell} (hp : mixed p) (ep : step a b p ∈ U)
    (eq : step a b q ∈ U) (ne : p ≠ q) : p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  unfold step at ep eq
  constructor
  · intro h
    have d := U.mul_mem (U.inv_mem eq) ep
    rw [mul_inv_rev, h, ← mul_assoc, mul_assoc _ (_⁻¹), inv_mul_cancel, mul_one] at d
    have he : p.2 ≠ q.2 := fun z ↦ ne (Prod.ext h z)
    have hpow : b ^ (p.2 - q.2).val ∈ U := by
      rw [sub_exp hb, (Commute.pow_pow (Commute.refl b) p.2.val q.2.val).inv_right.eq]
      exact d
    have y := unpower hb (sub_ne_zero.mpr he) hpow
    have ea := U.mul_mem ep (U.inv_mem (U.pow_mem y p.2.val))
    rw [mul_inv_cancel_right] at ea
    exact proper gen avoid (unpower ha hp.1 ea) y
  · intro h
    have d := U.mul_mem ep (U.inv_mem eq)
    rw [mul_inv_rev, h, ← mul_assoc, mul_inv_cancel_right, ← sub_exp ha] at d
    have he : p.1 ≠ q.1 := fun z ↦ ne (Prod.ext z h)
    have x := unpower ha (sub_ne_zero.mpr he) d
    have eb := U.mul_mem (U.inv_mem (U.pow_mem x p.1.val)) ep
    rw [inv_mul_cancel_left] at eb
    exact proper gen avoid x (unpower hb hp.2 eb)

/-- Two equal vector displacements with distinct starting rows give
a forbidden adjacent pair whenever the column displacement is nonzero. -/
theorem no_sum (ha : a^5 = 1) (hb : b^5 = 1) (gen : Spans a b)
    (avoid : Avoids U) {p q r s : Cell} (ep : step a b p ∈ U) (eq : step a b q ∈ U)
    (er : step a b r ∈ U) (es : step a b s ∈ U) (col : p.2 ≠ r.2) (row : r.1 ≠ q.1) :
    p + q ≠ r + s := by
  intro sum
  have f : p.1 + q.1 = r.1 + s.1 := congrArg Prod.fst sum
  have l : p.2 + q.2 = r.2 + s.2 := congrArg Prod.snd sum
  have he : p.2 - r.2 = s.2 - q.2 := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm s.2, l]
  have hr : r.1 - q.1 + s.1 = p.1 := by
    rw [sub_add_eq_add_sub, ← f, add_sub_cancel_right]
  let d := step a b p * (step a b r)⁻¹
  let t := a ^ (r.1 - q.1).val
  have hd : d = a ^ p.1.val * b ^ (p.2 - r.2).val * (a ^ r.1.val)⁻¹ := by
    dsimp [d, step]
    rw [mul_inv_rev, sub_exp hb, mul_assoc, mul_assoc, mul_assoc]
  have sp : Spans d t := by
    intro K h k
    have x := unpower ha (sub_ne_zero.mpr row) k
    rw [hd] at h
    have hy := K.mul_mem (K.inv_mem (K.pow_mem x p.1.val)) (K.mul_mem h (K.pow_mem x r.1.val))
    rw [inv_mul_cancel_right, inv_mul_cancel_left] at hy
    exact gen K x (unpower hb (sub_ne_zero.mpr col) hy)
  refine avoid d t sp (U.mul_mem ep (U.inv_mem er)) ?_
  have tr : t⁻¹ * d * t = step a b s * (step a b q)⁻¹ := by
    rw [hd, he, ← hr, add_exp ha, sub_exp hb]
    have ht : a ^ r.1.val = t * a ^ q.1.val := by
      dsimp [t]
      rw [← add_exp ha, sub_add_cancel]
    rw [ht]
    dsimp [step, t]
    group
  rw [tr]
  exact U.mul_mem es (U.inv_mem eq)

/- Four points in distinct rows and columns, including zero, have
a three-term arithmetic progression or a parallelogram. -/
set_option maxHeartbeats 4500000 in
private theorem small_grid : ∀ p q r : Cell,
    p.1 ≠ 0 → p.2 ≠ 0 → q.1 ≠ 0 → q.2 ≠ 0 → r.1 ≠ 0 → r.2 ≠ 0 →
    p.1 ≠ q.1 → p.2 ≠ q.2 → p.1 ≠ r.1 → p.2 ≠ r.2 → q.1 ≠ r.1 → q.2 ≠ r.2 →
    0 + 0 = p + q ∨ 0 + 0 = p + r ∨ 0 + 0 = q + r ∨
    p + p = 0 + q ∨ p + p = 0 + r ∨ p + p = q + r ∨
    q + q = 0 + p ∨ q + q = 0 + r ∨ q + q = p + r ∨
    r + r = 0 + p ∨ r + r = 0 + q ∨ r + r = p + q ∨
    p + q = 0 + r ∨ p + r = 0 + q ∨ q + r = 0 + p := by
  decide

/-- At most two of the sixteen mixed cells can be in U. -/
theorem atMostTwo (ha : a^5 = 1) (hb : b^5 = 1) (gen : Spans a b)
    (avoid : Avoids U) (S : Finset Cell) (valid : ∀ p ∈ S, mixed p ∧ step a b p ∈ U) :
    S.card ≤ 2 := by
  by_contra! h
  obtain ⟨p,hp,q,hq,r,hr,pq,pr,qr⟩ := Finset.two_lt_card.mp h
  obtain ⟨mp,ep⟩ := valid p hp
  obtain ⟨mq,eq⟩ := valid q hq
  obtain ⟨mr,er⟩ := valid r hr
  have ez : step a b 0 ∈ U := by
    change a ^ 0 * b ^ 0 ∈ U
    simp
  have x := separate ha hb gen avoid mp ep eq pq
  have y := separate ha hb gen avoid mp ep er pr
  have z := separate ha hb gen avoid mq eq er qr
  have bad := small_grid p q r mp.1 mp.2 mq.1 mq.2 mr.1 mr.2 x.1 x.2 y.1 y.2 z.1 z.2
  have ns := @no_sum G _ a b U ha hb gen avoid
  rcases bad with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact ns ez ez ep eq mp.2.symm mp.1 h
  · exact ns ez ez ep er mp.2.symm mp.1 h
  · exact ns ez ez eq er mq.2.symm mq.1 h
  · exact ns ep ep ez eq mp.2 mp.1.symm h
  · exact ns ep ep ez er mp.2 mp.1.symm h
  · exact ns ep ep eq er x.2 x.1.symm h
  · exact ns eq eq ez ep mq.2 mq.1.symm h
  · exact ns eq eq ez er mq.2 mq.1.symm h
  · exact ns eq eq ep er x.2.symm x.1 h
  · exact ns er er ez ep mr.2 mr.1.symm h
  · exact ns er er ez eq mr.2 mr.1.symm h
  · exact ns er er ep eq y.2.symm y.1 h
  · exact ns ep eq ez er mp.2 mq.1.symm h
  · exact ns ep er ez eq mp.2 mr.1.symm h
  · exact ns eq er ez ep mq.2 mr.1.symm h

def steps : Finset Cell := Finset.univ.filter fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0

theorem steps_card : steps.card = 16 := by decide

open scoped Classical in
/-- Count the cells outside U, with multiplicities indexed by the two exponents. -/
theorem fourteen (ha : a^5 = 1) (hb : b^5 = 1) (gen : Spans a b)
    (avoid : Avoids U) :
    14 ≤ (steps.filter fun p ↦ step a b p ∉ U).card := by
  let P (p : Cell) := step a b p ∈ U
  have two : (steps.filter P).card ≤ 2 := by
    apply atMostTwo ha hb gen avoid
    intro p hp
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_filter.mp h).2,h'⟩
  have h := Finset.card_filter_add_card_filter_not (s := steps) P
  rw [steps_card] at h
  change 14 ≤ (steps.filter fun p ↦ ¬P p).card
  omega

/-- If simultaneous negation preserves membership, all sixteen cells escape. -/
theorem every_step (ha : a^5 = 1) (hb : b^5 = 1) (gen : Spans a b)
    (avoid : Avoids U) (neg : ∀ p : Cell, step a b p ∈ U → step a b (-p) ∈ U)
    (p : Cell) (hp : mixed p) : step a b p ∉ U := by
  intro ep
  have ez : step a b 0 ∈ U := by
    change a ^ 0 * b ^ 0 ∈ U
    simp
  have nh : (0 : Cell).1 ≠ (-p).1 := by
    change (0 : I) ≠ -p.1
    simpa using hp.1
  exact no_sum ha hb gen avoid ep (neg p ep) ez ez hp.2 nh (by simp)

end Wheel125.Matching

#print axioms Wheel125.Matching.no_sum
#print axioms Wheel125.Matching.atMostTwo
#print axioms Wheel125.Matching.fourteen
#print axioms Wheel125.Matching.every_step
