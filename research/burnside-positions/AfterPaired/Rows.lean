-- codex-2f29. The order bound given a closed right-coset cover.
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group
import Mathlib.Data.Fintype.Prod

namespace Paired.Rows
open Subgroup
variable {G : Type*} [Group G]

def inner (m n : G) := m⁻¹ * ((n⁻¹*m*n)^2)⁻¹ * m * (n⁻¹*m*n)^2
def q (m n : G) := (n^2)⁻¹*m
def test (m n : G) := Commute (inner m n) (q m n)
def row (m n : G) (j : Fin 5) := n ^ j.val * q m n * (n ^ j.val)⁻¹
def H (m n : G) := closure ({q m n,inner m n} : Set G)

/-- All edges of the right-coset cover. The rows use shifts -j. -/
def Cover {d : ℕ} [NeZero d] (m n : G) (r : Fin d → G) : Prop :=
  r 0 = 1 ∧ ∀ (i : Fin d) (j : Fin 5), ∃ k : Fin d, r i * row m n j * (r k)⁻¹ ∈ H m n

variable {m n : G}

private theorem stable (five : ∀ a : G, a^5 = 1) (a b : G) (P : G → Prop)
    (pa : P a) (pb : P b) (one : P 1)
    (mul : ∀ x y, P x → P y → P (x*y)) {x : G}
    (hx : x ∈ closure ({a,b} : Set G)) : P x := by
  induction hx using Subgroup.closure_induction with
  | mem z hz =>
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact pa
    have := Set.mem_singleton_iff.mp hz
    exact this.symm ▸ pb
  | one => exact one
  | mul u v _ _ hu hv => exact mul u v hu hv
  | inv u _ hu =>
    have eq : u⁻¹ = u*u*u*u := inv_eq_of_mul_eq_one_left (by
      simpa only [pow_succ,pow_zero,one_mul] using five u)
    rw [eq]
    exact mul _ _ (mul _ _ (mul _ _ hu hu) hu) hu

private theorem residue (five : ∀ a : G, a^5 = 1) (x : G) (j : ℕ) :
    ∃ i : Fin 5, x^j = x^i.val := by
  refine ⟨⟨j%5,Nat.mod_lt _ (by decide)⟩,?_⟩
  change x^j = x^(j%5)
  calc
    _ = x^(j%5+5*(j/5)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,five,one_pow,mul_one]

private theorem pair (five : ∀ a : G, a^5 = 1) (h : test m n)
    {x : G} (hx : x ∈ H m n) :
    ∃ i j : Fin 5, x = q m n ^ i.val * inner m n ^ j.val := by
  apply stable five (q m n) (inner m n)
    (fun z => ∃ i j : Fin 5, z = q m n ^ i.val * inner m n ^ j.val) _ _ _ _ hx
  · exact ⟨1,0,by simp⟩
  · exact ⟨0,1,by simp⟩
  · exact ⟨0,0,by simp⟩
  · rintro _ _ ⟨i,j,rfl⟩ ⟨k,l,rfl⟩
    obtain ⟨a,ha⟩ := residue five (q m n) (i.val+k.val)
    obtain ⟨b,hb⟩ := residue five (inner m n) (j.val+l.val)
    refine ⟨a,b,?_⟩
    have hh := Commute.pow_pow (show Commute (inner m n) (q m n) from h) j.val k.val
    rw [← ha,← hb,pow_add,pow_add,mul_assoc,← mul_assoc (inner m n ^ j.val),hh.eq]
    simp only [mul_assoc]

private def moves {d : ℕ} (m n : G) (r : Fin d → G) (z : G) :=
  ∀ (i : Fin d) (j : Fin 5), ∃ (k : Fin d) (l : Fin 5),
    r i * n ^ j.val * z * (r k * n ^ l.val)⁻¹ ∈ H m n

variable {d : ℕ} [NeZero d]

private theorem covers (five : ∀ a : G, a^5 = 1) {r : Fin d → G} (c : Cover m n r)
    {x : G} (hx : x ∈ closure ({m,n} : Set G)) : moves m n r x := by
  apply stable five m n (moves m n r) _ _ _ _ hx
  · intro i j
    obtain ⟨l,hl⟩ := residue five n (j.val+2)
    obtain ⟨k,hk⟩ := c.2 i l
    refine ⟨k,l,?_⟩
    rw [show r i * n^j.val * m * (r k * n^l.val)⁻¹ = r i * row m n l * (r k)⁻¹ by
      unfold row q
      rw [← hl,pow_add]
      group]
    exact hk
  · intro i j
    obtain ⟨l,hl⟩ := residue five n (j.val+1)
    refine ⟨i,l,?_⟩
    rw [mul_assoc (r i) (n^j.val) n,← pow_succ,hl,mul_inv_cancel]
    exact one_mem _
  · intro i j
    exact ⟨i,j,by simp⟩
  · intro x y h₁ h₂ i j
    obtain ⟨k,l,hk⟩ := h₁ i j
    obtain ⟨p,t,hp⟩ := h₂ k l
    refine ⟨p,t,?_⟩
    have hz := (H m n).mul_mem hk hp
    simpa only [mul_inv_rev, mul_assoc,inv_mul_cancel_left] using hz

abbrev Slots (d : ℕ) := Fin 5 × Fin 5 × Fin d × Fin 5

/-- This hypothesis on d representatives is the output required from the
coset calculation. The deduction of those edges is external to this file. -/
theorem normal_forms (five : ∀ a : G, a^5 = 1) (h : test m n)
    {r : Fin d → G} (c : Cover m n r) {x : G}
    (hx : x ∈ closure ({m,n} : Set G)) :
    ∃ i j : Fin 5, ∃ k : Fin d, ∃ l : Fin 5,
      x = q m n ^ i.val * inner m n ^ j.val * (r k * n^l.val) := by
  obtain ⟨k,l,hm⟩ := covers five c hx 0 0
  rw [c.1,Fin.val_zero,pow_zero,one_mul,one_mul] at hm
  obtain ⟨i,j,hij⟩ := pair five h hm
  exact ⟨i,j,k,l,mul_inv_eq_iff_eq_mul.mp hij⟩

theorem finite_of_cover (five : ∀ a : G, a^5 = 1) (h : test m n)
    {r : Fin d → G} (c : Cover m n r) :
    Finite (closure ({m,n} : Set G)) ∧ Nat.card (closure ({m,n} : Set G)) ≤ 5 * (5 * (d * 5)) := by
  let D := closure ({m,n} : Set G)
  let f : Slots d → G := fun (i,j,k,l) => q m n ^ i.val * inner m n ^ j.val * (r k * n^l.val)
  have ex (x : D) : ∃ t : Slots d, f t = (x : G) := by
    obtain ⟨i,j,k,l,e⟩ := normal_forms five h c x.property
    exact ⟨(i,j,k,l),e.symm⟩
  choose p hp using ex
  have inj : Function.Injective p := by
    intro x y he
    apply Subtype.ext
    rw [← hp x,← hp y,he]
  refine ⟨Finite.of_injective _ inj, (Nat.card_le_card_of_injective p inj).trans ?_⟩
  simp [Slots]

#print axioms normal_forms
#print axioms finite_of_cover

/-- Signed row numbering as in the two enumerators. -/
def R (m n : G) (i : ℤ) := (n^i)⁻¹ * q m n * n^i

def defect (u v : G) := (inner u v)⁻¹ * (q u v)⁻¹ * inner u v * q u v

theorem defect_iff : defect m n = 1 ↔ test m n := by
  unfold defect test Commute SemiconjBy
  rw [mul_assoc ((inner m n)⁻¹ * _), ← mul_inv_rev, inv_mul_eq_one, eq_comm]

private theorem periodic (hn : n^5 = 1) (i : ℤ) : R m n (i+5) = R m n i := by
  have hh : n ^ (5 : ℤ) = 1 := by exact (zpow_natCast n 5).trans hn
  simp only [R,zpow_add,hh,mul_one]

set_option maxHeartbeats 1500000 in
theorem subgroup_word (hn : n^5 = 1) :
    inner m n =
    (R m n 0)⁻¹ * (R m n 3)⁻¹ * (R m n 0)⁻¹ * R m n 4 * R m n 3 * R m n 1 := by
  have raw : inner m n =
      (R m n 0)⁻¹ * (R m n 3)⁻¹ * (R m n 5)⁻¹ * R m n 4 * R m n 3 * R m n 1 := by
    unfold inner R q
    simp only [pow_two]
    group
  have h5 : R m n (5) = R m n 0 := by
    exact periodic hn 0
  rw [raw, h5]

set_option maxHeartbeats 1500000 in
theorem first (hn : n^5 = 1) :
    defect m n =
    (R m n 1)⁻¹ * (R m n 3)⁻¹ * (R m n 4)⁻¹ * R m n 0 * R m n 3 * (R m n 0)⁻¹ * (R m n 3)⁻¹ * (R m n 0)⁻¹ * R m n 4 * R m n 3 * R m n 1 * R m n 0 := by
  have raw : defect m n =
      (R m n 1)⁻¹ * (R m n 3)⁻¹ * (R m n 4)⁻¹ * R m n 5 * R m n 3 * (R m n 0)⁻¹ * (R m n 3)⁻¹ * (R m n 5)⁻¹ * R m n 4 * R m n 3 * R m n 1 * R m n 0 := by
    unfold defect inner R q
    simp only [pow_two]
    group
    simp only [show (2 : ℤ) = 1+1 by decide, show (3 : ℤ) = 1+1+1 by decide, zpow_add, zpow_one, mul_assoc]
  have h5 : R m n (5) = R m n 0 := by
    exact periodic hn 0
  rw [raw, h5]

set_option maxHeartbeats 1500000 in
theorem crossed (hn : n^5 = 1) :
    defect n⁻¹ m⁻¹ =
    R m n 3 * (R m n 1)⁻¹ * R m n 0 * (R m n 2)⁻¹ * (R m n 4)⁻¹ * (R m n 1)⁻¹ * R m n 0 * (R m n 3)⁻¹ * R m n 4 * R m n 4 := by
  have raw : defect n⁻¹ m⁻¹ =
      R m n (-2) * (R m n (-4))⁻¹ * R m n (-5) * (R m n (-3))⁻¹ * (R m n (-1))⁻¹ * (R m n 1)⁻¹ * R m n 0 * (R m n (-2))⁻¹ * R m n (-1) * R m n (-1) := by
    unfold defect inner R q
    simp only [pow_two]
    group
  have hm5 : R m n (-5) = R m n 0 := by
    exact (periodic hn (-5)).symm
  have hm4 : R m n (-4) = R m n 1 := by
    exact (periodic hn (-4)).symm
  have hm3 : R m n (-3) = R m n 2 := by
    exact (periodic hn (-3)).symm
  have hm2 : R m n (-2) = R m n 3 := by
    exact (periodic hn (-2)).symm
  have hm1 : R m n (-1) = R m n 4 := by
    exact (periodic hn (-1)).symm
  rw [raw, hm5, hm4, hm3, hm2, hm1]

set_option maxHeartbeats 1500000 in
theorem same (hn : n^5 = 1) :
    defect m⁻¹ n⁻¹ =
    R m n 2 * R m n 0 * R m n 4 * (R m n 3)⁻¹ * (R m n 0)⁻¹ * R m n 3 * R m n 0 * R m n 3 * (R m n 4)⁻¹ * (R m n 0)⁻¹ * (R m n 2)⁻¹ * (R m n 3)⁻¹ := by
  have raw : defect m⁻¹ n⁻¹ =
      R m n (-3) * R m n (-5) * R m n (-6) * (R m n (-7))⁻¹ * (R m n (-5))⁻¹ * R m n (-2) * R m n (-5) * R m n (-7) * (R m n (-6))⁻¹ * (R m n (-5))⁻¹ * (R m n (-3))⁻¹ * (R m n (-2))⁻¹ := by
    unfold defect inner R q
    simp only [pow_two]
    group
    simp only [show (2 : ℤ) = 1+1 by decide, show (3 : ℤ) = 1+1+1 by decide, zpow_add, zpow_one, mul_assoc]
  have hm7 : R m n (-7) = R m n 3 := by
    exact (periodic hn (-7)).symm.trans (periodic hn (-2)).symm
  have hm6 : R m n (-6) = R m n 4 := by
    exact (periodic hn (-6)).symm.trans (periodic hn (-1)).symm
  have hm5 : R m n (-5) = R m n 0 := by
    exact (periodic hn (-5)).symm
  have hm3 : R m n (-3) = R m n 2 := by
    exact (periodic hn (-3)).symm
  have hm2 : R m n (-2) = R m n 3 := by
    exact (periodic hn (-2)).symm
  rw [raw, hm7, hm6, hm5, hm3, hm2]

set_option maxHeartbeats 1500000 in
theorem swapped (hn : n^5 = 1) :
    defect n m =
    (R m n 0)⁻¹ * R m n 2 * (R m n 3)⁻¹ * R m n 1 * R m n 4 * R m n 2 * (R m n 3)⁻¹ * R m n 0 * (R m n 4)⁻¹ * (R m n 4)⁻¹ := by
  have raw : defect n m =
      (R m n 0)⁻¹ * R m n 2 * (R m n 3)⁻¹ * R m n 1 * R m n (-1) * R m n (-3) * (R m n (-2))⁻¹ * R m n 0 * (R m n (-1))⁻¹ * (R m n (-1))⁻¹ := by
    unfold defect inner R q
    simp only [pow_two]
    group
    simp only [show (2 : ℤ) = 1+1 by decide, show (3 : ℤ) = 1+1+1 by decide, zpow_add, zpow_one, mul_assoc]
  have hm3 : R m n (-3) = R m n 2 := by
    exact (periodic hn (-3)).symm
  have hm2 : R m n (-2) = R m n 3 := by
    exact (periodic hn (-2)).symm
  have hm1 : R m n (-1) = R m n 4 := by
    exact (periodic hn (-1)).symm
  rw [raw, hm3, hm2, hm1]

#print axioms defect_iff
#print axioms subgroup_word
#print axioms first
#print axioms crossed
#print axioms same
#print axioms swapped

end Paired.Rows
