-- Burnside5/Core/Normalizer.lean
import Burnside5.Core.Base
import Burnside5.Core.NormTable
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.IntervalCases

namespace Burnside5

/-!
The orbit argument. Once all four paired differences fix each member of the
five-element orbit, the stabilizer already has finite index in the subgroup
they generate together with b. No bound on the order of ⟨d,b⟩ is needed.
-/
namespace Burnside.Normalizer
open Subgroup
variable {G : Type*} [Group G]

def b (x y : G) := cj y x
def c (x y : G) := cj y (x ^ 2)
def f (x y : G) := cj y (x ^ 3)
def e (x y : G) := cj y (x ^ 4)
def N (x y : G) := closure ({y, b x y, c x y, f x y, e x y} : Set G)
def diff (u v : G) (k : ℤ) := u ^ k * (v ^ k)⁻¹
def J (x y : G) :=
  closure ({b x y, e x y, diff (c x y) (f x y) 1, diff (c x y) (f x y) (-1),
    diff (c x y) (f x y) 2, diff (c x y) (f x y) (-2)} : Set G)

/-- The hypotheses on the subgroup H in the paper. -/
def Pairs (x y d : G) : Prop :=
  ∀ k : ℤ, Commute d (diff (b x y) (e x y) k) ∧ Commute d (diff (c x y) (f x y) k)

private theorem cjc (d g h : G) : cj (cj d g) h = cj d (g * h) := by
  unfold cj; group

private theorem commDiff (d u v : G) :
    Commute d (u * v⁻¹) ↔ cj d u = cj d v := by
  change d * (u * v⁻¹) = u * v⁻¹ * d ↔ _
  constructor
  · intro h
    calc
      cj d u = u⁻¹ * (d * (u * v⁻¹)) * v := by unfold cj; group
      _ = cj d v := by rw [h]; unfold cj; group
  · intro h
    calc
      d * (u * v⁻¹) = u * cj d u * v⁻¹ := by unfold cj; group
      _ = u * v⁻¹ * d := by rw [h]; unfold cj; group

private theorem conjPow (u g : G) (k : ℤ) : (cj u g) ^ k = cj (u ^ k) g := by
  simpa [MulAut.conj_apply, cj] using (map_zpow (MulAut.conj g⁻¹) u k).symm

private theorem powFour (h5 : Five G) (g : G) : g ^ 4 = g⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ]
  exact h5 g

private theorem powThree (h5 : Five G) (g : G) : g ^ 3 = (g ^ 2)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add]
  exact h5 g

private theorem normOrder (h5 : Five G) (x y : G) (k : ℤ) :
    (c x y)^k * (e x y)^k * (b x y)^k * (f x y)^k =
    (f x y)^k * (b x y)^k * (e x y)^k * (c x y)^k := by
  unfold c e b f
  simp only [conjPow]
  have norm (z u : G) : z * cj z u * cj z (u^2) * cj z (u^3) * cj z (u^4) = 1 := by
    calc
      _ = (z * u⁻¹)^5 * u^5 := by
        unfold cj
        rw [show (z * u⁻¹)^5 = z * u⁻¹ * (z * u⁻¹) * (z * u⁻¹) * (z * u⁻¹) * (z * u⁻¹)
          by simp only [pow_succ, pow_zero, one_mul]]
        group
      _ = 1 := by rw [h5, h5, one_mul]
  have add5 (n : ℕ) : x ^ (5 + n) = x ^ n := by rw [pow_add, h5, one_mul]
  have aux (z : G) :
      z * cj z (x ^ 2) * cj z (x ^ 4) * cj z x * cj z (x ^ 3) = 1 := by
    have h := norm z (x^2)
    rw [←pow_mul, ←pow_mul, ←pow_mul] at h
    change z * cj z (x ^ 2) * cj z (x ^ 4) * cj z (x^(5+1)) * cj z (x^(5+3)) = 1 at h
    rwa [add5, add5, pow_one] at h
  have aux' (z : G) :
      z * cj z (x ^ 3) * cj z x * cj z (x ^ 4) * cj z (x ^ 2) = 1 := by
    have h := norm z (x^3)
    rw [←pow_mul, ←pow_mul, ←pow_mul] at h
    change z * cj z (x^3) * cj z (x^(5+1)) * cj z (x^(5+4)) * cj z (x^(5+(5+2))) = 1 at h
    rwa [add5, add5, add5, add5, pow_one] at h
  apply mul_left_cancel (a := y ^ k)
  simpa only [mul_assoc] using (aux (y ^ k)).trans (aux' (y ^ k)).symm

private theorem period (h5 : Five G) (x : G) (k : ℤ) :
    x ^ k = x ^ (k % 5) := by
  calc
    x ^ k = x ^ (k % 5 + 5 * (k / 5)) := by rw [Int.emod_add_mul_ediv]
    _ = _ := by rw [zpow_add, zpow_mul, show x ^ (5:ℤ) = 1 by exact_mod_cast h5 x,
       one_zpow, mul_one]

/-- Every coset has a representative in a single cyclic subgroup. -/
private theorem relFromPowers (h5 : Five G) (A B : Subgroup G) (x : G) (hx : x ∈ B)
    (cover : ∀ g ∈ B, ∃ k : ℤ, (x ^ k)⁻¹ * g ∈ A) :
    A.IsFiniteRelIndex B ∧ A.relIndex B ≤ 5 := by
  let r (i : Fin 5) : B := ⟨x ^ (i.val : ℤ), B.zpow_mem hx _⟩
  have sur : Function.Surjective (fun i : Fin 5 => (↑(r i) : B ⧸ A.subgroupOf B)) := by
    intro z
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨k, hk⟩ := cover g.val g.property
    have h0 := Int.emod_nonneg k (by decide : (5:ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos k (by decide : (0:ℤ) < 5)
    refine ⟨⟨(k%5).toNat, by omega⟩, QuotientGroup.eq.mpr ?_⟩
    rw [mem_subgroupOf]
    change (x ^ ((k%5).toNat : ℤ))⁻¹ * g.val ∈ A
    rw [Int.toNat_of_nonneg h0, ← period h5 x k]
    exact hk
  refine ⟨isFiniteRelIndex_iff_finiteIndex.mpr
    (finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective _ sur)), ?_⟩
  rw [Subgroup.relIndex, Subgroup.index_eq_card]
  simpa using Nat.card_le_card_of_surjective _ sur

private theorem conjMem (h5 : Five G) (x y : G) (k : ℤ) : cj y (x^k) ∈ N x y := by
  rw [period h5]
  have h0 := Int.emod_nonneg k (by decide : (5:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos k (by decide : (0:ℤ) < 5)
  unfold N
  apply subset_closure
  generalize k % 5 = m at *
  interval_cases m <;> simp [b,c,f,e,cj]

theorem indexN (h5 : Five G) (x y : G) (gen : closure ({x,y} : Set G) = ⊤) :
    (N x y).FiniteIndex ∧ (N x y).index ≤ 5 := by
  rw [← isFiniteRelIndex_top_iff, ← relIndex_top_right]
  apply relFromPowers h5 _ _ x (mem_top _)
  rw [← gen]
  intro g hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨0, by simp⟩
  | mul_left z hz g _ ih =>
    obtain ⟨k, hk⟩ := ih
    rcases (show z = x ∨ z = y by simpa using hz) with hz' | hz' <;> subst z
    · exact ⟨k+1, by rw [add_comm, zpow_add, zpow_one, mul_inv_rev, mul_assoc,
        inv_mul_cancel_left]; exact hk⟩
    · refine ⟨k, ?_⟩
      convert (N x y).mul_mem (conjMem h5 x y k) hk using 1
      unfold cj; group
  | inv_mul_cancel z hz g _ ih =>
    obtain ⟨k, hk⟩ := ih
    rcases (show z = x ∨ z = y by simpa using hz) with hz' | hz' <;> subst z
    · exact ⟨k+(-1), by rw [add_comm, zpow_add, zpow_neg_one, mul_inv_rev, mul_assoc,
        inv_mul_cancel_left]; exact hk⟩
    · refine ⟨k, ?_⟩
      convert (N x y).mul_mem ((N x y).inv_mem (conjMem h5 x y k)) hk using 1
      unfold cj; group

theorem finiteN (h5 : Five G) (x y : G) (gen : closure ({x,y} : Set G) = ⊤) :
    (N x y).FiniteIndex := (indexN h5 x y gen).1

/-- The five conjugates, numbered by the step b². -/
def D (d t : G) (k : ℤ) := cj d (t ^ (2*k))

private theorem Dzero (d t : G) : D d t 0 = d := by simp [D, cj]

private theorem pairConj {x y d : G} (hp : Pairs x y d) (k : ℤ) :
    cj d ((b x y)^k) = cj d ((e x y)^k) :=
  (commDiff d _ _).mp (hp k).1

/-- The two norm expressions move the stabilizer from d to D_k. -/
theorem movePair (h5 : Five G) {x y d : G} (hp : Pairs x y d) (k : ℤ) :
    Commute (D d (b x y) k) (diff (c x y) (f x y) k) := by
  let B := b x y ^ k
  let E := e x y ^ k
  let C := c x y ^ k
  let F := f x y ^ k
  have hBE : cj d B = cj d E := pairConj hp k
  have hBE' : cj d (B * B) = cj d (E * E) := by
    simpa only [two_mul, zpow_add] using pairConj hp (2*k)
  have he : cj d (B * E) = cj d (B * B) := by
    rw [← cjc d B E, hBE, cjc, hBE']
  have hb : cj d (E * B) = cj d (B * B) := by
    rw [← cjc d E B, ← hBE, cjc]
  have hc : Commute d (F⁻¹ * C) := by
    simpa only [diff, zpow_neg, inv_inv, mul_inv_rev] using (hp (-k)).2.inv_right
  have fixed : cj d (F⁻¹ * C) = d := by
    unfold cj
    rw [mul_assoc, hc.eq, inv_mul_cancel_left]
  have hn : (F⁻¹ * C) * (E * B) * F = B * E * C := by
    have h : C * E * B * F = F * B * E * C := normOrder h5 x y k
    calc
      _ = F⁻¹ * (C * E * B * F) := by group
      _ = _ := by rw [h]; group
  unfold diff D
  rw [two_mul, zpow_add]
  apply (commDiff _ _ _).mpr
  change cj (cj d (B * B)) C = cj (cj d (B * B)) F
  calc
    _ = cj d (B * E * C) := by rw [← he, cjc]
    _ = _ := by rw [← hn, ← cjc, ← cjc, fixed, hb]

private theorem recurrence (d t : G) (h : cj d (t^2) * cj d ((t^2)⁻¹) = d^2)
    (k : ℤ) : D d t (k+1) * D d t (k-1) = D d t k ^ 2 := by
  have hp : D d t (k+1) = cj (cj d (t^2)) (t^(2*k)) := by
    rw [cjc]; unfold D
    rw [show 2 * (k+1) = 2 + 2*k by omega, zpow_add]; rw [show t ^ (2:ℤ) = t ^ (2:ℕ) from zpow_natCast t 2]
  have hm : D d t (k-1) = cj (cj d ((t^2)⁻¹)) (t^(2*k)) := by
    rw [cjc]; unfold D
    rw [show 2 * (k-1) = -(2:ℤ) + 2*k by omega, zpow_add, zpow_neg]; rw [show t ^ (2:ℤ) = t ^ (2:ℕ) from zpow_natCast t 2]
  rw [hp, hm]
  calc
    _ = cj (cj d (t^2) * cj d ((t^2)⁻¹)) (t^(2*k)) := by unfold cj; group
    _ = _ := by rw [h]; unfold D cj; simp only [pow_two]; group

private theorem commSquare (h5 : Five G) {z g : G} (h : Commute (z^2) g) : Commute z g := by
  have r : (z^2)^3 = z := by
    rw [← pow_mul, show 2 * 3 = 5+1 by rfl, pow_succ, h5, one_mul]
  simpa only [r] using h.pow_left 3

/-- A nonzero step together with step zero determines the full orbit. -/
theorem wholeOrbit (h5 : Five G) {d t g : G} (h : cj d (t^2) * cj d ((t^2)⁻¹) = d^2)
    (h0 : Commute d g) {k : ℤ} (hk : k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2)
    (hc : Commute (D d t k) g) (j : ℤ) : Commute (D d t j) g := by
  have r0 : D d t 1 * D d t (-1) = d^2 := by
    simpa only [Dzero, zero_add, zero_sub] using recurrence d t h 0
  have rp : D d t 2 * d = D d t 1 ^ 2 := by
    simpa only [Dzero, sub_self, show (1:ℤ)+1=2 by decide] using recurrence d t h 1
  have rn : d * D d t (-2) = D d t (-1) ^ 2 := by
    simpa only [Dzero, neg_add_cancel, show (-1:ℤ)-1= -2 by decide] using recurrence d t h (-1)
  have either : Commute (D d t 1) g ∨ Commute (D d t (-1)) g := by
    rcases hk with rfl | rfl | rfl | rfl
    · exact .inl hc
    · exact .inr hc
    · left; apply commSquare h5; rw [← rp]; exact hc.mul_left h0
    · right; apply commSquare h5; rw [← rn]; exact h0.mul_left hc
  have h1 : Commute (D d t 1) g := by
    rcases either with h1 | hn
    · exact h1
    · rw [eq_mul_inv_iff_mul_eq.mpr r0]
      exact (h0.pow_left 2).mul_left hn.inv_left
  have hn : Commute (D d t (-1)) g := by
    rw [eq_inv_mul_iff_mul_eq.mpr r0]
    exact h1.inv_left.mul_left (h0.pow_left 2)
  have h2 : Commute (D d t 2) g := by
    rw [eq_mul_inv_iff_mul_eq.mpr rp]
    exact (h1.pow_left 2).mul_left h0.inv_left
  have h2n : Commute (D d t (-2)) g := by
    rw [eq_inv_mul_iff_mul_eq.mpr rn]
    exact h0.inv_left.mul_left (hn.pow_left 2)
  let m := (j + 2) % 5 - 2
  have hm : -2 ≤ m ∧ m ≤ 2 := by
    have := Int.emod_nonneg (j+2) (by decide : (5:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (j+2) (by decide : (0:ℤ) < 5)
    dsimp [m]; omega
  have he : D d t j = D d t m := by
    have r : t^j = t^m := by
      change _ = t ^ (((j+2)%5) - 2)
      rw [zpow_sub, ← period h5, zpow_add, mul_inv_cancel_right]
    unfold D
    rw [mul_comm, zpow_mul, r, ← zpow_mul, mul_comm m]
  rw [he]
  obtain ⟨hl,hu⟩ := hm
  interval_cases m
  · exact h2n
  · exact hn
  · rwa [Dzero]
  · exact h1
  · exact h2

private theorem shiftB (h5 : Five G) (d t : G) (k : ℤ) :
    cj (D d t k) t = D d t (k+3) := by
  unfold D
  rw [cjc, show 2 * (k+3) = 2*k+(5+1) by omega, zpow_add t (2*k), zpow_add t 5 1,
    show t^(5:ℤ) = 1 by exact_mod_cast h5 t, zpow_one, one_mul]

private theorem shiftE (h5 : Five G) {x y d : G} (hp : Pairs x y d) (k : ℤ) :
    cj (D d (b x y) k) (e x y) = D d (b x y) (k+3) := by
  have he (m : ℤ) : D d (b x y) m = D d (e x y) m := pairConj hp _
  rw [he k, he (k+3), shiftB h5]

/-- Every generator of J acts on the five conjugates of d. -/
theorem orbit (h5 : Five G) {x y d : G} (hp : Pairs x y d)
    (h : cj d ((b x y)^2) * cj d (((b x y)^2)⁻¹) = d^2)
    {g : G} (hg : g ∈ J x y) :
    ∀ k : ℤ, ∃ l : ℤ, cj (D d (b x y) k) g = D d (b x y) l := by
  have fixed (m : ℤ) (hm : m = 1 ∨ m = -1 ∨ m = 2 ∨ m = -2) (k : ℤ) :
      cj (D d (b x y) k) (diff (c x y) (f x y) m) = D d (b x y) k := by
    have hc := wholeOrbit h5 h (hp m).2 hm (movePair h5 hp m) k
    unfold cj
    rw [mul_assoc, hc.eq, inv_mul_cancel_left]
  unfold J at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    intro k
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨k+3, shiftB h5 d _ k⟩
    · exact ⟨k+3, shiftE h5 hp k⟩
    · exact ⟨k, fixed 1 (by decide) k⟩
    · exact ⟨k, fixed (-1) (by decide) k⟩
    · exact ⟨k, fixed 2 (by decide) k⟩
    · exact ⟨k, fixed (-2) (by decide) k⟩
  | one => exact fun k => ⟨k, by simp [cj]⟩
  | mul g t _ _ ih ih' =>
    intro k
    obtain ⟨u, hu⟩ := ih k
    obtain ⟨v, hv⟩ := ih' u
    exact ⟨v, by rw [← cjc, hu, hv]⟩
  | inv g _ ih =>
    intro k
    obtain ⟨l₁, h₁⟩ := ih k
    obtain ⟨l₂, h₂⟩ := ih l₁
    obtain ⟨l₃, h₃⟩ := ih l₂
    obtain ⟨l₄, h₄⟩ := ih l₃
    refine ⟨l₄, ?_⟩
    rw [← powFour h5 g, show g^4 = g*g*g*g by simp [pow_succ],
      ← cjc, ← cjc, ← cjc, h₁, h₂, h₃, h₄]

private theorem indexInJ (h5 : Five G) (x y d : G) (hp : Pairs x y d)
    (h : cj d ((b x y)^2) * cj d (((b x y)^2)⁻¹) = d^2) :
    (centralizer ({d} : Set G)).IsFiniteRelIndex (J x y) ∧
    (centralizer ({d} : Set G)).relIndex (J x y) ≤ 5 := by
  have hb : b x y ∈ J x y := subset_closure (by simp)
  apply relFromPowers h5 _ _ (b x y) hb
  intro g hg
  obtain ⟨m, hm⟩ := orbit h5 hp h ((J x y).inv_mem hg) 0
  rw [Dzero] at hm
  have hc := (commDiff d g⁻¹ (b x y ^ (2*m))).mpr hm
  refine ⟨-(2*m), ?_⟩
  rw [mem_centralizer_singleton_iff]
  simpa only [zpow_neg, mul_inv_rev, inv_inv] using hc.inv_right.symm

/-- The only coset bound needed is for J inside N. -/
theorem finiteIndex (h5 : Five G) (x y d : G) (gen : closure ({x,y} : Set G) = ⊤)
    (bound : (J x y).IsFiniteRelIndex (N x y)) (hp : Pairs x y d)
    (h : cj d ((b x y)^2) * cj d (((b x y)^2)⁻¹) = d^2) :
    (centralizer ({d} : Set G)).FiniteIndex := by
  have hN := isFiniteRelIndex_top_iff.mpr (finiteN h5 x y gen)
  have hc := (indexInJ h5 x y d hp h).1
  exact isFiniteRelIndex_top_iff.mp (hc.trans (bound.trans hN))

/-- The subgroup bound, now with the edge-by-edge certificate included. -/
theorem indexJ (h5 : Five G) (x y : G) :
    (J x y).IsFiniteRelIndex (N x y) ∧ (J x y).relIndex (N x y) ≤ 25 := by
  apply NormTable.table h5 (J x y) x y (b x y) (c x y) (f x y) (e x y)
  · rfl
  · unfold b c
    rw [cjc, pow_two]
  · unfold c f
    rw [cjc, ←pow_succ]
  · unfold f e
    rw [cjc, ←pow_succ]
  · unfold e
    rw [cjc, ←pow_succ, h5]
    simp [cj]
  · exact subset_closure (by simp)
  · exact subset_closure (by simp)
  · have h : diff (c x y) (f x y) 1 ∈ J x y := subset_closure (by simp)
    simpa [diff] using h
  · have h : diff (c x y) (f x y) (-1) ∈ J x y := subset_closure (by simp)
    simpa [diff] using h
  · have h : diff (c x y) (f x y) 2 ∈ J x y := subset_closure (by simp)
    rw [show diff (c x y) (f x y) 2 = c x y * c x y * (f x y)⁻¹ * (f x y)⁻¹ by
        unfold diff; group; simp [pow_succ,mul_assoc]] at h
    exact h
  · have h : diff (c x y) (f x y) (-2) ∈ J x y := subset_closure (by simp)
    rw [show diff (c x y) (f x y) (-2) = (c x y)⁻¹ * (c x y)⁻¹ * f x y * f x y by
        unfold diff; group; simp [pow_succ,mul_assoc]] at h
    exact h

/-- No coset or finiteness hypothesis is required for this form of the result. -/
theorem centralizer_finiteIndex (h5 : Five G) (x y d : G)
    (gen : closure ({x,y} : Set G) = ⊤) (hp : Pairs x y d)
    (h : cj d ((b x y)^2) * cj d (((b x y)^2)⁻¹) = d^2) :
    (centralizer ({d} : Set G)).FiniteIndex :=
  finiteIndex h5 x y d gen (indexJ h5 x y).1 hp h

/-- The centralizer has index at most 5 × 25 × 5 in the full group. -/
theorem centralizer_index_le (h5 : Five G) (x y d : G)
    (gen : closure ({x,y} : Set G) = ⊤) (hp : Pairs x y d)
    (h : cj d ((b x y)^2) * cj d (((b x y)^2)⁻¹) = d^2) :
    (centralizer ({d} : Set G)).index ≤ 625 := by
  have aux {H K : Subgroup G} (hK : K.FiniteIndex) (hH : H.IsFiniteRelIndex K) :
      H.index ≤ H.relIndex K * K.index := by
    rw [← index_inf]
    apply Nat.le_of_dvd _ (index_dvd_of_le inf_le_left)
    rw [index_inf]
    exact Nat.mul_pos relIndex_pos index_pos
  obtain ⟨nfin,nb⟩ := indexN h5 x y gen
  obtain ⟨jfin,jb⟩ := indexJ h5 x y
  obtain ⟨cfin,cb⟩ := indexInJ h5 x y d hp h
  have j := isFiniteRelIndex_top_iff.mp (jfin.trans (isFiniteRelIndex_top_iff.mpr nfin))
  exact (aux j cfin).trans (Nat.mul_le_mul cb
    ((aux nfin jfin).trans (Nat.mul_le_mul jb nb)))

end Burnside.Normalizer

end Burnside5
