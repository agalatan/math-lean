-- codex-2f29. Equal shifted inner commutators in arbitrary exponent-five groups.
import TwoPositions
import Mathlib.Algebra.Group.Fin.Basic

namespace Burnside5.Burnside.InnerMatches
open Subgroup
open scoped Fin.NatCast
variable {G : Type*} [Group G]

def q (m n : G) (j : ℕ) := ((m^j * n)^2)⁻¹ * m
def inner (m n : G) (j : ℕ) := cm (cm m ((cj m n)^2)) (q m n j)
def step (v b : G) (j h : ℕ) := cj ((v^h)⁻¹ * (b^h)⁻¹) (v^j)

private theorem cpower (v n : G) (j : ℕ) : (cj v n)^j = cj (v^j) n := by
  simpa only [MulAut.conj_apply, inv_inv, cj] using (map_pow (MulAut.conj n⁻¹) v j).symm

private theorem factor (m n : G) (j : ℕ) :
    q m n j = ((cj m n)^j)⁻¹ * ((cj (cj m n) n)^j)⁻¹ * q m n 0 := by
  rw [cpower, cpower, cpower]
  unfold q cj
  rw [pow_zero, pow_two, pow_two]
  group

theorem ratio (m n : G) (j h : ℕ) :
    q m n (j+h) * (q m n j)⁻¹ = step (cj m n) (cj (cj m n) n) j h := by
  rw [factor m n (j+h), factor m n j]
  generalize cj (cj m n) n = b
  generalize cj m n = v
  have e : v^(j+h) = v^h * v^j := by rw [Nat.add_comm, pow_add]
  rw [e, pow_add b]
  unfold step cj
  group

theorem match_iff (m n : G) (j h : ℕ) :
    inner m n j = inner m n (j+h) ↔
      Commute (cm m ((cj m n)^2)) (step (cj m n) (cj (cj m n) n) j h) := by
  let A := cm m ((cj m n)^2)
  let r := q m n j
  let s := q m n (j+h)
  rw [← ratio]
  change A⁻¹ * cj A r = A⁻¹ * cj A s ↔ Commute A (s*r⁻¹)
  rw [mul_left_cancel_iff]
  constructor
  · intro hvs
    change A * (s*r⁻¹) = s*r⁻¹ * A
    calc
      _ = s * cj A s * r⁻¹ := by unfold cj; group
      _ = _ := by rw [← hvs]; unfold cj; group
  · intro hvs
    calc
      _ = s⁻¹ * (s*r⁻¹ * A) * r := by unfold cj; group
      _ = _ := by rw [← hvs.eq]; unfold cj; group

private theorem inside {M : Subgroup G} (fin : Finite M) {u g : G}
    (hu : u ∈ M) (hg : g ∈ M) : Finite (closure ({u,g} : Set G)) := by
  have le : closure ({u,g} : Set G) ≤ M :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hu,hg⟩)
  exact Finite.of_injective _ (inclusion_injective le)

private theorem span_power (h : Five G) {c : G} {k : ℕ} (hk : k % 5 ≠ 0)
    (H : Subgroup G) (hp : c ^ k ∈ H) : c ∈ H := by
  have inv : ∀ i : Fin 5, i.val ≠ 0 → ∃ j : Fin 5, i.val * j.val % 5 = 1 := by decide
  obtain ⟨j, hj⟩ := inv ⟨k % 5, Nat.mod_lt _ (by decide)⟩ hk
  change k % 5 * j.val % 5 = 1 at hj
  rw [Nat.mod_mul_mod] at hj
  have m := H.pow_mem hp j.val
  rw [← pow_mul, ← Nat.mod_add_div (k * j.val) 5, pow_add, pow_mul, h, one_pow, mul_one,
    hj, pow_one] at m
  exact m

private theorem recover (five : Five G) (v b : G)
    (fin : Finite (closure ({cm v (b^2),b} : Set G))) :
    Finite (closure ({v,b} : Set G)) := by
  let M := closure ({cm v (b^2),b} : Set G)
  have hz : cm v (b^2) ∈ M := subset_closure (by simp)
  have hb : b^2 ∈ M := M.pow_mem (subset_closure (by simp)) 2
  have hc : cj (b^2) v ∈ M := by
    rw [show cj (b^2) v = b^2 * (cm v (b^2))⁻¹ by unfold cm cj; group]
    exact M.mul_mem hb (M.inv_mem hz)
  have f := (Single.adjacent five (b^2) v).mp (inside fin hb hc)
  let L := closure ({b^2,v} : Set G)
  have h2 : b^2 ∈ L := subset_closure (by simp)
  exact inside (M := L) f (subset_closure (by simp)) (span_power five (by decide) L h2)

/-- The two pairs of indices may overlap. The two common values may differ. -/
theorem finite_of_matches (five : Five G) (m n : G) (j k h : ℕ)
    (hk : k % 5 ≠ 0) (hh : h % 5 ≠ 0)
    (first : inner m n j = inner m n (j+h))
    (second : inner m n (j+k) = inner m n (j+k+h)) :
    Finite (closure ({m,n} : Set G)) := by
  let v := cj m n
  let b := cj v n
  let x := step v b j h
  let y := v^k
  let J := closure ({x,y} : Set G)
  have hv : v ∈ J := span_power five hk J (subset_closure (by simp [y]))
  have hb : b ∈ J := by
    have hx : x ∈ J := subset_closure (by simp)
    have hj := J.pow_mem hv j
    have hp := J.mul_mem (J.pow_mem hv h) (J.mul_mem (J.mul_mem hj hx) (J.inv_mem hj))
    rw [show v^h * (v^j * x * (v^j)⁻¹) = (b^h)⁻¹ by unfold x step cj; group] at hp
    exact span_power five hh J (J.inv_mem_iff.mp hp)
  have hc : cj b n⁻¹ ∈ J := by
    rw [show cj b n⁻¹ = v by unfold b cj; group]
    exact hv
  have hz : cm v (b^2) ∈ J := by
    have h2 := J.pow_mem hb 2
    exact J.mul_mem (J.inv_mem hv) (J.mul_mem (J.mul_mem (J.inv_mem h2) hv) h2)
  have e : cj (cm v (b^2)) n⁻¹ = cm m (v^2) := by
    unfold b
    rw [cpower]
    unfold v cm cj
    group
  have f := (match_iff m n j h).mp first
  have s := (match_iff m n (j+k) h).mp second
  have ex : step v b (j+k) h = cj x y := by
    unfold x y step cj
    rw [pow_add]
    group
  rw [ex] at s
  have small := TwoPositions.finite_of_shift five hb hc hz (by rwa [e]) (by rwa [e])
  have pair := (Single.adjacent five v n).mp (recover five v b small)
  let L := closure ({v,n} : Set G)
  have hn : n ∈ L := subset_closure (by simp)
  have hm : m ∈ L := by
    rw [show m = n * v * n⁻¹ by unfold v cj; group]
    exact L.mul_mem (L.mul_mem hn (subset_closure (by simp))) (L.inv_mem hn)
  exact inside pair hm hn

#print axioms ratio
#print axioms match_iff
#print axioms finite_of_matches
end Burnside5.Burnside.InnerMatches
