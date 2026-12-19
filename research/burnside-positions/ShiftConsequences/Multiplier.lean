-- codex-2f29. A centralizing multiplier can replace a nonzero power of a.
import Collisions
import Mathlib.Data.Fintype.EquivFin

namespace ThreeShifts
open Subgroup
variable {G : Type*} [Group G]

def Small (u g : G) : Prop := Finite (closure ({u,g} : Set G))

private theorem inside {M : Subgroup G} (fin : Finite M) {u g : G}
    (hu : u ∈ M) (hg : g ∈ M) : Small u g := by
  have le : closure ({u,g} : Set G) ≤ M :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hu,hg⟩)
  exact Finite.of_injective _ (inclusion_injective le)

theorem extract {M : Subgroup G} (five : ∀ x : G, x^5 = 1)
    {x : G} {h : ℕ} (hh : 1 ≤ h ∧ h ≤ 4) (hx : x^h ∈ M) : x ∈ M := by
  have get (k : ℕ) (e : h*k % 5 = 1) : x ∈ M := by
    have mem := M.pow_mem hx k
    rw [← pow_mul, ← Nat.mod_add_div (h*k) 5, pow_add, pow_mul,
        five, one_pow, mul_one, e, pow_one] at mem
    exact mem
  rcases (show h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 by omega) with rfl | rfl | rfl | rfl
  · exact get 1 rfl
  · exact get 3 rfl
  · exact get 2 rfl
  · exact get 4 rfl

private theorem undo {M : Subgroup G} (five : ∀ x : G, x^5 = 1)
    {a t : G} {j h : ℕ} (hh : 1 ≤ h ∧ h ≤ 4) (ha : a ∈ M)
    (hp : cj (a^h * cj (a^h) t⁻¹) (a^j)⁻¹ ∈ M) : cj a t⁻¹ ∈ M := by
  have hz : cj (a^h) t⁻¹ ∈ M := by
    have hj := M.pow_mem ha j
    have h1 := M.mul_mem (M.inv_mem hj) hp
    have h2 := M.mul_mem (M.inv_mem (M.pow_mem ha h)) (M.mul_mem h1 hj)
    convert h2 using 1
    unfold cj
    group
  apply extract five hh
  have e : (cj a t⁻¹)^h = cj (a^h) t⁻¹ := by
    clear hh hp hz
    induction h with
    | zero => simp [cj]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      unfold cj
      group
  rwa [e]

/-- At the second marking the element tested for commutation has simply
been conjugated by the inverse of the centralizing multiplier. -/
theorem move_multiplier (a t m : G) (j h : ℕ) (ha : Commute a m) :
    cj (a^h * cj (a^h) (m*t)⁻¹) (a^j)⁻¹ =
      cj (cj (a^h * cj (a^h) t⁻¹) (a^j)⁻¹) m⁻¹ := by
  unfold cj
  rw [inv_inv,inv_inv,mul_inv_rev,inv_inv]
  calc
    _ = a^j * a^h * m * (t * a^h * t⁻¹) * m⁻¹ * (a^j)⁻¹ := by group
    _ = _ := by
      rw [mul_assoc (a^j) (a^h) m, (ha.pow_left h).eq, ← mul_assoc (a^j) m, (ha.pow_left j).eq,
          mul_assoc _ m⁻¹ (a^j)⁻¹, ((ha.pow_left j).inv_left.inv_right).symm.eq]
      group

/-- Only the partner blocks at w = v^(Y⁻¹) and m are needed. The hypotheses
on the blocks follow from finite nonidentity centralizers and finite_block.
The commuting condition follows because commuting pairs of finite order
generate finite subgroups. -/
theorem multiplier (five : ∀ x : G, x^5 = 1)
    (adj : ∀ u g : G, Small u (cj u g) → Small u g)
    (blocks : ∀ w : G, w ≠ 1 → ∃ M : Subgroup G, Finite M ∧
      (∀ z, Commute w z → z ∈ M) ∧ (∀ z, Small w z → z ∈ M))
    (v Y a t m : G) (j h : ℕ) (hh : 1 ≤ h ∧ h ≤ 4)
    (hm : m ≠ 1) (ha : Commute a m) (large : ¬Small a t)
    (first : diff v (R Y a t j) = diff v (R Y a t (j+h)))
    (second : diff v (R Y a (m*t) j) = diff v (R Y a (m*t) (j+h))) : v = 1 := by
  let w := cj v Y⁻¹
  let p := cj (a^h * cj (a^h) t⁻¹) (a^j)⁻¹
  have hp : Commute w p := (equal_iff v Y a t j h).mp first
  have hq : Commute w (cj p m⁻¹) := by
    have e := (equal_iff v Y a (m*t) j h).mp second
    rw [move_multiplier a t m j h ha] at e
    exact e
  by_contra hv
  have hw : w ≠ 1 := by
    intro he
    apply hv
    calc
      _ = cj w Y := by unfold w cj; group
      _ = 1 := by rw [he]; simp [cj]
  obtain ⟨U, fU, cu, _⟩ := blocks w hw
  have fpm := adj p m⁻¹ (inside fU (cu _ hp) (cu _ hq))
  have fmp : Small m p := by
    let L := closure ({p,m⁻¹} : Set G)
    have h : m⁻¹ ∈ L := subset_closure (by simp)
    exact inside (M := L) fpm (L.inv_mem_iff.mp h) (subset_closure (by simp))
  obtain ⟨M, fM, cm, sm⟩ := blocks m hm
  have am := cm _ ha.symm
  have fat := adj a t⁻¹ (inside fM am (undo five hh am (sm _ fmp)))
  let L := closure ({a,t⁻¹} : Set G)
  have ht : t⁻¹ ∈ L := subset_closure (by simp)
  exact large (inside (M := L) fat (subset_closure (by simp)) (L.inv_mem_iff.mp ht))

#print axioms extract
#print axioms move_multiplier
#print axioms multiplier
end ThreeShifts
