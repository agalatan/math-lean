-- codex-2f29
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Group

/-! A subgroup criterion under the indicated pentagons and reflection.
We use nonnegative powers as conjugators. In exponent five they include all powers. -/
namespace StarPhase
variable {G : Type*} [Group G]

def middle (p q r : G) : Subgroup G := Subgroup.closure {p,q,r}

def sweep (x p q r : G) : Subgroup G :=
  Subgroup.closure {g | ∃ (n : ℕ) (u : G), u ∈ ({p,q,r} : Set G) ∧ x^n * u * (x^n)⁻¹ = g}

private theorem stable {p q r : G} (f : G →* G)
    (a : f p ∈ middle p q r) (b : f q ∈ middle p q r) (c : f r ∈ middle p q r)
    {g : G} (h : g ∈ middle p q r) : f g ∈ middle p q r := by
  unfold middle at h
  induction h using Subgroup.closure_induction with
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul _ _ _ _ i j => rw [map_mul]; exact Subgroup.mul_mem _ i j
  | inv _ _ i => rw [map_inv]; exact Subgroup.inv_mem _ i
  | mem u hu =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl <;> assumption

theorem middle_le (x p q r : G) : middle p q r ≤ sweep x p q r := by
  apply (Subgroup.closure_le _).mpr
  intro g h
  apply Subgroup.subset_closure
  exact ⟨0, g, h, by simp⟩

/-- Two pentagons and the reflection reduce equality of subgroups to one membership. -/
theorem middle_eq_iff {x p q r s : G} (σ : G →* G)
    (fwd : x * p * q * r * s = 1) (rev : s * r * q * p * x = 1)
    (sx : σ x = s⁻¹) (sp : σ p = r⁻¹) (sq : σ q = q⁻¹) (sr : σ r = p⁻¹) :
    middle p q r = sweep x p q r ↔ x * r * x⁻¹ ∈ middle p q r := by
  constructor
  · intro h
    rw [h]
    apply Subgroup.subset_closure
    exact ⟨1,r,by simp,by simp⟩
  intro hy
  let K := middle p q r
  have hp : p ∈ K := Subgroup.subset_closure (by simp)
  have hq : q ∈ K := Subgroup.subset_closure (by simp)
  have hr : r ∈ K := Subgroup.subset_closure (by simp)
  have hz : r*q*p ∈ K := K.mul_mem (K.mul_mem hr hq) hp
  have e : s⁻¹ = r*q*p*x := by
    have e' : s * (r*q*p*x) = 1 := by simpa only [mul_assoc] using rev
    exact inv_eq_of_mul_eq_one_right e'
  have a : x*p*q*r = r*q*p*x := (eq_inv_of_mul_eq_one_left fwd).trans e
  have hb : x*p*x⁻¹ ∈ K := by
    have m := stable σ (p := p) (q := q) (r := r)
      (by rw [sp]; exact K.inv_mem hr) (by rw [sq]; exact K.inv_mem hq)
      (by rw [sr]; exact K.inv_mem hp) hy
    rw [map_mul, map_mul, map_inv, sx, sr, e] at m
    convert K.mul_mem (K.mul_mem (K.inv_mem hz) (K.inv_mem m)) hz using 1
    group
  have hc : x*q*x⁻¹ ∈ K := by
    have ar : x*p*q*r*x⁻¹ = r*q*p := by rw [a, mul_inv_cancel_right]
    have m := K.mul_mem (K.mul_mem (K.inv_mem hb) hz) (K.inv_mem hy)
    rw [← ar] at m
    convert m using 1
    group
  refine le_antisymm (middle_le x p q r) ((Subgroup.closure_le _).mpr ?_)
  rintro _ ⟨n,u,hu,rfl⟩
  change x^n * u * (x^n)⁻¹ ∈ K
  induction n with
  | zero => simpa using (show u ∈ K from Subgroup.subset_closure hu)
  | succ n ih =>
    have m := stable (MulAut.conj x).toMonoidHom (p := p) (q := q) (r := r) hb hc hy ih
    change x * (x^n * u * (x^n)⁻¹) * x⁻¹ ∈ K at m
    simpa only [pow_succ', mul_inv_rev, mul_assoc] using m

#print axioms StarPhase.middle_eq_iff
end StarPhase
