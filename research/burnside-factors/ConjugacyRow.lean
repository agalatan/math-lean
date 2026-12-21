-- codex-8e3d, #361
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Tactic.Group

/-!
The common centralizer of two consecutive entries of a conjugacy row
normalizes the centralizer of the entire row. In the commuting case the
orbit under arbitrary mixtures of steps with the same two neighbors
generates an abelian subgroup.
-/

namespace ConjugacyRow

variable {G : Type*} [Group G]

def c (x s : G) : G := s⁻¹ * x * s

private theorem comp (x s t : G) : c (c x s) t = c x (s*t) := by
  unfold c
  group

private theorem undo (x s : G) : c (c x s) s⁻¹ = x := by
  unfold c
  group

private theorem flip {x s : G} (h : c x s = x) : c x s⁻¹ = x := by
  exact (congrArg (fun v => c v s⁻¹) h).symm.trans (undo x s)

private theorem symmFix {x s : G} (h : c x s = x) : c s x = s := by
  calc
    c s x = x⁻¹ * s * c x s := by rw [h]; rfl
    _ = s := by unfold c; group

def Pair (x t h : G) : Prop := c x h = x ∧ c (c x t) h = c x t

def Whole (x t h : G) : Prop :=
  Pair x t h ∧ c (c x t⁻¹) h = c x t⁻¹ ∧
  c (c (c x t) t) h = c (c x t) t ∧ c (c (c x t⁻¹) t⁻¹) h = c (c x t⁻¹) t⁻¹

variable (five : ∀ s : G, s^5 = 1) {x t h k : G}

include five

private theorem norm (x t : G) :
    x * c x t * c (c x t) t * c (c x t⁻¹) t⁻¹ * c x t⁻¹ = 1 := by
  calc
    _ = (x*t⁻¹)^3 * t^5 * (x*t⁻¹)^2 := by
      simp only [c, pow_succ, pow_zero]
      group
    _ = 1 := by rw [five t, mul_one, ← pow_add]; exact five _

private theorem product (e : Pair x t h) :
    c (c (c x t) t) h * c (c (c x t⁻¹) h⁻¹) t⁻¹ =
    c (c x t) t * c (c x t⁻¹) t⁻¹ := by
  have a : c x (t*h) = c x t := by rw [← comp, e.2]
  have b : c x (t*h)⁻¹ = c x t⁻¹ := by rw [mul_inv_rev, ← comp, flip e.1]
  have p := norm five x (t*h)
  rw [a, b, ← comp (c x t) t h, mul_inv_rev, ← comp (c x t⁻¹) h⁻¹ t⁻¹] at p
  have q := norm five x t
  rw [mul_assoc (x * c x t)] at p q
  exact mul_left_cancel (mul_right_cancel (p.trans q.symm))

/-- The two remaining positions have the same stabilizer inside the pair. -/
theorem whole_of_three (e : Pair x t h) (b : c (c x t⁻¹) h = c x t⁻¹) :
    Whole x t h := by
  have p := product five e
  rw [flip b] at p
  have a := mul_right_cancel p
  have n := norm five x t
  have f := congrArg (fun z => c z h) n
  have dist (u v : G) : c (u*v) h = c u h * c v h := by unfold c; group
  simp only [dist, e.1, e.2, a, b, show c (1 : G) h = 1 by unfold c; group] at f
  exact ⟨e, b, a, mul_left_cancel (mul_right_cancel (f.trans n.symm))⟩

/-- No commutation between the row entries is needed here. -/
theorem normalize (e : Pair x t h) (z : Whole x t k) : Whole x t (c k h) := by
  have keep (v : G) (a : c v h = v) (b : c v k = v) : c v (c k h) = v := by
    calc
      _ = c (c (c v h⁻¹) k) h := by unfold c; group
      _ = v := by rw [flip a, b, a]
  apply whole_of_three five ⟨keep _ e.1 z.1.1, keep _ e.2 z.1.2⟩
  have u : Pair x t (k*h) :=
    ⟨by rw [← comp, z.1.1, e.1], by rw [← comp, z.1.2, e.2]⟩
  have p := (product five u).trans (product five e).symm
  rw [← comp (c (c x t) t) k h, z.2.2.1, mul_inv_rev] at p
  have q := mul_left_cancel p
  have r := congrArg (fun v => c v (t⁻¹)⁻¹) q
  simp only [undo] at r
  have s := congrArg (fun v => c v h) r
  change c (c (c x t⁻¹) (h⁻¹ * k⁻¹)) h = c (c (c x t⁻¹) h⁻¹) h at s
  rw [comp, show h⁻¹ * k⁻¹ * h = (c k h)⁻¹ by unfold c; group] at s
  have f : c (c x t⁻¹) (c k h)⁻¹ = c x t⁻¹ := by
    exact s.trans (by unfold c; group)
  simpa only [inv_inv] using flip f

private theorem rotate (z : Whole x t k) : Whole x t (c k t) := by
  have move (v : G) (a : c (c v t⁻¹) k = c v t⁻¹) : c v (c k t) = v := by
    calc
      _ = c (c (c v t⁻¹) k) t := by unfold c; group
      _ = v := by rw [a]; unfold c; group
  exact whole_of_three five
    ⟨move _ z.2.1, move _ (by rw [undo, z.1.1])⟩ (move _ z.2.2.2)

/-- A new step has the same two neighbors as t. -/
def Steps (x t : G) : Set G := {s | c x s = c x t ∧ c x s⁻¹ = c x t⁻¹}

private theorem stable {u : G} (hu : u ∈ Subgroup.closure (Steps x t))
    (z : Whole x t k) : Whole x t (c k u) := by
  suffices ∀ v ∈ Subgroup.closure (Steps x t), ∀ r, Whole x t r → Whole x t (c r v) from
    this u hu k z
  intro v hv
  induction hv using Subgroup.closure_induction with
  | mem s hs =>
    change c x s = c x t ∧ c x s⁻¹ = c x t⁻¹ at hs
    have e : Pair x t (t⁻¹*s) := by
      constructor
      · rw [← comp, ← hs.2]; unfold c; group
      · rw [← comp, undo, hs.1]
    intro r hr
    simpa only [comp, mul_inv_cancel_left] using normalize five e (rotate five hr)
  | one =>
    intro r hr
    rwa [show c r 1 = r by unfold c; group]
  | mul u v _ _ a b =>
    intro r hr
    rw [← comp]
    exact b _ (a _ hr)
  | inv v _ a =>
    intro r hr
    have f : v * v * v * v = v⁻¹ := by
      calc
        _ = v^5 * v⁻¹ := by simp only [pow_succ, pow_zero]; group
        _ = _ := by rw [five, one_mul]
    simpa only [comp, f] using a _ (a _ (a _ (a _ hr)))

/-- All pairs of conjugates commute, with words of unrestricted length in
steps and their inverses. The original property only concerns x and x^t. -/
theorem mixed {u v : G} (e : c (c x t) x = c x t)
    (hu : u ∈ Subgroup.closure (Steps x t)) (hv : v ∈ Subgroup.closure (Steps x t)) :
    Commute (c x u) (c x v) := by
  have b : c (c x t⁻¹) x = c x t⁻¹ := by
    calc
      _ = c (c x (c x t)) t⁻¹ := by unfold c; group
      _ = _ := by rw [symmFix e]
  have z : Whole x t x := whole_of_three five ⟨by unfold c; group, e⟩ b
  have r := (stable five (Subgroup.mul_mem _ hv (Subgroup.inv_mem _ hu)) z).1.1
  change c x u * c x v = c x v * c x u
  calc
    _ = c x v * c (c x (c x (v*u⁻¹))) u := by unfold c; group
    _ = _ := by rw [r]

/-- Application to the twisted shift. The action hypotheses are explicit,
including fixedness at each of the two opposite neighbors. -/
theorem twisted {u v : G} (θ : G →* G)
    (power : ∀ r, θ^[5] r = x * r * x⁻¹)
    (fixed : θ x = x) (next : θ (c x t) = c x t) (prev : θ (c x t⁻¹) = c x t⁻¹)
    (hu : u ∈ Subgroup.closure (Set.range fun i : ℕ => θ^[i] t))
    (hv : v ∈ Subgroup.closure (Set.range fun i : ℕ => θ^[i] t)) :
    Commute (c x u) (c x v) := by
  have e : c (c x t) x = c x t := by
    have q := (power (c x t)).symm.trans (Function.iterate_fixed next 5)
    calc
      _ = x⁻¹ * (x * c x t * x⁻¹) * x := by rw [q]; rfl
      _ = _ := by group
  have le : Subgroup.closure (Set.range fun i : ℕ => θ^[i] t) ≤
      Subgroup.closure (Steps x t) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    apply Subgroup.subset_closure
    change c x (θ^[i] t) = c x t ∧ c x (θ^[i] t)⁻¹ = c x t⁻¹
    induction i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i ih =>
      have f (a : G) : θ (c x a) = c x (θ a) := by
        simp only [c, map_mul, map_inv, fixed]
      rw [Function.iterate_succ_apply', ← f, ih.1, next, ← map_inv, ← f, ih.2, prev]
      exact ⟨rfl, rfl⟩
  exact mixed five e (le hu) (le hv)

end ConjugacyRow

#print axioms ConjugacyRow.whole_of_three
#print axioms ConjugacyRow.normalize
#print axioms ConjugacyRow.mixed
#print axioms ConjugacyRow.twisted
