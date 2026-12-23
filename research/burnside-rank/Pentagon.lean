import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

/-!
# Four block tests on a pair of fifth-power loops

codex-2f29.  The action is on the right, and only the stated loops need
fix the base point. No normality of its stabilizer is assumed.
-/

namespace Wheel125.Pentagon

variable {G X : Type*} [Group G]

structure Action (G X : Type*) [Group G] where
  act : X → G → X
  one : ∀ p, act p 1 = p
  mul : ∀ p g h, act p (g*h) = act (act p g) h

/-- Subgroup of based powers, with the length restriction on the root. -/
def powers (len : G → ℕ) (r : ℕ) : Subgroup G :=
  Subgroup.closure ((fun w : G ↦ w ^ 5) '' {w | len w ≤ r})

namespace Action

variable (A : Action G X)

/-- The two blocks can be exchanged after the prefix g from the base p. -/
def test (p : X) (g w z : G) : Prop := A.act p (g*w) = A.act p (g*z)

theorem undo (p : X) (g : G) : A.act (A.act p g) g⁻¹ = p := by
  rw [← A.mul, mul_inv_cancel, A.one]

theorem cancel {p q : X} {g : G} (h : A.act p g = A.act q g) : p = q := by
  simpa only [A.undo] using congrArg (fun x ↦ A.act x g⁻¹) h

theorem test_iff (p : X) (g w z : G) :
    A.test p g w z ↔ A.act p (g * (w * z⁻¹) * g⁻¹) = p := by
  unfold test
  rw [← mul_assoc g, A.mul p (g*w*z⁻¹), A.mul p (g*w)]
  constructor
  · intro h
    rw [h, A.mul p g z, A.undo, A.undo]
  · intro h
    have e := A.cancel (h.trans (A.undo p g).symm)
    exact A.cancel (e.trans (A.undo (A.act p g) z).symm |>.trans
      (congrArg (fun x ↦ A.act x z⁻¹) (A.mul p g z).symm))

theorem reverse_test (p : X) (g w z : G)
    (h : A.test p (g*w⁻¹) w z) : A.test p g w⁻¹ z⁻¹ := by
  unfold test at *
  rw [inv_mul_cancel_right, A.mul p (g*w⁻¹) z] at h
  rw [A.mul p g z⁻¹, h, A.undo]

private theorem advance (p : X) (u w z v : G)
    (h₀ : A.test p u w z) (h₁ : A.test p (u*w*v*u) w z) :
    A.act p (u*w*v) = A.act p (u*z*v) ∧
    A.act p ((u*w*v)^2) = A.act p ((u*z*v)^2) := by
  have h : A.act p (u*w*v) = A.act p (u*z*v) := by
    rw [A.mul p (u*w), A.mul p (u*z), show A.act p (u*w) = A.act p (u*z) from h₀]
  refine ⟨h, ?_⟩
  have step : A.act p ((u*w*v)*(u*w*v)) = A.act p ((u*w*v)*(u*z*v)) := by
    rw [← mul_assoc _ (u*w), ← mul_assoc _ (u*z), ← mul_assoc _ u w, ← mul_assoc _ u z,
        A.mul p (u*w*v*u*w), A.mul p (u*w*v*u*z),
        show A.act p (u*w*v*u*w) = A.act p (u*w*v*u*z) from h₁]
  rw [pow_two, pow_two, step, A.mul p (u*w*v), h, ← A.mul]

private theorem wrap (p : X) (q : G) (close : A.act p (q^5) = p) :
    A.act p (q^3) = A.act p ((q⁻¹)^2) ∧ A.act p (q^4) = A.act p q⁻¹ := by
  constructor
  · rw [show q^3 = q^5 * (q⁻¹)^2 by group, A.mul, close]
  · rw [show q^4 = q^5 * q⁻¹ by group, A.mul, close]

private theorem modulo_five (p : X) (q : G) (close : A.act p (q^5) = p) (m : ℕ) :
    A.act p (q^m) = A.act p (q^(m%5)) := by
  have fixed (k : ℕ) : A.act p ((q^5)^k) = p := by
    induction k with
    | zero => rw [pow_zero, A.one]
    | succ k ih => rw [pow_succ, A.mul, ih, close]
  have e : q^m = (q^5)^(m/5) * q^(m%5) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e, A.mul, fixed]

/-- The first two forward and last two backward tests give all seam states
and every block replacement, including the middle one with j = 2. -/
theorem four_tests (p : X) (u w z v : G)
    (cw : A.act p ((u*w*v)^5) = p) (cz : A.act p ((u*z*v)^5) = p)
    (fw : A.test p u w z) (fw' : A.test p (u*w*v*u) w z)
    (bw : A.test p v⁻¹ w⁻¹ z⁻¹)
    (bw' : A.test p ((u*w*v)⁻¹*v⁻¹) w⁻¹ z⁻¹) :
    (∀ i : ℕ, A.act p ((u*w*v)^i) = A.act p ((u*z*v)^i)) ∧
    (∀ j : ℕ, A.test p ((u*w*v)^j*u) w z) := by
  obtain ⟨h₁,h₂⟩ := A.advance p u w z v fw fw'
  have iw : (u*w*v)⁻¹ = v⁻¹*w⁻¹*u⁻¹ := by group
  have iz : (u*z*v)⁻¹ = v⁻¹*z⁻¹*u⁻¹ := by group
  rw [iw] at bw'
  have back := A.advance p v⁻¹ w⁻¹ z⁻¹ u⁻¹ bw bw'
  rw [← iw, ← iz] at back
  have all_seams (i : ℕ) : A.act p ((u*w*v)^i) = A.act p ((u*z*v)^i) := by
    rw [A.modulo_five p _ cw, A.modulo_five p _ cz]
    have r : i%5 = 0 ∨ i%5 = 1 ∨ i%5 = 2 ∨ i%5 = 3 ∨ i%5 = 4 := by omega
    rcases r with r|r|r|r|r <;> rw [r]
    · simp
    · simpa only [pow_one] using h₁
    · exact h₂
    · rw [(A.wrap _ _ cw).1, (A.wrap _ _ cz).1, back.2]
    · rw [(A.wrap _ _ cw).2, (A.wrap _ _ cz).2, back.1]
  refine ⟨all_seams, fun j ↦ ?_⟩
  have e := all_seams (j+1)
  rw [pow_succ, pow_succ, A.mul, A.mul p ((u*z*v)^j), ← all_seams j,
      ← A.mul, ← A.mul] at e
  unfold test
  apply A.cancel (g := v)
  rw [← A.mul, ← A.mul, mul_assoc _ w v, mul_assoc _ z v,
      mul_assoc _ u (w*v), mul_assoc _ u (z*v),
      ← mul_assoc u w v, ← mul_assoc u z v]
  exact e

/-- For prefixes of radius 2n it suffices to test the forward exchange only.
The length budget concerns the decomposition of u w v. No length bound on
the second block is needed when closure of its fifth is supplied. -/
theorem radius (len : G → ℕ) (triangle : ∀ a b, len (a*b) ≤ len a + len b)
    (symm : ∀ a, len a⁻¹ = len a) (n : ℕ) (p : X) (u w z v : G)
    (budget : len u + len w + len v ≤ n)
    (cw : A.act p ((u*w*v)^5) = p) (cz : A.act p ((u*z*v)^5) = p)
    (local_test : ∀ g, len g ≤ 2*n → A.test p g w z) :
    (∀ i : ℕ, A.act p ((u*w*v)^i) = A.act p ((u*z*v)^i)) ∧
    (∀ j : ℕ, A.test p ((u*w*v)^j*u) w z) := by
  have short : len (u*w*v) ≤ n := by
    have := triangle u w
    have := triangle (u*w) v
    omega
  apply A.four_tests p u w z v cw cz
  · exact local_test u (by omega)
  · apply local_test
    have := triangle (u*w*v) u
    omega
  · apply A.reverse_test
    apply local_test
    have := triangle v⁻¹ w⁻¹
    rw [symm, symm] at this
    omega
  · apply A.reverse_test
    apply local_test
    have first := triangle (u*w*v)⁻¹ v⁻¹
    have second := triangle ((u*w*v)⁻¹*v⁻¹) w⁻¹
    rw [symm, symm] at first
    rw [symm w] at second
    omega

def stabilizer (p : X) : Subgroup G where
  carrier := {g | A.act p g = p}
  one_mem' := A.one p
  mul_mem' {g h} hg hh := by
    change A.act p g = p at hg
    change A.act p (g*h) = p
    rw [A.mul, hg]
    exact hh
  inv_mem' {g} hg := by
    have e := A.undo p g
    rw [show A.act p g = p from hg] at e
    exact e

/-- If every fifth with root length at most r + 2d closes at p, then
the entire subgroup of radius-r powers fixes all points at distance d. -/
theorem transport_powers (len : G → ℕ)
    (triangle : ∀ a b, len (a*b) ≤ len a + len b) (symm : ∀ a, len a⁻¹ = len a)
    (r d : ℕ) (p : X) (closed : ∀ q, len q ≤ r + 2*d → A.act p (q^5) = p)
    (g : G) (hg : len g ≤ d) :
    powers len r ≤ A.stabilizer (A.act p g) := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨q,hq,rfl⟩
  change len q ≤ r at hq
  have bound : len (g*q*g⁻¹) ≤ r+2*d := by
    have left := triangle g q
    have right := triangle (g*q) g⁻¹
    rw [symm] at right
    omega
  have e := closed _ bound
  rw [conj_pow, A.mul, A.mul] at e
  change A.act (A.act p g) (q^5) = A.act p g
  exact A.cancel (e.trans (A.undo p g).symm)

/-- A product of based fifths of radius r for w z⁻¹ gives all five
replacements with radius r + 4n. The two fifths need only close at p. -/
theorem from_powers (len : G → ℕ)
    (triangle : ∀ a b, len (a*b) ≤ len a + len b) (symm : ∀ a, len a⁻¹ = len a)
    (n r : ℕ) (p : X) (u w z v : G)
    (budget : len u + len w + len v ≤ n)
    (cw : A.act p ((u*w*v)^5) = p) (cz : A.act p ((u*z*v)^5) = p)
    (known : w*z⁻¹ ∈ powers len r)
    (closed : ∀ q, len q ≤ r+4*n → A.act p (q^5) = p) :
    (∀ i : ℕ, A.act p ((u*w*v)^i) = A.act p ((u*z*v)^i)) ∧
    (∀ j : ℕ, A.test p ((u*w*v)^j*u) w z) := by
  refine A.radius len triangle symm n p u w z v budget cw cz (fun g hg ↦ ?_)
  have h : A.act (A.act p g) (w*z⁻¹) = A.act p g :=
    A.transport_powers len triangle symm r (2*n) p
      (fun q hq ↦ closed q (by omega)) g hg known
  rw [A.test_iff, A.mul, A.mul, h, A.undo]

/-- With both decompositions of length at most n, the same ball gives
the two closures as well as the four local exchanges. -/
theorem fifth_exchange (len : G → ℕ)
    (triangle : ∀ a b, len (a*b) ≤ len a + len b) (symm : ∀ a, len a⁻¹ = len a)
    (n r : ℕ) (p : X) (u w z v : G)
    (bw : len u + len w + len v ≤ n) (bz : len u + len z + len v ≤ n)
    (known : w*z⁻¹ ∈ powers len r)
    (closed : ∀ q, len q ≤ r+4*n → A.act p (q^5) = p) :
    A.act p ((u*w*v)^2*u*w) = A.act p ((u*w*v)^2*u*z) := by
  have cost (x : G) (budget : len u + len x + len v ≤ n) : len (u*x*v) ≤ r+4*n := by
    have l := triangle u x
    have r' := triangle (u*x) v
    omega
  exact (A.from_powers len triangle symm n r p u w z v bw
    (closed _ (cost _ bw)) (closed _ (cost _ bz)) known closed).2 2

end Action

/-- Translation of subsets, used to realize any subgroup as the stabilizer
of a point without assuming it normal. -/
def subsets (G : Type*) [Group G] : Action G (Set G) where
  act S g := {x | x*g⁻¹ ∈ S}
  one S := by ext x; simp
  mul S g h := by ext x; simp [mul_inv_rev, mul_assoc]

theorem fixed_iff (L : Subgroup G) (g : G) :
    (subsets G).act (L : Set G) g = (L : Set G) ↔ g ∈ L := by
  constructor
  · intro h
    rw [← SetLike.mem_coe, ← h]
    change g*g⁻¹ ∈ L
    rw [mul_inv_cancel]
    exact L.one_mem
  · intro h
    ext x
    change x*g⁻¹ ∈ L ↔ x ∈ L
    exact L.mul_mem_cancel_right (L.inv_mem h)

/-- Direct membership form for the middle placement. -/
theorem middle_mem (len : G → ℕ)
    (triangle : ∀ a b, len (a*b) ≤ len a + len b) (symm : ∀ a, len a⁻¹ = len a)
    (n r : ℕ) (u w z v : G)
    (bw : len u + len w + len v ≤ n) (bz : len u + len z + len v ≤ n)
    (known : w*z⁻¹ ∈ powers len r) :
    ((u*w*v)^2*u) * (w*z⁻¹) * ((u*w*v)^2*u)⁻¹ ∈ powers len (r+4*n) := by
  let L := powers len (r+4*n)
  have closed (q : G) (hq : len q ≤ r+4*n) :
      (subsets G).act (L : Set G) (q^5) = (L : Set G) := by
    apply (fixed_iff L _).mpr
    exact Subgroup.subset_closure ⟨q,hq,rfl⟩
  apply (fixed_iff L _).mp
  apply ((subsets G).test_iff _ _ _ _).mp
  exact (subsets G).fifth_exchange len triangle symm n r (L : Set G) u w z v bw bz known closed

end Wheel125.Pentagon

#print axioms Wheel125.Pentagon.Action.four_tests
#print axioms Wheel125.Pentagon.Action.radius
#print axioms Wheel125.Pentagon.Action.transport_powers
#print axioms Wheel125.Pentagon.Action.from_powers
#print axioms Wheel125.Pentagon.Action.fifth_exchange
#print axioms Wheel125.Pentagon.middle_mem
