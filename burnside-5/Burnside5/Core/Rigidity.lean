-- Burnside5/Core/Rigidity.lean
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Tactic.Group

/-!
The two changes of root used to remove pure fifth-power coordinates.
These are identities in arbitrary groups, with integer shifts of either sign.
All products of conjugates are ordered by increasing index.
-/
namespace Burnside.Rigidity

variable {G : Type*} [Group G]

/-- Raise the old root to a power congruent to one modulo five.
The last fifth power compensates exactly for this change. -/
theorem longitudinal (R : G) (q : ℤ) :
    R ^ 5 = (R ^ (1 + 5 * q)) ^ 5 * (R ^ (-5 * q)) ^ 5 := by
  group

/-- Undo the longitudinal correction. -/
theorem longitudinal_inverse (R : G) (q : ℤ) :
    (R ^ (1 + 5 * q)) ^ 5 = R ^ 5 * (R ^ (5 * q)) ^ 5 := by
  group

/-- The factor compensating for the longitudinal change is a 25th power. -/
theorem longitudinal_correction (R : G) (q : ℤ) :
    (R ^ (-5 * q)) ^ 5 = R ^ (-25 * q) := by
  group

/-- The roots conjugated by the first n positive powers of U. -/
def transferredRoots (U x : G) (t : ℤ) (n : ℕ) : List G :=
  (List.range n).map (fun i => U ^ (i + 1) * x ^ t * (U ^ (i + 1))⁻¹)

theorem transferredRoots_length (U x : G) (t : ℤ) (n : ℕ) :
    (transferredRoots U x t n).length = n := by
  simp [transferredRoots]

/-- The ordered product of the fifth powers of the transferred roots. -/
def transferProduct (U x : G) (t : ℤ) (n : ℕ) : G :=
  ((transferredRoots U x t n).map (fun g => g ^ 5)).prod

/-- The telescoping identity also holds for any number of rows. -/
theorem transfer_product (U x : G) (t : ℤ) (n : ℕ) :
    (U * x ^ (5 * t)) ^ n = transferProduct U x t n * U ^ n := by
  have ht : (x ^ t) ^ 5 = x ^ (5 * t) := by group
  induction n with
  | zero => simp [transferProduct, transferredRoots]
  | succ n ih =>
    have step : transferProduct U x t (n + 1) =
        transferProduct U x t n * (U ^ (n + 1) * x ^ (5 * t) * (U ^ (n + 1))⁻¹) := by
      simp only [transferProduct, transferredRoots, List.range_succ, List.map_append,
        List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil,
        mul_one, conj_pow, ht]
    rw [pow_succ, ih, step, mul_assoc (transferProduct U x t n) _ (U ^ (n + 1)),
      inv_mul_cancel_right, pow_succ, mul_assoc, mul_assoc]

/-- Transfer a transverse discrepancy to five conjugates of horizontal roots. -/
theorem transverse (U x : G) (t : ℤ) :
    (U * x ^ (5 * t)) ^ 5 = transferProduct U x t 5 * U ^ 5 :=
  transfer_product U x t 5

/-- Apply the transfer with the opposite shift to recover the original root. -/
theorem transverse_inverse (U x : G) (t : ℤ) :
    U ^ 5 = transferProduct (U * x ^ (5 * t)) x (-t) 5 * (U * x ^ (5 * t)) ^ 5 := by
  rw [← transverse]
  simp [mul_neg, zpow_neg, mul_assoc]

/-- Inserting both changes at the same position in the product. -/
theorem transfer (R x : G) (q t : ℤ) :
    let U := R ^ (1 + 5 * q) * x ^ (-5 * t)
    R ^ 5 = transferProduct U x t 5 * U ^ 5 * (R ^ (-5 * q)) ^ 5 := by
  dsimp only
  rw [← transverse, neg_mul, zpow_neg, inv_mul_cancel_right]
  exact longitudinal R q

/-- Recover the shifted factor from the old factor without assuming that
powering by a number congruent to one modulo five is an automorphism. -/
theorem transfer_inverse (R x : G) (q t : ℤ) :
    let U := R ^ (1 + 5 * q) * x ^ (-5 * t)
    U ^ 5 = (transferProduct U x t 5)⁻¹ * R ^ 5 * (R ^ (5 * q)) ^ 5 := by
  dsimp only
  rw [mul_assoc, ← longitudinal_inverse]
  have h := transverse (R ^ (1 + 5 * q) * x ^ (-5 * t)) x t
  rw [neg_mul, zpow_neg, inv_mul_cancel_right] at h
  rw [neg_mul, zpow_neg, h, inv_mul_cancel_left]

/-- At zero transverse shift all five compensating factors may be omitted. -/
theorem transferProduct_zero (U x : G) (n : ℕ) :
    transferProduct U x 0 n = 1 := by
  apply mul_right_cancel (b := U ^ n)
  rw [← transfer_product]
  simp

end Burnside.Rigidity

namespace Burnside.Rigidity
abbrev K := ZMod 5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def mu (A B r s t : K) := 2+B-A-t+3*(r-s)
def nu (B p q : K) := 3*(1+B+p+q)
def distinguished (k m n : K) := m+n+3*k^2+k+2

theorem scalar_identity (A B p q r s t : K) :
    distinguished (A+B) (mu A B r s t) (nu B p q) =
      2 + 3*(A+B)^2 - 2*(p+q) - (t+3*(s-r)) := by
  unfold distinguished mu nu
  grind

/-- After quotienting by the three cubic translations. -/
theorem normalized_mu (A B r s t : K) :
    mu A B r s t = 0 ↔ t+3*(s-r)=2+B-A := by
  unfold mu
  grind

/-- The five nonhorizontal representatives in the order of the calculation. -/
def five (a b c d e : K) (i : Fin 5) : K :=
  match i with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

def alpha : Fin 5 → K := five (1) (1) (0) (1) (1)
def beta : Fin 5 → K := five (1) (-1) (1) (2) (-2)
def invBeta : Fin 5 → K := five (1) (-1) (1) (3) (-3)
def slope (i : Fin 5) : K := alpha i * invBeta i

theorem inverse_beta : ∀ i, beta i * invBeta i = 1 := by decide
theorem slope_distinct : ∀ i j, slope i = slope j → i=j := by decide

def quad (A B : K) : Fin 5 → K := five (A) (B) (3-2*A+2*B) (-A+2*B) (2*A-B)
def cubB (A B r s t : K) : Fin 5 → K :=
  five (r) (s) (t) (2-A+B+2*r+4*s+4*t) (-2+A-B+4*r+2*s+t)
def cubC (A B p q : K) : Fin 5 → K :=
  five (p) (q) (2*B+3*p+2*q) (1+2*A+3*B+4*p+2*q) (1+2*A+3*B+2*p+4*q)

def u (A B : K) (i : Fin 5) :=
  quad A B i * invBeta i + 3 * alpha i
def v (A B r s t : K) (i : Fin 5) :=
  (cubB A B r s t i + 3*(alpha i)^2*beta i +
    3*(alpha i-1)*quad A B i) * invBeta i
def w (A B p q : K) (i : Fin 5) :=
  (cubC A B p q i + 3*alpha i*(beta i)^2 +
    3*(1-beta i)*quad A B i) * invBeta i

theorem interpolation (A B p q r s t : K) (i : Fin 5) :
    u A B i = u A B 2 + 3*(A+B)*slope i ∧
    v A B r s t i = v A B r s t 2 +
      3*(v A B r s t 0 - v A B r s t 1)*slope i +
      mu A B r s t * slope i ^ 2 ∧
    w A B p q i = w A B p q 2 + nu B p q * slope i := by
  fin_cases i <;>
    simp [five,u,v,w,quad,cubB,cubC,slope,alpha,beta,invBeta,mu,nu] <;> grind

/-- The three rows of the complete-agreement table, in intrinsic coordinates. -/
def flat (k m n : K) : Prop :=
  (k=1 ∧ m=3 ∧ n=1) ∨ (k=3 ∧ m=1 ∧ n=2) ∨ (k=4 ∧ m=1 ∧ n=0)

theorem flat_properties (k m n : K) (h : flat k m n) :
    m ≠ 0 ∧ distinguished k m n = 0 := by
  rcases h with (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> decide

theorem flat_table (A B p q r s t : K) :
    flat (A+B) (mu A B r s t) (nu B p q) ↔
      p+q=A ∧ ((A+B=1 ∧ t+3*(s-r)=3*A) ∨
      (A+B=3 ∧ t+3*(s-r)=3*A+4) ∨ (A+B=4 ∧ t+3*(s-r)=3*A)) := by
  unfold flat mu nu
  grind

/-- In a system L(x)+∑ hᵢ Qᵢ(x)=0, every solution survives elimination
of any common annihilator of the Qᵢ on the current affine set. -/
theorem project {X V W I : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] [Fintype I] (L : X → V) (Q : I → X → V)
    (h : I → K) (S : Set X) (p : V →ₗ[K] W)
    (ann : ∀ i x, x ∈ S → p (Q i x) = 0)
    {x : X} (hx : x ∈ S) (eq : L x + (∑ i, h i • Q i x) = 0) : p (L x) = 0 := by
  have he := congrArg p eq
  simpa [map_sum, map_smul, fun i => ann i x hx] using he

/-- Adding a direction in the common kernel changes only the linear term. -/
theorem kernel_shift {V W I : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] [Fintype I] (L : V →ₗ[K] W)
    (Q : I → V →ₗ[K] W) (h : I → K) (x y : V) (hy : ∀ i, Q i y = 0) :
    L (x+y) + (∑ i, h i • Q i (x+y)) =
    (L x + (∑ i, h i • Q i x)) + L y := by
  simp [hy,add_right_comm]


/-- The two scalar equations left after interpolation, with denominators cleared. -/
def quartic (k m D τ z e h : K) : Prop :=
  τ*z*(2*e-z-k*m) = m*(D-τ) ∧ z*h=0

theorem quartic_zero (k m D τ e h : K) (hm : m ≠ 0) :
    quartic k m D τ 0 e h ↔ D=τ := by
  simp [quartic,hm,sub_eq_zero]

theorem quartic_nonzero (k m D τ z e h : K) (ht : τ ≠ 0) (hz : z ≠ 0) :
    quartic k m D τ z e h ↔
      e = 3*(z+k*m+m*(D-τ)/(τ*z)) ∧ h=0 := by
  unfold quartic
  have he : τ*z*(2*e-z-k*m) = m*(D-τ) ↔
      2*e-z-k*m = m*(D-τ)/(τ*z) := by
    rw [eq_div_iff (mul_ne_zero ht hz), mul_comm (τ*z)]
  rw [he, mul_eq_zero]
  generalize m*(D-τ)/(τ*z) = y
  grind

/-- At fixed nonzero τ the quartic fibres with z nonzero are graphs. -/
theorem quartic_unique (k m D τ z : K) (ht : τ ≠ 0) (hz : z ≠ 0) :
    ∃! v : K × K, quartic k m D τ z v.1 v.2 := by
  refine ⟨(3*(z+k*m+m*(D-τ)/(τ*z)),0), ?_, ?_⟩
  · exact (quartic_nonzero _ _ _ _ _ _ _ ht hz).mpr ⟨rfl,rfl⟩
  · intro y hy
    exact Prod.ext ((quartic_nonzero _ _ _ _ _ _ _ ht hz).mp hy).1
      ((quartic_nonzero _ _ _ _ _ _ _ ht hz).mp hy).2

theorem distinguished_bijective (k m : K) : Function.Bijective (distinguished k m) := by
  constructor
  · intro x y he
    unfold distinguished at he
    grind
  · intro a
    refine ⟨a-m-3*k^2-k-2, ?_⟩
    unfold distinguished
    ring

/-- Abstract exactness of removing the common kernel from the quartic system. -/
theorem kernel_iff {V W I : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] [Fintype I] (L : V →ₗ[K] W)
    (Q : I → V →ₗ[K] W) (h : I → K) (x : V) (N : Submodule K V)
    (hN : ∀ y ∈ N, ∀ i, Q i y = 0) :
    (∃ y ∈ N, L (x+y) + (∑ i, h i • Q i (x+y)) = 0) ↔
    -(L x + (∑ i, h i • Q i x)) ∈ N.map L := by
  constructor
  · rintro ⟨y,hy,eq⟩
    rw [kernel_shift L Q h x y (hN y hy)] at eq
    exact ⟨y,hy,eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact eq)⟩
  · rintro ⟨y,hy,eq⟩
    exact ⟨y,hy,by rw [kernel_shift L Q h x y (hN y hy),eq,add_neg_cancel]⟩

/-- On a nonzero line the old v coefficient is 3. A genuine quadratic
can take that value on at most two such lines. -/
theorem two_nonzero (c b m i j l : K) (hm : m ≠ 0)
    (hi : c+b*i+m*i^2=3) (hj : c+b*j+m*j^2=3) (hl : c+b*l+m*l^2=3) :
    i=j ∨ i=l ∨ j=l := by
  by_contra! h
  have vanish : m*(i-j)*(i-l)*(j-l) = 0 := by grind
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hm (sub_ne_zero.mpr h.1))
    (sub_ne_zero.mpr h.2.1)) (sub_ne_zero.mpr h.2.2) vanish

/-- Two preserved nonzero sites and the origin determine the leading data. -/
theorem closest (b m n i j : K) (hi : i ≠ 0) (hj : j ≠ 0) (hne : i ≠ j)
    (vi : 1+b*i+m*i^2=3) (vj : 1+b*j+m*j^2=3)
    (wi : n*i=3*i^3) (wj : n*j=3*j^3) :
    i = -j ∧ b=0 ∧ m*i^2=2 ∧ n=3*i^2 := by
  have h1 : n = 3*i^2 := mul_right_cancel₀ hi (by grind)
  have h2 : n = 3*j^2 := mul_right_cancel₀ hj (by grind)
  have h3 : i+j=0 := by
    apply (mul_eq_zero.mp (show (i-j)*(i+j)=0 by grind)).resolve_left
    exact sub_ne_zero.mpr hne
  have hb : b=0 := by
    apply (mul_eq_zero.mp (show (i-j)*b=0 by grind)).resolve_left
    exact sub_ne_zero.mpr hne
  exact ⟨eq_neg_of_add_eq_zero_left h3,hb,by grind,h1⟩
theorem totals :
    (3*5^4 + 5^2*4*5^4*4 = 251875) ∧
    (3*5^4 * 5^15 + 5^2*4*5^4*4 * (4*5^7) + 5*4*4*5^4 * 5^9 =
      57396240234375) := by decide

end Burnside.Rigidity
#print axioms Burnside.Rigidity.transfer
#print axioms Burnside.Rigidity.interpolation
#print axioms Burnside.Rigidity.flat_table
#print axioms Burnside.Rigidity.project
#print axioms Burnside.Rigidity.kernel_shift
#print axioms Burnside.Rigidity.kernel_iff
#print axioms Burnside.Rigidity.quartic_unique
#print axioms Burnside.Rigidity.closest
