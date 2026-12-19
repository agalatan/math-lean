-- group-betti/GroupBetti/Statement.lean
import GroupBetti.Statement.Cohomology
import GroupBetti.Statement.Coupling
import GroupBetti.Statement.Decay
import GroupBetti.Statement.Length
import GroupBetti.Statement.StrongLimit
import GroupBetti.Statement.Expansion
import GroupBetti.Statement.FreeBurnside
import GroupBetti.Statement.FreeHaar
import GroupBetti.Statement.TorsionExamples
import GroupBetti.Statement.Groups
import GroupBetti.Statement.Hilbert
import GroupBetti.Statement.Walk
import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Torsion
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Mixed equations and ordinary laws

The group in the two probability bounds is the group in which the
equations are evaluated. The main results take it to be the FC quotient.
A letter in MW.Avoid has a coefficient, a variable index and a sign.
The last coefficient is separate. The forbidden event is a union over all
nonempty reduced variable spellings, before taking its probability.
-/

noncomputable section
namespace GroupBetti
open MW MW.Overlap Real Hilbert Burnside
open scoped ENNReal
open scoped Classical
variable {G Ω : Type*} [Group G] [Fintype Ω]

/-- Words of radius at most T in the step alphabet and its inverses. -/
def MW.wordBall (step : Ω → G) (T : ℕ) : Set G :=
  {u | ∃ l : List G, l.prod = u ∧ l.length ≤ T ∧
    ∀ x ∈ l, ∃ i : Ω, x = step i ∨ x = (step i)⁻¹}

def failure (μ : Law Ω) (step : Ω → G) (n k D : ℕ) (A : Set G) : ℝ :=
  ((μ.iid (Fin n)).iid (Fin k)).pr
    (fun ω => ¬Avoid (fun i => walk step (ω i) n) A D)

/-- The coefficient radius applies separately at each occurrence. -/
def ExponentialAvoidance (μ : Law Ω) (step : Ω → G) : Prop :=
  ∃ α c C : ℝ, 0 < α ∧ 0 < c ∧ 0 < C ∧ ∀ n k : ℕ, (k:ℝ) ≤ exp (α*n) →
    GroupBetti.failure μ step n k ⌊exp (α*n)⌋₊ (MW.wordBall step ⌊α*n⌋₊) ≤ C*exp (-(c*n))

def DictionaryEstimate (μ : Law Ω) (step : Ω → G) (θ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n k D T : ℕ) (A : Finset G),
    (A : Set G) ⊆ MW.wordBall step T →
    GroupBetti.failure μ step n k D A ≤
      C * ((2+n+k+D+A.card+T : ℕ) : ℝ)^C * exp (-(c*(n:ℝ)^θ))

def OrdinaryLaw (G : Type*) [Group G] {I : Type*} (w : FreeGroup I) : Prop :=
  w ≠ 1 ∧ ∀ X : I → G, FreeGroup.lift X w = 1

/-- The nonvanishing predicate is intrinsic to the group. -/
def TraceIndependenceClaim (S T : Finset G) : Prop :=
  (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
  (∀ t ∈ T, t⁻¹ ∈ T) → Subgroup.closure (T : Set G) = ⊤ →
  (0 < harmonicTrace S ↔ 0 < harmonicTrace T)

/-- No uniform bound on element orders is assumed at the endpoint. -/
def TorsionClaim (G : Type*) [Group G] : Prop :=
  IsMulTorsion G → Subsingleton (ReducedLp G 1)

/-- A positive common exponent gives vanishing at every finite exponent. -/
def BoundedExponentClaim (G : Type*) [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) : Prop :=
  1 ≤ p.toReal → 0 < m → (∀ g : G, g ^ m = 1) → Subsingleton (ReducedLp G p)

variable [DecidableEq G]

/-- Exponential simultaneous avoidance from positive harmonic projection trace. -/
def TraceClaim (μ : Law Ω) (step : Ω → G) [Group.FG G] : Prop :=
  0 < chosenTrace G → Generates μ step → (∀ i, 0 < μ.w i) →
    (FC.centre G : Set G).Finite ∧ (∀ x : FC.Q G, x ≠ 1 → (FC.orbit x).Infinite) ∧
      ExponentialAvoidance μ (FC.proj G ∘ step)

/-- Exponential avoidance up to the Hilbert exponent. -/
def MixedWordsClaim (μ : Law Ω) (step : Ω → G) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  1 ≤ p.toReal → p.toReal ≤ 2 → Nontrivial (ReducedLp G p) →
    (1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) → Generates μ step → (∀ i, 0 < μ.w i) →
    (FC.centre G : Set G).Finite ∧ (∀ x : FC.Q G, x ≠ 1 → (FC.orbit x).Infinite) ∧
      ExponentialAvoidance μ (FC.proj G ∘ step)

/-- Positive lower bounds on p.toReal also exclude p = ∞. -/
def DictionaryClaim (μ : Law Ω) (step : Ω → G) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  1 ≤ p.toReal → Nontrivial (ReducedLp G p) → Generates μ step → (∀ i, 0 < μ.w i) →
    (1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) →
    (FC.centre G : Set G).Finite ∧ (∀ x : FC.Q G, x ≠ 1 → (FC.orbit x).Infinite) ∧
      DictionaryEstimate μ (FC.proj G ∘ step) (theta G)

/-- No cardinality or finite generation hypothesis on the group. -/
def LawClaim (G : Type*) [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)] {I : Type*}
    [Fintype I] (w : FreeGroup I) : Prop :=
  1 ≤ p.toReal → (1 < p.toReal ∨ ¬(Infinite G ∧ Group.IsVirtuallyCyclic G)) → OrdinaryLaw G w →
    Subsingleton (ReducedLp G p)

/-- The full free Burnside group, without a residual finiteness hypothesis. -/
def BurnsideClaim (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  1 ≤ p.toReal → Subsingleton (ReducedLp (FreeBurnside 2 5) p)

/-- Theorem C, including the free limit in each nonscalar algebra.
In the random case the conull set precedes the choice of all coefficients. -/
def RigidityClaim.{u,v} (G : Type u) [Group G] [Countable G]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : Subgroup G) [K.Normal] : Prop :=
  K ≠ ⊥ → 1 ≤ p.toReal → Nontrivial (ReducedLp G p) →
    (1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G) →
    (∀ g : G, g ≠ 1 → (FC.orbit g).Infinite) →
    (∀ N : VonNeumannAlgebra (VN.V G), N ≤ VN.groupVN (⊤ : Subgroup G) → VN.Stable K N →
      VN.FixedRigidity K N ∧ (N ≠ VN.groupVN (⊥ : Subgroup G) →
        VN.ScalarCommutant N ∧ VN.HasFreeHaarLimit N)) ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure P] (B : VN.RandomVN G P K),
        ∀ᵐ ω ∂P, (∃! J : Subgroup G, B.N ω = VN.groupVN J) ∧
          (B.N ω ≠ VN.groupVN (⊥ : Subgroup G) →
            VN.ScalarCommutant (B.N ω) ∧ VN.HasFreeHaarLimit (B.N ω))

end GroupBetti
