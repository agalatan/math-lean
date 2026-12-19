-- burnside-5/Burnside5/MainResult.lean
import Burnside5.Tools.BasisReflection
import Burnside5.Core.BalancedExamples
import Burnside5.Core.Backwards
import Burnside5.Core.BackwardsFour
import Burnside5.Core.BackwardsNorm
import Burnside5.Core.BracketVectors
import Burnside5.Core.Cascade
import Burnside5.Core.CentralTest
import Burnside5.Core.CompactDetector
import Burnside5.Core.Companions
import Burnside5.Core.Counts
import Burnside5.Core.CoverMatrix
import Burnside5.Core.Defect
import Burnside5.Core.DividedShift
import Burnside5.Core.DiagonalRow
import Burnside5.Core.EdgeTwoInternal
import Burnside5.Core.SecondFortyTwo
import Burnside5.Core.FixedSpectrum
import Burnside5.Core.Selector
import Burnside5.Core.UniversalSelector
import Burnside5.Core.SupportLimit
import Burnside5.Core.SupportWords
import Burnside5.Core.FirstResidual
import Burnside5.Core.FixedDescent
import Burnside5.Core.FixedImage
import Burnside5.Core.FinitePartners
import Burnside5.Core.Gram
import Burnside5.Core.Kourovka
import Burnside5.Core.LFIterated
import Burnside5.Core.LineGrid
import Burnside5.Core.LocalWidth
import Burnside5.Core.LogSupport
import Burnside5.Core.MirrorConsequences
import Burnside5.Core.Moments
import Burnside5.Core.NormLift
import Burnside5.Core.OldCharacteristic
import Burnside5.Core.OneBracket
import Burnside5.Core.Paired
import Burnside5.Core.Palindrome
import Burnside5.Core.PatternBound
import Burnside5.Core.PerfectCore
import Burnside5.Core.Products
import Burnside5.Core.Propagation
import Burnside5.Core.RadicalEqQuotient
import Burnside5.Core.Rigidity
import Burnside5.Core.ShearConclusion
import Burnside5.Core.Simultaneous
import Burnside5.Core.Splitting
import Burnside5.Core.SquareConclusion
import Burnside5.Core.ThreePoints
import Burnside5.Core.WeightedGrid
import Burnside5.Core.Width24
import Burnside5.Core.Width26
import Burnside5.Directions.FirstMoments
import Burnside5.Directions.FourDirections
import Burnside5.Directions.GridDivided
import Burnside5.Directions.HorizontalMinor
import Burnside5.Directions.Linked
import Burnside5.Directions.NewtonSupport
import Burnside5.Directions.PathCoefficient
import Burnside5.Directions.ProjectiveCount
import Burnside5.Directions.QuadraticGrid
import Burnside5.Directions.QuartetGram
import Burnside5.Directions.QuartetMoment
import Burnside5.Directions.QuartetShape
import Burnside5.Directions.SextupleMoments
import Burnside5.Directions.ShuffleSupport
import Burnside5.Directions.TheoremOne
import Burnside5.Magnus.BinarySlice
import Burnside5.Magnus.Boundary
import Burnside5.Magnus.Conic
import Burnside5.Magnus.LogPair
import Burnside5.Magnus.Product41
import Burnside5.Magnus.QuarticLines
import Burnside5.Magnus.Rank15
import Burnside5.Magnus.Shift66
import Burnside5.Magnus.Triple65
import Burnside5.Magnus.UniformProduct
import Burnside5.Pentagon.Conceptual
import Burnside5.Pentagon.Criterion
import Burnside5.Pentagon.Dichotomy
import Burnside5.Pentagon.EngelReturn
import Burnside5.Pentagon.FinitePeriod
import Burnside5.Pentagon.Intersection
import Burnside5.Pentagon.J2
import Burnside5.Pentagon.Recurrence
import Burnside5.Pentagon.RootInvariant
import Burnside5.Pentagon.Sharp
import Burnside5.Pentagon.ShortLift
import Burnside5.Statement
import Burnside5.Tools.Affine
import Burnside5.Tools.Basis
import Burnside5.Tools.Exterior
import Burnside5.Tools.J1
import Burnside5.Tools.J1Ten
import Burnside5.Tools.Scaling
import Burnside5.Tools.SeedCover
import Burnside5.Transport.FiniteWitness
import Burnside5.Transport.Substitution
import Burnside5.Transport.WidthBound

/-! The exact reductions and a separate dynamical consequence. -/
namespace Burnside5

/-- Unfold the question directly into Mathlib's quotient of the ordinary free group. -/
theorem finiteness_iff_quotient :
    Finiteness ↔ Finite (FreeGroup Bool ⧸
      Subgroup.normalClosure (Set.range fun w : FreeGroup Bool => w ^ 5)) :=
  Iff.rfl

/-- The factor list lives in the ordinary free group. There is no quotient in this test. -/
theorem exactProduct_iff_list :
    ExactProduct ↔ ∃ roots : List (FreeGroup Bool),
      (roots.map (fun v => v ^ 5)).prod = (targetText.toList.map readLetter).prod :=
  Iff.rfl

/-- The fallback branch of the letter reader is used only for the inverse of y. -/
theorem target_alphabet :
    targetText.toList.length = 50 ∧
      targetText.toList.all (fun c => ['x', 'y', 'X', 'Y'].contains c) = true := by
  decide +kernel

/-- An exact certificate suffices using only the standard Lean axioms. -/
theorem finite_of_exact : ExactProduct → Finiteness := by
  rintro ⟨l,hl⟩
  exact Burnside.FreeBridge.finite_of_list l hl

theorem finite_iff_exact : Finiteness ↔ ExactProduct :=
  Burnside.FreeBridge.finite_iff_list

theorem finite_iff_five_directions :
    Finiteness ↔ ∃ roots : List F, factors roots = target ∧
      5 ≤ (Burnside.Directions.occupied (roots.map Burnside.Directions.project)).length := by
  rw [finite_iff_exact]
  constructor
  · rintro ⟨l, h⟩
    exact ⟨l, h, Burnside.Directions.exact_product l h⟩
  · rintro ⟨l, h, _⟩
    exact ⟨l, h⟩

theorem engel_eq {G : Type*} [Group G] (x y : G) (n : ℕ) :
    engel x y n = Burnside.Engel.seq x y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [engel, Burnside.Engel.seq, ih]
    rfl

theorem pair_criterion {G : Type*} [Group G] (h : ∀ a : G, a ^ 5 = 1) (x y : G) :
    Finite (Subgroup.closure ({x,y} : Set G)) ↔ engel x y 6 = 1 := by
  rw [engel_eq]
  refine ⟨?_, Burnside.Engel.finite_of_zero h⟩
  intro fin
  obtain ⟨H,g,hh,_,f,a,b,rfl,rfl⟩ := Burnside.small_pair h fin
  rw [← Burnside.Engel.naturality, Burnside.Engel.six_of_finite hh, map_one]

theorem periods {G : Type*} [Group G] (h : ∀ a : G, a ^ 5 = 1)
    (p : G × G) (hp : p.2 ≠ 1) :
    Function.minimalPeriod step p = 20 ∨ Function.minimalPeriod step p = 100 :=
  Pentagon.Period.cycles h p hp

theorem finite_period {G : Type*} [Group G] (h : ∀ a : G, a ^ 5 = 1)
    (p : G × G) (hp : p.2 ≠ 1) (hf : Finite (Subgroup.closure ({p.1,p.2} : Set G))) :
    Function.minimalPeriod step p = 20 :=
  Pentagon.Period.period_of_finite_pair h p hp hf

theorem hundred_implies_infinite {G : Type*} [Group G] (h : ∀ a : G, a ^ 5 = 1)
    (p : G × G) (he : Function.minimalPeriod step p = 100) : ¬ Finiteness :=
  Pentagon.Period.infinite_of_hundred h p he

theorem infinite_iff_reverse :
    ¬ Finiteness ↔ ∃ (H : Type) (_ : Group H), (∀ a : H, a ^ 5 = 1) ∧ IsSimpleGroup H ∧
      ∃ u : ℕ → H, Burnside.Backwards.Chain u ∧ u 0 ≠ 1 ∧
        Subgroup.closure (Set.range u) = ⊤ :=
  Burnside.Backwards.simple_criterion

theorem finite_iff_42 :
    Finiteness ↔ ∃ roots : List F, factors roots = Burnside.Power42.target :=
  Burnside.Power42.finite_iff_list

theorem finite_iff_84 :
    Finiteness ↔ ∃ roots : List F, factors roots = Burnside.Transport.powerTarget :=
  Burnside.Transport.free_W_products

theorem finite_iff_100 :
    Finiteness ↔ ∃ roots : List F, factors roots = Burnside.Transport.oneTarget :=
  Burnside.Transport.freeOne_products

theorem step_bound {G : Type*} [Group G] (h : ∀ a : G, a ^ 5 = 1) (p : G × G) :
    step^[100] p = p :=
  Pentagon.Period.hundredth h p

theorem lift_bound {G : Type*} [Group G] (h : ∀ a : G, a ^ 5 = 1) (p : (G × G) × G) :
    liftedStep^[100] p = p :=
  Pentagon.Period.walk100 h p

theorem twist_period {G : Type*} [Group G] (h : ∀ a : G, a ^ 5 = 1)
    (p : G × G) (hp : p.2 ≠ 1) : Function.minimalPeriod twistStep p = 20 :=
  Pentagon.Period.twist_cycles h p hp

private theorem slopes_eq (l : List F) :
    slopes l = Burnside.Directions.occupied (l.map Burnside.Directions.project) := by
  unfold slopes Burnside.Directions.occupied
  apply congrArg (fun f => (List.finRange 6).filter f)
  funext i
  rw [Burnside.Directions.used, List.any_map]
  rfl

/- All criteria in the independent statement file, including the literal transporter words. -/
set_option maxRecDepth 8192 in
theorem statement_criteria : WordCriteria ∧ StructuralCriteria ∧ OrbitCriteria := by
  refine ⟨⟨finite_iff_exact, finite_iff_42, ?_, ?_, ?_⟩,
    ⟨fun _ _ h => pair_criterion h, infinite_iff_reverse⟩, ?_⟩
  · have e : (text84.toList.map readLetter).prod = Burnside.Transport.powerTarget :=
      Burnside.Transport.literal (FreeGroup.of false) (FreeGroup.of true)
    rw [ExactWord, e]
    exact finite_iff_84
  · have e : (text100.toList.map readLetter).prod = Burnside.Transport.oneTarget :=
      Burnside.Transport.literalOne (FreeGroup.of false) (FreeGroup.of true)
    rw [ExactWord, e]
    exact finite_iff_100
  · simp only [slopes_eq]
    exact finite_iff_five_directions
  · intro G g h p
    exact ⟨step_bound h p, fun t => lift_bound h (p,t), hundred_implies_infinite h p,
      fun hp => ⟨periods h p hp, finite_period h p hp, twist_period h p hp⟩⟩

end Burnside5
