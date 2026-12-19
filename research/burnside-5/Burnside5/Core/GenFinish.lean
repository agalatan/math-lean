-- Burnside5/Core/GenFinish.lean
import Burnside5.Core.DiagonalFC
import Burnside5.Core.BasisLifts
import Burnside5.Core.GenLaw
import Burnside5.Core.SquareProof

namespace Burnside5

/-!
The final step needs the lifts of basis substitutions and the single
additional shear. No hypothesis of relative freeness is needed.
-/
namespace Burnside.GenLaw
open Subgroup Residual Words

universe u

variable {G : Type u} [Group G] {x y : G}

def BasisMaps (x y : G) : Prop :=
  ∀ {u v : G}, Triangle.Basis x y u v → ∃ f : G →* G, f x = u ∧ f y = v

theorem BasisMaps.square (lift : BasisMaps x y) : Square.Lifts x y where
  swap := lift (.swap .start)
  invert := lift (.reverse .start)
  shear := lift (.shear .start)

theorem orbit_of_basis (lift : BasisMaps x y)
    (extra : Commute (V x y) y → Commute (V x y) (c x y) →
      ∃ f : G →* G, f x = x * V x y ∧ f y = y)
    (ha : Ac x y = 1) (ht : cm (T x y) x = 1) : Triangle.Orbit x y := by
  obtain ⟨hy,hc⟩ := swap_commutations lift.square ha ht
  obtain ⟨α,hx,hαy⟩ := extra hy hc
  have hh : cm (T (x * V x y) y) (x * V x y) = 1 := by
    simpa only [T, D, c, cm, cj, map_inv, map_mul, hx, hαy, map_one] using congrArg α ht
  rw [modified_T hy hc] at hh
  have ht' := (Square.cm_eq_one.mp hh).map (MulAut.conj (V x y))
  have et : MulAut.conj (V x y) (cj (T x y) (V x y)) = T x y := by
    rw [MulAut.conj_apply, cj]; group
  have ex : MulAut.conj (V x y) (x * V x y) = V x y * x := by rw [MulAut.conj_apply]; group
  rw [et,ex] at ht'
  have hz : cm (T x y) (V x y) = 1 := Square.cm_eq_one.mpr (by
    simpa only [mul_inv_cancel_right] using ht'.mul_right (Square.cm_eq_one.mp ht).inv_right)
  constructor
  · intro a b p
    obtain ⟨f,fx,fy⟩ := lift p
    simpa only [Ac, T, D, c, Triangle.b, cm, cj, map_inv, map_mul, fx, fy, map_one]
      using congrArg f ha
  · intro a b p
    obtain ⟨f,fx,fy⟩ := lift p
    simpa only [V, T, D, c, Triangle.b, Triangle.d, cm, cj, map_inv, map_mul, fx, fy, map_one]
      using congrArg f hz

theorem criterionC (G : Type u) [Group G] : PairCriterionC G := by
  intro x y five hk gen lift hw
  have : Group.FG G := Group.fg_iff.mpr ⟨_, gen, by simp⟩
  let π := QuotientGroup.mk' (C G)
  have gen' := generated_of_surjective gen π (QuotientGroup.mk'_surjective _)
  have five' := five_of_surjective five π (QuotientGroup.mk'_surjective _)
  have rigid : Recover.Rigid (G ⧸ C G) := fun H _ => centralizes_finiteIndex five H
  have basis : BasisMaps (π x) (π y) := fun p => lift.quotient_basis five gen p
  have hw' : Words.omega (π x) (π y) = 1 := by
    rw [← Law.map_omega]
    exact (QuotientGroup.eq_one_iff _).mpr hw
  obtain ⟨ha,ht⟩ := row_pair five' gen' basis rigid hw'
  have orb := orbit_of_basis basis (lift.quotient_modified five gen) ha ht
  have sq := Square.class_of_tables TC.indices five' orb
  have := (Square.six_index five' gen').1
  exact finite_of_cm_eq_one five gen' (Square.finish basis.square sq ha
    (rigid (closure (Square.six (π x) (π y)))))

theorem criterion (G : Type u) [Group G] : PairCriterion G := by
  intro x y five hk gen lift hw
  exact criterionC G x y five hk gen lift (by rw [hw]; exact Subgroup.one_mem _)

theorem generated_law_iff (hk : (K Free.B).FiniteIndex)
    (hw : Words.omega Free.x Free.y ∈ K Free.B)
    (five : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    Finite G ↔ ∀ a b : G, closure ({a,b} : Set G) = ⊤ → Words.omega a b = 1 := by
  constructor
  · intro fin a b _
    exact Law.law_of_pairs hw five (fun _ _ => inferInstance) a b
  · exact generated_law hk criterion five gen

theorem generated_fc_criterion (hk : (K Free.B).FiniteIndex)
    (five : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    Finite G ↔ ∀ a b : G, closure ({a,b} : Set G) = ⊤ →
      (centralizer ({Words.omega a b} : Set G)).FiniteIndex :=
  generated_FC_iff hk criterionC five gen

end Burnside.GenLaw

end Burnside5
