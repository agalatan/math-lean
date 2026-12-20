-- codex-2f29. Connecting the certified coefficient calculations to B(2,5).
import BinaryFive
import CoeffFive
import Converse
import OneUnit

namespace Burnside5.Burnside.OneUnit
open Free TwoUnits Subgroup Grade
open CubeBase (A f)
noncomputable section

theorem single_iff_central {D : Type} [Group D] (φ : B →* D) (u t : B)
    (comm : Commute (φ u) (φ t))
    (sep : ∀ i j k l : ℕ, φ u ^ i * φ t ^ j = φ u ^ k * φ t ^ l →
      i % 5 = k % 5 ∧ j % 5 = l % 5) :
    W u t ^ 5 = 1 ↔ Commute (cm u t) u ∧ Commute (cm u t) t := by
  constructor
  · intro p
    have q := extract φ u t comm (fun i j k l h => (sep i j k l h).1) p
    exact class_of_linear φ u t comm sep (commute_of_linear φ u t comm sep q) q
  · rintro ⟨hu,ht⟩
    exact central_unit u t hu ht

def V : B := T*U*T⁻¹
def binomial : A := f U + f V
def probe : ZMod 5 := (W U T ^ 5).coeff V

theorem binary_suffices (h : binomial^5 = 1+1) : Finite B :=
  finite_of_adjacent (finite_pair_of_comm U T (BinaryFive.commute_of_fifth five U V h))

theorem probe_infinite (hi : ¬Finite B) : probe = 1 := by
  have p := coeff_five phi U T Grade.commute (fun i j k l h => (Grade.split i j k l h).1)
  exact p.trans (infinite_coefficient hi)

theorem one_power (step : PC.Step) : Finite B ↔ W U T ^ 5 = 1 :=
  ⟨fun h => (single_iff_central phi U T Grade.commute Grade.split).mpr (@pc step h),power_suffices⟩

theorem two_terms (step : PC.Step) : Finite B ↔ binomial ^ 5 = 1+1 := by
  refine ⟨fun h => ?_,binary_suffices⟩
  apply (BinaryFive.fifth_iff five U V).mpr
  have w := (one_power step).mp h
  have q := extract phi U T Grade.commute (fun i j k l z => (Grade.split i j k l z).1) w
  exact commute_of_linear phi U T Grade.commute Grade.split q

theorem probe_finite (step : PC.Step) (h : Finite B) : probe = 0 := by
  have ne : V ≠ 1 := by
    intro e
    have hu : U=1 := by
      calc
        _ = T⁻¹*V*T := by unfold V;group
        _ = _ := by rw [e,mul_one,inv_mul_cancel]
    have m := (Grade.split 1 0 0 0 (by rw [hu,map_one,one_pow,one_pow])).1
    exact (by decide : (1:ℕ)%5 ≠ 0%5) m
  rw [probe,(one_power step).mp h,← map_one f]
  simp [f,MonoidAlgebra.of_apply,Ne.symm ne]

theorem probe_zero_iff (step : PC.Step) : probe = 0 ↔ Finite B := by
  refine ⟨fun z => ?_,probe_finite step⟩
  by_contra hi
  exact (by decide : (1:ZMod 5) ≠ 0) ((probe_infinite hi).symm.trans z)

theorem probe_one_iff (step : PC.Step) : probe = 1 ↔ ¬Finite B := by
  refine ⟨fun o h => ?_,probe_infinite⟩
  exact (by decide : (0:ZMod 5) ≠ 1) ((probe_finite step h).symm.trans o)

theorem ordinary_binary : Finite B ↔ binomial^5 = 1+1 := two_terms PC.step
theorem ordinary_unit : Finite B ↔ W U T ^ 5 = 1 := one_power PC.step
theorem ordinary_probe : probe = 0 ↔ Finite B := probe_zero_iff PC.step
theorem ordinary_infinite : probe = 1 ↔ ¬Finite B := probe_one_iff PC.step

#print axioms single_iff_central
#print axioms binary_suffices
#print axioms probe_infinite
#print axioms one_power
#print axioms two_terms
#print axioms probe_finite
#print axioms probe_zero_iff
#print axioms probe_one_iff
#print axioms ordinary_binary
#print axioms ordinary_unit
#print axioms ordinary_probe
#print axioms ordinary_infinite
end
end Burnside5.Burnside.OneUnit
