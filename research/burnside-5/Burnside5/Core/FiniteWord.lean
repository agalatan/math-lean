-- Burnside5/Core/FiniteWord.lean
import Burnside5.Core.Evaluate
import Burnside5.Core.Law

namespace Burnside5

namespace Burnside.PC

def finiteWord : W := (omega ⟨[1]⟩ ⟨[2]⟩).word

theorem finite_test : finiteWord = [] := by native_decide

/-- All table relations are hypotheses. No cardinality, collection uniqueness,
or dimension subgroup formula is needed for this implication. -/
theorem word_on_table {G : Type*} [Group G] (g : ℕ → G) (h : Five G)
    (m : Matches g entry) : Words.omega (g 1) (g 2) = 1 := by
  have eq := v_omega h m ⟨[1]⟩ ⟨[2]⟩
  change value g finiteWord = _ at eq
  rw [finite_test] at eq
  simpa only [v,value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using eq.symm

open Free Residual
/-- The finite-quotient input of Havas, Wall and Wamsley. The table must
hold for a marking of the largest finite quotient by the free generators.
Extend the list of 34 generators by the identity at unused indices. -/
def HWW : Prop :=
  ∃ g : ℕ → B ⧸ K B, g 1 = QuotientGroup.mk' (K B) x ∧
    g 2 = QuotientGroup.mk' (K B) y ∧ Matches g entry

theorem in_residual (hyp : HWW) : Words.omega x y ∈ K B := by
  obtain ⟨g,gx,gy,m⟩ := hyp
  have e := word_on_table g (five_of_surjective five _ (QuotientGroup.mk'_surjective _)) m
  rwa [gx,gy,← Law.map_omega,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff] at e
end Burnside.PC

end Burnside5
