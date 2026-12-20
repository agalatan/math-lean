-- codex-2f29. An exact parity criterion for infinitude.
import CycleSpace
namespace Burnside5.Burnside.Cycles
open Free Subgroup
noncomputable section
variable {G : Type} [Group G]

def Coloring (a b : G) : Prop :=
  ∃ f : G → Bit, (∀ g, cycle a f g = 0) ∧ (∀ g, cycle b f g = 1)

theorem sum_cycle [Fintype G] (a : G) (f : G → Bit) :
    ∑ g, cycle a f g = ∑ g, f g := by
  have shift (x : G) : ∑ g, f (g*x) = ∑ g, f g :=
    Equiv.sum_comp (Equiv.mulRight x) f
  have five_sum : ∀ i : Bit, i+i+i+i+i = i := by decide
  simp only [cycle,Finset.sum_add_distrib,shift,five_sum]

theorem obstruction {a b : G} (law : Five G) (c : Coloring a b) : ¬ Finite G := by
  classical
  intro fin
  have := Fintype.ofFinite G
  obtain ⟨f,h,k⟩ := c
  have e := (sum_cycle b f).trans (sum_cycle a f).symm
  have pg : IsPGroup 5 G := fun g => ⟨1,by rw [pow_one]; exact law g⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨n,d⟩ := pg.exists_card_eq
  simp only [h,k,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    ← Nat.card_eq_fintype_card,d,Nat.cast_pow,show ((5:ℕ) : Bit) = 1 by decide,one_pow] at e
  exact one_ne_zero e

theorem criterion {a b : G} (law : Five G) (gen : closure ({a,b} : Set G) = ⊤) :
    ¬ Finite G ↔ Coloring a b := by
  refine ⟨fun inf => ?_,obstruction law⟩
  obtain ⟨f,h,k⟩ := simultaneous law gen inf (fun _ => 0) (fun _ => 1)
  exact ⟨f,fun g => by rw [h]; simp only [cycle]; decide,fun g => by rw [k]; simp only [cycle]; decide⟩

theorem burnside : ¬ Finite B ↔ Coloring x y :=
  criterion five generated

end
#print axioms sum_cycle
#print axioms obstruction
#print axioms criterion
#print axioms burnside
end Burnside5.Burnside.Cycles
