-- Burnside5/Core/Kourovka.lean
import Burnside5.Core.Short

namespace Burnside5

/-! Product of fifth powers in the ordinary free group.
The existential proposition below is Kostrikin's question, Kourovka 11.48. -/
namespace Burnside.Kourovka
open Subgroup

variable {G : Type*} [Group G]

def Product5 (w : G) : Prop := ∃ l : List G, (l.map fun t => t ^ 5).prod = w

def powers (G : Type*) [Group G] : Subgroup G where
  carrier := {w | Product5 w}
  one_mem' := ⟨[],rfl⟩
  mul_mem' := by
    rintro a b ⟨l,rfl⟩ ⟨k,rfl⟩
    exact ⟨l ++ k,by rw [List.map_append,List.prod_append]⟩
  inv_mem' := by
    rintro a ⟨l,rfl⟩
    refine ⟨l.reverse.map fun t => t⁻¹,?_⟩
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.reverse_cons,List.map_append,List.map_nil,List.prod_append,
        List.prod_nil,mul_one,List.map_cons,List.prod_cons,mul_inv_rev,inv_pow,ih]

instance : (powers G).Normal where
  conj_mem := by
    rintro _ ⟨l,rfl⟩ g
    refine ⟨l.map fun t => g*t*g⁻¹,?_⟩
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.prod_cons,ih,conj_pow]
      group

abbrev F := FreeGroup Bool

theorem relations : Free.relations = powers F := by
  apply le_antisymm
  · apply normalClosure_le_normal
    rintro _ ⟨t,rfl⟩
    exact ⟨[t],by simp⟩
  · rintro _ ⟨l,rfl⟩
    induction l with
    | nil => exact Free.relations.one_mem
    | cons t l ih => exact Free.relations.mul_mem (subset_normalClosure ⟨t,rfl⟩) ih

theorem criterion (w : F) : Product5 w ↔ Free.π w = 1 := by
  change w ∈ powers F ↔ _
  rw [← relations]
  exact (QuotientGroup.eq_one_iff _).symm

def e6 : F := Engel.seq (FreeGroup.of false) (FreeGroup.of true) 6
def z50 : F := Short.word (FreeGroup.of false) (FreeGroup.of true)

/-- The implication from a fifth-power expression to finiteness. -/
theorem sufficient (p : Product5 e6) : Finite Free.B := by
  have hz := (criterion e6).mp p
  rw [e6,Engel.naturality] at hz
  have fin := Engel.finite_of_zero Free.five hz
  change Finite (closure ({Free.x,Free.y} : Set Free.B)) at fin
  rw [Free.generated] at fin
  exact Finite.of_surjective (⊤ : Subgroup Free.B).subtype
    (fun u => ⟨⟨u,mem_top u⟩,rfl⟩)

theorem equivalence : Product5 e6 ↔ Finite Free.B := by
  rw [criterion,e6,Engel.naturality]
  exact Engel.free_finite_iff.symm

theorem short_iff : Product5 z50 ↔ Product5 e6 := by
  rw [equivalence,criterion,z50,Short.naturality]
  exact Short.free_finite_iff.symm

end Burnside.Kourovka

end Burnside5
