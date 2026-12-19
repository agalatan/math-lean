-- Burnside5/Core/SmallClasses.lean
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

namespace Burnside5

namespace Burnside.Fibers

/-- Split a finite set into r color classes of size at most d by embedding
it in an r by d rectangle. Points outside the set are colored zero. -/
theorem small_classes {G : Type*} {E : Set G} (fe : E.Finite) {r d : ℕ}
    (hr : 0 < r) (bound : E.ncard ≤ r*d) :
    ∃ c : G → Fin r, ∀ i, ∃ s : Finset G,
      (∀ z, z ∈ s ↔ z ∈ E ∧ c z = i) ∧ s.card ≤ d := by
  classical
  let S := fe.toFinset
  have cap : Fintype.card S ≤ Fintype.card (Fin r × Fin d) := by
    rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    rwa [Set.ncard_eq_toFinset_card E fe] at bound
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le cap
  let c (z : G) : Fin r := if hz : z ∈ S then (f ⟨z,hz⟩).1 else ⟨0,hr⟩
  refine ⟨c,?_⟩
  intro i
  let s := S.filter (fun z => c z = i)
  refine ⟨s,fun z => by simp [s,S],?_⟩
  let embed (z : s) : S := ⟨z.val,(Finset.mem_filter.mp z.property).1⟩
  have first (z : s) : (f (embed z)).1 = i := by
    have hz := (Finset.mem_filter.mp z.property).2
    simpa only [c,dite_eq_left (show z.val ∈ S from (embed z).property)] using hz
  have inj : Function.Injective (fun z : s => (f (embed z)).2) := by
    intro a b eq
    have e : embed a = embed b := f.injective (Prod.ext ((first a).trans (first b).symm) eq)
    exact Subtype.ext (congrArg (fun z : S => z.val) e)
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ inj

end Burnside.Fibers

end Burnside5
