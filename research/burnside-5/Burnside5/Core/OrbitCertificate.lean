-- Burnside5/Core/OrbitCertificate.lean
import Burnside5.Core.OrbitSearch

namespace Burnside5

/-!
A finite equality certificate for the orbit criterion. Only equalities of
conjugates of the marked word occur. The certificate requires no proofs
that any two representatives are distinct.
-/
namespace Burnside.OrbitSearch
open Free

/-- False denotes the first generator and true the second generator. -/
def representative (w : List Bool) : B :=
  w.foldl (fun u b => cj u (if b then y else x)) (Words.omega x y)

def Certificate (reps : List (List Bool)) : Prop :=
  [] ∈ reps ∧ ∀ w ∈ reps, ∀ b : Bool, ∃ v ∈ reps,
    representative (w ++ [b]) = representative v

theorem certificate_of_finite (fin : Finite B) : ∃ reps, Certificate reps := by
  let f := Set.rangeFactorization representative
  let s := Function.surjInv (show Function.Surjective f from Set.rangeFactorization_surjective)
  have hs : (Set.range s).Finite := Set.finite_range s
  refine ⟨[] :: hs.toFinset.toList,List.mem_cons_self,?_⟩
  intro w _ b
  let r := f (w++[b])
  refine ⟨s r,List.mem_cons_of_mem _ (Finset.mem_toList.mpr
    (hs.mem_toFinset.mpr (Set.mem_range_self _))),?_⟩
  exact congrArg Subtype.val
    (Function.surjInv_eq (show Function.Surjective f from Set.rangeFactorization_surjective) r).symm

theorem finite_of_certificate {reps : List (List Bool)} (cert : Certificate reps) : Finite B := by
  let t := {a | a ∈ reps.map representative}
  have ht : t.Finite := List.finite_toSet _
  have move (a : B) (ha : a ∈ t) (b : Bool) : cj a (if b then y else x) ∈ t := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,he⟩ := cert.2 w hw b
    apply List.mem_map.mpr
    refine ⟨v,hv,he.symm.trans ?_⟩
    simp [representative,List.foldl_append]
  have sub (n : ℕ) : S n ⊆ t := by
    induction n with
    | zero =>
      intro a ha
      obtain rfl := Set.mem_singleton_iff.mp ha
      exact List.mem_map.mpr ⟨[],cert.1,rfl⟩
    | succ n ih =>
      intro a ha
      rcases ha with (ha | ⟨w,hw,rfl⟩) | ⟨w,hw,rfl⟩
      · exact ih ha
      · exact move w (ih hw) false
      · exact move w (ih hw) true
  exact finite_iff_small_ball.mpr ⟨t.ncard, Set.ncard_le_ncard (sub _) ht⟩

theorem finite_iff_certificate : Finite B ↔ ∃ reps, Certificate reps :=
  ⟨certificate_of_finite,fun ⟨_,h⟩ => finite_of_certificate h⟩

end Burnside.OrbitSearch

end Burnside5
