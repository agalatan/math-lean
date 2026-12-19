-- group-betti/GroupBetti/Statement/FreeFactors.lean
import GroupBetti.Statement.VonNeumann

/-! # Freeness in the group trace -/
noncomputable section
namespace GroupBetti.MW.VN

/-- For two subalgebras of the ambient group algebra, the first clause says
they generate it as a von Neumann algebra. In the second, a bit records the
chosen subalgebra and the coefficient at the identity is the group trace. -/
def FreelyGenerate {Γ : Type*} [Group Γ] (A B : VonNeumannAlgebra (V Γ)) : Prop :=
  (∀ N : VonNeumannAlgebra (V Γ), A ≤ N → B ≤ N → groupVN (⊤ : Subgroup Γ) ≤ N) ∧
  ∀ w : List (Bool × Op Γ), w ≠ [] → w.IsChain (fun a b => a.1 ≠ b.1) →
    (∀ a ∈ w, a.2 ∈ (if a.1 then B else A) ∧ vec a.2 1 = 0) →
      vec (w.map Prod.snd).prod 1 = 0

end GroupBetti.MW.VN
