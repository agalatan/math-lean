-- Burnside5/Core/FiberCRT.lean
import Burnside5.Core.JIBijection

namespace Burnside5

/-!
For a perfect group, the simultaneous projection to the simple quotients
by any finite set of distinct maximal normal subgroups is surjective.
-/
namespace Burnside.Fibers
open Subgroup
variable {R : Type*} [Group R]

private theorem pair {M P : Subgroup R} (m : JI.MaxNormal M) (p : JI.MaxNormal P)
    (ne : M ≠ P) : M ⊔ P = ⊤ := by
  have := m.1
  have := p.1
  rcases m.2.2 (M ⊔ P) inferInstance le_sup_left with ht | h
  · exact ht
  · exact (ne ((p.2.2 M m.1 (sup_eq_left.mp h)).resolve_left m.2.1)).elim

variable [Group.IsPerfect R]

private theorem intersect {M P Q : Subgroup R} [M.Normal] [P.Normal] [Q.Normal]
    (p : M ⊔ P = ⊤) (q : M ⊔ Q = ⊤) : M ⊔ (P ⊓ Q) = ⊤ := by
  have le : ⁅M ⊔ P,M ⊔ Q⁆ ≤ M ⊔ (P ⊓ Q) := by
    rw [commutator_sup_right,commutator_sup_left P]
    exact sup_le ((commutator_le_left M _).trans le_sup_left)
      (sup_le ((commutator_le_right P M).trans le_sup_left)
        ((commutator_le_inf P Q).trans le_sup_right))
  rw [p,q,commutator_eq_self] at le
  exact top_unique le

/-- A normal subgroup contained in all the old kernels and mapping onto the new quotient. -/
theorem separator (s : Finset (Subgroup R)) (mx : ∀ M ∈ s, JI.MaxNormal M)
    {M : Subgroup R} (m : JI.MaxNormal M) (fresh : M ∉ s) :
    ∃ D : Subgroup R, D.Normal ∧ M ⊔ D = ⊤ ∧ ∀ P ∈ s, D ≤ P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤,inferInstance,sup_top_eq _,by simp⟩
  | @insert P s _ ih =>
    have p := mx P (Finset.mem_insert_self _ _)
    have h : M ≠ P ∧ M ∉ s := by simpa only [Finset.mem_insert, not_or] using fresh
    obtain ⟨D,nD,eq,incl⟩ := ih (fun U hu => mx U (Finset.mem_insert_of_mem hu)) h.2
    have := m.1
    have := p.1
    refine ⟨P ⊓ D,inferInstance,intersect (pair m p h.1) eq,?_⟩
    intro U hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact inf_le_left
    · exact inf_le_right.trans (incl U hu)

/-- Chinese remainder theorem for maximal normal subgroups of a perfect group. -/
theorem crt (s : Finset (Subgroup R)) (mx : ∀ M ∈ s, JI.MaxNormal M)
    (b : Subgroup R → R) : ∃ k : R, ∀ M ∈ s, (b M)⁻¹ * k ∈ M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert M s fresh ih =>
    have old : ∀ P ∈ s, JI.MaxNormal P := fun P hp => mx P (Finset.mem_insert_of_mem hp)
    obtain ⟨k,hk⟩ := ih old
    obtain ⟨D,hn,eq,incl⟩ := separator s old (mx M (Finset.mem_insert_self _ _)) fresh
    have mem : (b M)⁻¹ * k ∈ M ⊔ D := by rw [eq]; exact mem_top _
    obtain ⟨a,ha,d,hd,ead⟩ := mem_sup_of_normal_right.mp mem
    refine ⟨k*d⁻¹,?_⟩
    intro P hp
    rw [← mul_assoc]
    rcases Finset.mem_insert.mp hp with rfl | hp
    · rwa [← ead,mul_inv_cancel_right]
    · exact P.mul_mem (hk P hp) (P.inv_mem (incl P hp hd))

end Burnside.Fibers

end Burnside5
