-- group-betti/GroupBetti/GirthMoments.lean
import GroupBetti.ChainWordConsequences
import GroupBetti.VGenerated

/-! # Exact joint moments below the girth

Free reduction can only shorten a monomial. Its group trace is therefore
the free trace whenever its degree lies below the girth. -/

noncomputable section
namespace GroupBetti.MW.VN
open scoped Classical
variable {G I : Type*} [Group G]

/-- A false sign denotes the adjoint of the corresponding operator. -/
def starMonomial (s : I → Op G) (w : List (I × Bool)) : Op G :=
  (w.map fun p => if p.2 then s p.1 else star (s p.1)).prod

private theorem monomial_lhs (s : I → G) (w : List (I × Bool)) :
    starMonomial (lhs ∘ s) w = lhs (Girth.eval s w) := by
  induction w with
  | nil => simp [starMonomial,Girth.eval,lhs_one]
  | cons p w ih =>
    obtain ⟨i,b⟩ := p
    unfold starMonomial at *
    rw [List.map_cons,List.prod_cons,ih]
    cases b <;> simp [lhs_star,lhs_mul,Girth.eval]

/-- A generating tuple of girth at least r generates the group algebra
as a von Neumann algebra. Every joint star moment of degree below r
equals that of the canonical unitaries of the free group on I. -/
theorem girth_moments (s : I → G) {r : ℝ} (hg : Subgroup.closure (Set.range s) = ⊤)
    (hr : ¬∃ w : List (I × Bool), w ≠ [] ∧ w.IsChain Girth.Adj ∧
      (w.length : ℝ) < r ∧ Girth.eval s w = 1) :
    (∀ N : VonNeumannAlgebra (V G), (∀ i, lhs (s i) ∈ N) ↔ groupVN (⊤ : Subgroup G) ≤ N) ∧
    ∀ w : List (I × Bool), (w.length : ℝ) < r →
      vec (starMonomial (lhs ∘ s) w) 1 =
        vec (starMonomial (lhs ∘ FreeGroup.of) w) 1 := by
  constructor
  · intro N
    refine ⟨fun h => groupVN_le ?_,fun h i => h (lhs_mem_groupVN (Subgroup.mem_top _))⟩
    intro x hx
    rw [← hg] at hx
    induction hx using Subgroup.closure_induction with
    | mem g hmem => obtain ⟨i,rfl⟩ := hmem; exact h i
    | one => rw [lhs_one]; exact N.one_mem
    | mul x y _ _ hx hy => rw [← lhs_mul]; exact N.mul_mem hx hy
    | inv x _ hx => rw [← lhs_star]; exact star_mem hx
  intro w hw
  have hd : Girth.GirthGT s w.length := by
    intro v hv hred hl he
    exact hr ⟨v,hv,hred,lt_of_le_of_lt (Nat.cast_le.mpr hl) hw,he⟩
  rw [monomial_lhs,monomial_lhs,vec_lhs,vec_lhs,e_apply,e_apply,
    eval_eq_lift,eval_eq_lift,FreeGroup.lift_of_apply]
  by_cases h : FreeGroup.mk w = 1
  · simp [h]
  · have hn := hd.free h FreeGroup.norm_mk_le
    rw [ite_eq_right (Ne.symm hn),ite_eq_right (Ne.symm h)]

end GroupBetti.MW.VN
