-- group-betti/GroupBetti/LOPositive.lean
import GroupBetti.LOBase
import GroupBetti.BetaIff

/-! # From the dimension of cocycle pairs to a positive harmonic trace

No generating hypothesis is needed on the two elements. An almost-inner
cocycle restricts to a pair in the closure of the coboundary pairs.
-/
namespace GroupBetti.MW.LO
open Hilbert BP
open scoped Classical

variable {G : Type*} [Group G] {a b : G}

theorem pairs_le_closure (h : ¬ HasClass G) :
    liftPair (Z a b) ≤ (liftPair (B a b)).topologicalClosure := by
  unfold HasClass at h
  push Not at h
  have hm : Set.MapsTo (unpack G).symm (B a b : Set (Pair G)) (liftPair (B a b)) :=
    fun _ hv => hv
  intro u hu
  apply hm.closure (unpack G).symm.continuous (x := u.ofLp)
  obtain ⟨c,hc⟩ := (show u.ofLp ∈ Z a b from hu)
  rw [← hc]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨v,hv⟩ := h c.val c.property {a,b} ε hε
  refine ⟨(v - regular G a v,v - regular G b v),⟨v,rfl⟩,?_⟩
  change dist (c.val a,c.val b) _ < ε
  rw [Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_eq_norm]
  exact ⟨hv a (by simp),hv b (by simp)⟩

theorem hasClass (h : 1 < dim (liftPair (Z a b))) : HasClass G := by
  by_contra hn
  have he := dim_mono (pairs_le_closure (a := a) (b := b) hn)
  rw [← Submodule.orthogonal_orthogonal_eq_closure,dim_orthogonal,dim_orthogonal,
    sub_sub_cancel] at he
  exact h.not_ge (he.trans ((canonical G).bound_B a b))

theorem positive [Group.FG G] (h : 1 < dim (liftPair (Z a b))) :
    0 < chosenTrace G := (hasClass h).beta_pos

end GroupBetti.MW.LO
