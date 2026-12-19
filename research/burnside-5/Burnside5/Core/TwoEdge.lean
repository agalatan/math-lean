-- burnside-5/Burnside5/Core/TwoEdge.lean
import Burnside5.Core.Cascade
import Burnside5.Core.ShiftCentralizer

namespace Burnside5.Burnside.TwoEdge
open Subgroup
variable {G : Type*} [Group G]

private theorem engel_comm {u v z : G} (p : Commute z u) (q : Commute z v) (n : ℕ) :
    Commute z (Engel.seq u v n) := by
  induction n with
  | zero => exact p
  | succ n ih =>
    exact ih.inv_right.mul_right ((q.inv_right.mul_right ih).mul_right q)

/-- Two centralizations place the shifted Engel term in the centralizer of the marked pair. -/
theorem finite_of_two (h : Five G) (a t : G) :
    let b := cj a t
    let c := cj b t
    let x := Engel.seq c b 6
    Commute a x → Commute a (cj x b⁻¹) → Finite (closure ({a,t} : Set G)) := by
  intro b c x p q
  have xb : Commute (cj x t) b := (Triangle.cj_comm p t).symm
  have j := Triangle.cj_comm q b
  rw [show cj (cj x b⁻¹) b = x by unfold cj; group] at j
  have k := Triangle.cj_comm j t
  have act (u v : G) : cj (cj u v) t = cj (cj u t) (cj v t) := by unfold cj; group
  rw [act] at k
  have init : Commute (cj x t) (cm c b) := by
    rw [Triangle.cm_swap b c,cm]
    exact (xb.inv_right.mul_right k.symm).inv_right
  have xx : Commute (cj x t) x := engel_comm init xb 5
  have ft := ShiftCentralizer.finite h x b t xb xx
  have bc := (Engel.iterate h c b 6).mp ft
  rw [Set.pair_comm] at bc
  have bt := (Single.adjacent h b t).mp bc
  have eq : closure ({a,t} : Set G) = closure ({b,t} : Set G) := by
    apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
    · let V := closure ({b,t} : Set G)
      have ht : t ∈ V := subset_closure (by simp)
      have m : b ∈ V := subset_closure (by simp)
      refine ⟨?_,ht⟩
      rw [show a = t*b*t⁻¹ by unfold b cj; group]
      exact V.mul_mem (V.mul_mem ht m) (V.inv_mem ht)
    · let V := closure ({a,t} : Set G)
      have ht : t ∈ V := subset_closure (by simp)
      have m : a ∈ V := subset_closure (by simp)
      exact ⟨V.mul_mem (V.mul_mem (V.inv_mem ht) m) ht,ht⟩
  rwa [eq]

/-- The extra equation follows by substitution at the free pair. -/
theorem finite_of_free (e :
    let b := cj Free.x Free.y
    let c := cj b Free.y
    Commute Free.x (Engel.seq c b 6)) : Finite Free.B := by
  let a := Free.x
  let t := Free.y
  let b := cj a t
  let c := cj b t
  let f := Free.lift Free.five a (a⁻¹*t)
  have fa : f a = a := Free.lift_x _ _ _
  have ft : f t = a⁻¹*t := Free.lift_y _ _ _
  have fb : f b = b := by unfold b cj; rw [map_mul,map_mul,map_inv,fa,ft];group
  have fc : f c = cj c b⁻¹ := by
    change f (t⁻¹*b*t) = _
    rw [map_mul,map_mul,map_inv,fb,ft]
    unfold c b cj
    group
  change Commute a (Engel.seq c b 6) at e
  have g : Commute (f a) (f (Engel.seq c b 6)) :=
    (map_mul f _ _).symm.trans ((congrArg f e.eq).trans (map_mul f _ _))
  rw [fa,Engel.naturality,fb,fc] at g
  have act (n : ℕ) : Engel.seq (cj c b⁻¹) b n = cj (Engel.seq c b n) b⁻¹ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Engel.seq,Engel.seq,ih,Triangle.cj_cm,show cj b b⁻¹ = b by unfold cj;group]
  rw [act] at g
  have u := finite_of_two Free.five Free.x Free.y e g
  rw [Free.generated] at u
  exact Finite.of_surjective (⊤ : Subgroup Free.B).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

theorem free_iff : Finite Free.B ↔
    let b := cj Free.x Free.y
    let c := cj b Free.y
    Commute Free.x (Engel.seq c b 6) := by
  refine ⟨?_,finite_of_free⟩
  intro fin b c
  rw [Engel.six_of_finite Free.five]
  exact Commute.one_right _

end Burnside5.Burnside.TwoEdge
