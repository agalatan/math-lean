-- burnside-5/Burnside5/Core/Companions.lean
import Burnside5.Core.SecondDerived

namespace Burnside5.Burnside.Companions
open Subgroup
variable {G : Type*} [Group G]

def Small (u v : G) := Finite (closure ({u,v} : Set G))

private theorem swap (u v : G) : Small u v ↔ Small v u := by
  unfold Small
  rw [Set.pair_comm]

private theorem left (u v : G) : Small u⁻¹ v ↔ Small u v := by
  have le (a b : G) : closure ({a⁻¹,b} : Set G) ≤ closure ({a,b} : Set G) := by
    exact (closure_le _).mpr (Set.pair_subset_iff.mpr
      ⟨inv_mem (subset_closure (by simp)),subset_closure (by simp)⟩)
  have e := le u⁻¹ v
  rw [inv_inv] at e
  unfold Small
  rw [le_antisymm (le u v) e]

private theorem right (u v : G) : Small u v⁻¹ ↔ Small u v := by
  rw [swap,left,swap]

private theorem add (u v : G) : Small u (u*v) ↔ Small u v := by
  have p := mul_mem (subset_closure (show u ∈ ({u,v} : Set G) by simp))
    (subset_closure (show v ∈ ({u,v} : Set G) by simp))
  have q : v ∈ closure ({u,u*v} : Set G) := by
    simpa using mul_mem (inv_mem (subset_closure (show u ∈ ({u,u*v} : Set G) by simp)))
      (subset_closure (show u*v ∈ ({u,u*v} : Set G) by simp))
  have e : closure ({u,u*v} : Set G) = closure ({u,v} : Set G) :=
    le_antisymm ((closure_le _).mpr (Set.pair_subset_iff.mpr ⟨subset_closure (by simp),p⟩))
      ((closure_le _).mpr (Set.pair_subset_iff.mpr ⟨subset_closure (by simp),q⟩))
  unfold Small
  rw [e]

private theorem add' (u v : G) : Small u (v*u) ↔ Small u v := by
  rw [← right, mul_inv_rev,← left,add,left,right]

private theorem conj (u v g : G) : Small (cj u g) (cj v g) ↔ Small u v := by
  have aux (a b t : G) (f : Small a b) : Small (cj a t) (cj b t) := by
    let m : G →* G := (MulAut.conj t⁻¹).toMonoidHom
    have e : (closure ({a,b} : Set G)).map m = closure ({cj a t,cj b t} : Set G) := by
      rw [MonoidHom.map_closure,Set.image_pair]
      simp [m,cj]
    unfold Small at *
    rw [← e]
    let L := closure ({a,b} : Set G)
    refine Finite.of_surjective (fun z : L => (⟨m z, z, z.property,rfl⟩ : L.map m)) ?_
    rintro ⟨_,w,hw,rfl⟩
    exact ⟨⟨w,hw⟩,rfl⟩
  refine ⟨fun f => ?_,aux _ _ _⟩
  simpa [cj,mul_assoc] using aux _ _ g⁻¹ f

private theorem adjacent (h : Five G) (a b : G) :
    Small a (cj a b) ↔ Small a b := Single.adjacent h a b

theorem rotate (h : Five G) (c d : G) : Small (c*d) (d*c) ↔ Small c d := by
  rw [show d*c = cj (c*d) c by unfold cj;group,adjacent h,swap,add]

private def low (P Q : G) := P*Q*(P*P)⁻¹
private def middle (P Q : G) := (P*P)⁻¹*Q*P
private def high (P Q : G) := P*(Q*Q)⁻¹*P

/-- The two words are products of the same three-syllable blocks in opposite orders. -/
def blocks (P Q C D : G) : Prop :=
  (C = low P Q ∧ D = low Q P) ∨ (C = middle P Q ∧ D = middle Q P) ∨
    (C = high P Q ∧ D = high Q P)

theorem reduce (h : Five G) {P Q C D : G} (b : blocks P Q C D) :
    Small (C*D) (D*C) ↔ Small P Q := by
  let T := P*Q⁻¹
  let S := (P*P)*(Q*Q)⁻¹
  have t : Small T P ↔ Small P Q := by unfold T; rw [swap,add,right]
  have s : Small T S ↔ Small P Q := by
    rw [show S = cj T P⁻¹ * T by unfold S T cj; group,add',adjacent h,right,t]
  rw [rotate h]
  rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [← conj _ _ P,show cj (low P Q) P = T⁻¹ by unfold low T cj;group,
      show cj (low Q P) P = cj T (cj T P) by unfold low T cj;group,
      left,adjacent h,adjacent h,t]
  · rw [← conj _ _ (P*P)⁻¹,
      show cj (middle P Q) (P*P)⁻¹ = T⁻¹ by unfold middle T cj;group,
      show cj (middle Q P) (P*P)⁻¹ = cj T S⁻¹ by unfold middle S T cj;group,
      left,adjacent h,right,s]
  · rw [← conj _ _ P⁻¹,
      show cj (high P Q) P⁻¹ = S by unfold high S cj;group,
      show cj (high Q P) P⁻¹ = (cj S T⁻¹)⁻¹ by unfold high S T cj;group,
      right,adjacent h,right,swap,s]

private theorem inside {A H : Subgroup G} {P Q C D : G} (b : blocks P Q C D)
    (st : ∀ a ∈ A, ∀ b ∈ H, cj a b ∈ A)
    (mem : ∀ a ∈ H, ∀ b ∈ H, cm a b ∈ A) (p : P ∈ H) (q : Q ∈ H) : C*D ∈ A := by
  let U := P*Q*P⁻¹*Q⁻¹
  have u : U ∈ H := by unfold U; exact mul_mem (mul_mem (mul_mem p q) (inv_mem p)) (inv_mem q)
  have f : low P Q * low Q P ∈ A := by
    rw [show low P Q * low Q P = cm U⁻¹ (P*Q⁻¹) by unfold low U cm cj;group]
    exact mem _ (inv_mem u) _ (mul_mem p (inv_mem q))
  rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact f
  · rw [show middle P Q * middle Q P = cj (low P Q * low Q P) (P*Q)
      by unfold middle low cj;group]
    exact st _ f _ (mul_mem p q)
  · rw [show high P Q * high Q P = cj (low P Q * low Q P) (low P Q * Q)
      by unfold high low cj;group]
    exact st _ f _ (mul_mem (mul_mem (mul_mem p q) (inv_mem (mul_mem p p))) q)

/-- A finite pair is detected by either commutation or finiteness of the
two rotations, in any generating pair of the second Engel subgroup. -/
theorem test {G : Type} [Group G] (h : Five G) {x y P Q C D : G}
    (gen : closure ({P,Q} : Set G) = closure ({Engel.seq x y 2,y} : Set G))
    (b : blocks P Q C D) :
    (Small x y ↔ Small (C*D) (D*C)) ∧ (Small x y ↔ Commute (C*D) (D*C)) := by
  have tight : Small x y ↔ Small (C*D) (D*C) := by
    rw [reduce h b]
    unfold Small
    rw [gen,Engel.iterate h]
  refine ⟨tight,?_,?_⟩
  · intro fin
    obtain ⟨A,co,st,mem⟩ := SecondDerived.finite_pair h x y fin
    rw [← gen] at st mem
    have p : P ∈ closure ({P,Q} : Set G) := subset_closure (by simp)
    have q : Q ∈ closure ({P,Q} : Set G) := subset_closure (by simp)
    have rev : blocks Q P D C := by
      unfold blocks at *
      tauto
    exact co _ (inside b st mem p q) _ (inside rev st mem q p)
  · intro co
    apply tight.mpr
    rw [show D*C = cj (C*D) C by unfold cj;group] at co ⊢
    rw [adjacent h]
    exact Fibonacci.finite_pair h co

end Burnside5.Burnside.Companions
