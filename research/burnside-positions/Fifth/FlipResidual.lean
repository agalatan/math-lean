-- codex-2f29. Every finite image kills the central flip.
import LiftTest
import Mathlib.GroupTheory.Transfer

namespace Burnside5.Burnside.Cycles
open Free Subgroup
open scoped IsMulCommutative
noncomputable section
variable {G : Type} [Group G]

theorem transferKills (fin : ∀ (N : Subgroup G) [N.Normal], Five (G ⧸ N) → Finite (G ⧸ N))
    (a b : G) (ha : a^5 = 1) (hb : b^5 = 1)
    (comm : ∀ x y : G, Commute (x^5) (y^5))
    (cent : ∀ x : G, Commute ((a*b)^5) x) (dd : ((a*b)^5)^2 = 1) :
    (a*b)^5 = 1 := by
  let S := Set.range (fun x : G => x^5)
  let N := closure S
  have nc : IsMulCommutative N := isMulCommutative_closure (by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _
    exact comm x y)
  have nn : N.Normal := by
    constructor
    intro x hx g
    let f := (MulAut.conj g).toMonoidHom
    have le : N ≤ N.comap f := by
      apply (closure_le _).mpr
      rintro _ ⟨u,rfl⟩
      change f (u^5) ∈ N
      rw [map_pow]
      exact subset_closure ⟨_,rfl⟩
    exact le hx
  have law : Five (G ⧸ N) := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N z
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_closure ⟨_,rfl⟩)
  have pg : IsPGroup 5 (G ⧸ N) := fun z => ⟨1, by rw [pow_one]; exact law z⟩
  have := fin N law
  have : N.FiniteIndex := finiteIndex_iff_finite_quotient.mpr ‹Finite (G ⧸ N)›
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨n,h⟩ := pg.exists_card_eq
  have odd : Odd N.index := by
    rw [index_eq_card,h]
    exact (show Odd (5:ℕ) from ⟨2,rfl⟩).pow
  let t := (MonoidHom.id N).transfer
  have zero : t ((a*b)^5) = 1 := by
    rw [map_pow,map_mul,mul_pow,← map_pow,← map_pow,ha,hb,map_one,mul_one]
  have z := MonoidHom.transfer_eq_pow (MonoidHom.id N) ((a*b)^5)
    (fun k g _ => by rw [mul_assoc,((cent g).pow_left k).eq,inv_mul_cancel_left])
  rw [← z.symm] at zero
  have p : ((a*b)^5)^N.index = 1 := congrArg Subtype.val zero
  obtain ⟨k,hk⟩ := odd
  rwa [hk,pow_succ,pow_mul,dd,one_pow,one_mul] at p

theorem shape {a b : G} {f : G → Bit} (p : liftedGroup a b f) :
    ∃ (x : G) (r : G → Bit), p.val = step x r := by
  obtain ⟨p,hp⟩ := p
  change p ∈ closure ({step (a⁻¹*b) (fun _ => 0),step a f} : Set (Equiv.Perm (G × Bit))) at hp
  change ∃ x r, p = step x r
  induction hp using Subgroup.closure_induction with
  | mem t h =>
    rcases Set.mem_insert_iff.mp h with rfl|e
    · exact ⟨_,_,rfl⟩
    · rw [Set.mem_singleton_iff.mp e]
      exact ⟨_,_,rfl⟩
  | one =>
    refine ⟨1,fun _ => 0,?_⟩
    apply Equiv.ext
    rintro ⟨g,i⟩
    change (g,i) = (g*1,i+0)
    rw [mul_one,add_zero]
  | mul p q _ _ hp hq =>
    obtain ⟨x,r,rfl⟩ := hp
    obtain ⟨y,s,rfl⟩ := hq
    refine ⟨y*x,fun g => s g+r (g*y),?_⟩
    apply Equiv.ext
    rintro ⟨g,i⟩
    change (g*y*x,i+s g+r (g*y)) = (g*(y*x),i+(s g+r (g*y)))
    rw [mul_assoc,add_assoc]
  | inv p _ h =>
    obtain ⟨x,r,rfl⟩ := h
    exact ⟨x⁻¹,fun g => -r (g*x⁻¹),Equiv.ext (by
      rintro ⟨g,i⟩
      change (g*x⁻¹,i-r (g*x⁻¹)) = (g*x⁻¹,i+ -r (g*x⁻¹))
      rw [sub_eq_add_neg])⟩

structure Witness (a b : G) : Prop where
  gen : closure ({a,b} : Set G) = ⊤
  ha : a^5 = 1
  hb : b^5 = 1
  ten : ∀ x : G, (x^5)^2 = 1
  commute : ∀ x y : G, Commute (x^5) (y^5)
  central : ∀ x : G, Commute ((a*b)^5) x
  nontrivial : (a*b)^5 ≠ 1

theorem witnessFor {a b : G} {f : G → Bit} (law : Five G) (h : Lift a b f) :
    ∃ u v : liftedGroup a b f, Witness u v ∧ ((u*v)^5).val = flipBit G ∧
      (u*v)^5 ∈ Residual.K (liftedGroup a b f) := by
  let L := liftedGroup a b f
  let u : L := ⟨step (a⁻¹*b) (fun _ => 0),subset_closure (Set.mem_insert _ _)⟩
  let v : L := ⟨step a f,subset_closure (by simp)⟩
  let d := (u*v)^5
  have hd : d.val = flipBit G := h.2.2
  have neq : d ≠ 1 := fun e => flipOrder.2 (hd.symm.trans (congrArg Subtype.val e))
  have sqd : d^2 = 1 := Subtype.ext (by
    change d.val ^ 2 = 1
    rw [hd,flipOrder.1])
  have central (p : L) : Commute d p := by
    obtain ⟨x,r,k⟩ := shape p
    apply Subtype.ext
    change d.val*p.val = p.val*d.val
    rw [k,hd]
    apply Equiv.ext
    rintro ⟨g,i⟩
    change (g*x*1,i+r g+1) = (g*1*x,i+1+r (g*1))
    rw [mul_one,mul_one,add_right_comm]
  have commute (p q : L) : Commute (p^5) (q^5) := by
    obtain ⟨x,r,k⟩ := shape p
    obtain ⟨y,s,j⟩ := shape q
    apply Subtype.ext
    change p.val^5*q.val^5 = q.val^5*p.val^5
    rw [k,j]
    apply Equiv.ext
    rintro ⟨g,i⟩
    simp only [Equiv.Perm.mul_apply,stepFive law,add_right_comm]
  have ten (p : L) : (p^5)^2 = 1 := by
    obtain ⟨x,r,k⟩ := shape p
    apply Subtype.ext
    change (p.val^5)^2 = 1
    rw [k,sq]
    apply Equiv.ext
    rintro ⟨g,i⟩
    have two : ∀ z : Bit, z+z = 0 := by decide
    simp only [Equiv.Perm.mul_apply,stepFive law,add_assoc,two,add_zero]
    rfl
  have gen : closure ({u,v} : Set L) = ⊤ := by
    apply map_subtype_inj.mp
    rw [MonoidHom.map_closure,Set.image_pair,Subgroup.map_top,range_subtype]
    rfl
  refine ⟨u,v,⟨gen,Subtype.ext h.2.1,Subtype.ext h.1,ten,commute,central,neq⟩,hd,
    Residual.mem_K_iff_normal.mpr ?_⟩
  intro N _ _
  let π := QuotientGroup.mk' N
  apply (QuotientGroup.eq_one_iff _).mp
  change π ((u*v)^5) = 1
  rw [map_pow,map_mul]
  have k : π d = (π u * π v)^5 := by unfold d; rw [map_pow,map_mul]
  apply transferKills (fun _ _ => by infer_instance)
  · rw [← map_pow,show u^5 = 1 from Subtype.ext h.2.1,map_one]
  · rw [← map_pow,show v^5 = 1 from Subtype.ext h.1,map_one]
  · intro p q
    obtain ⟨p,rfl⟩ := QuotientGroup.mk'_surjective N p
    obtain ⟨q,rfl⟩ := QuotientGroup.mk'_surjective N q
    exact (by simpa only [map_pow] using (commute p q).map π)
  · intro p
    obtain ⟨p,rfl⟩ := QuotientGroup.mk'_surjective N p
    rw [← k]
    exact (central p).map π
  · rw [← k,← map_pow,sqd,map_one]

theorem witnessForces {a b : G} (h : Witness a b) : ¬ Finite B := by
  intro fin
  apply h.nontrivial
  refine transferKills ?_ a b h.ha h.hb h.commute h.central (h.ten _)
  intro N _ law
  let π := QuotientGroup.mk' N
  have gen := Residual.generated_of_surjective h.gen π (QuotientGroup.mk'_surjective N)
  have onto := MonoidHom.range_eq_top.mp ((range_lift law _ _).trans gen)
  exact Finite.of_surjective _ onto

/-- An abstract two-generator question, with no reference to functions on B
or to the word problem in B on the right. -/
theorem witnessCriterion :
    ¬ Finite B ↔ ∃ (E : Type) (_ : Group E) (a b : E), Witness a b := by
  constructor
  · intro inf
    obtain ⟨f,h⟩ := burnsideLift.mp inf
    obtain ⟨a,b,k,_,_⟩ := witnessFor five h
    exact ⟨liftedGroup x y f,inferInstance,a,b,k⟩
  · rintro ⟨E,i,a,b,h⟩
    exact witnessForces h

end
#print axioms transferKills
#print axioms shape
#print axioms witnessFor
#print axioms witnessForces
#print axioms witnessCriterion
end Burnside5.Burnside.Cycles
