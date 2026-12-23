import Audit2.Stages
import Audit.End

namespace Wheel125.Polynomial
open BurnsideFrontier Subgroup

/-- Only the union must contain all powers. No finite stage has to be normal. -/
structure Exhaustion where
  E : ℕ → Set D
  grows : Monotone E
  ok : ∀ n x, x ∈ E n → burnside25Mk x = 1
  covers : ∀ q : D, ∃ n, q ^ 5 ∈ E n

def bounded (size : D → ℕ) : Exhaustion where
  E n := {x | ∃ q, size q ≤ n ∧ q ^ 5 = x}
  grows := by
    rintro n m h x ⟨q,hq,rfl⟩
    exact ⟨q,hq.trans h,rfl⟩
  ok := by
    rintro n x ⟨q,_,rfl⟩
    rw [map_pow,burnside25_exponent_five]
  covers q := ⟨size q,q,le_rfl,rfl⟩

namespace Exhaustion
variable (A : Exhaustion)
theorem growsGraph {n m : ℕ} (h : n ≤ m) : graph (A.E n) ≤ graph (A.E m) :=
  mono (A.grows h)

theorem eventually {x : D} (h : burnside25Mk x = 1) :
    ∃ n, (x,(1 : V)) ∈ graph (A.E n) := by
  have hx : x ∈ burnside25Relators := (QuotientGroup.eq_one_iff x).mp h
  clear h
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨_,⟨q,rfl⟩,hc⟩ := Group.mem_conjugatesOfSet_iff.mp hy
    obtain ⟨t,rfl⟩ := isConj_iff.mp hc
    obtain ⟨n,hn⟩ := A.covers (t*q*t⁻¹)
    rw [conj_pow] at hn
    exact ⟨n,subset_closure (Or.inr ⟨hn,rfl⟩)⟩
  | one => exact ⟨0,(graph _).one_mem⟩
  | mul x y _ _ a b =>
    obtain ⟨n,hn⟩ := a
    obtain ⟨m,hm⟩ := b
    refine ⟨max n m,?_⟩
    simpa using (graph (A.E (max n m))).mul_mem
      (A.growsGraph (le_max_left n m) hn) (A.growsGraph (le_max_right n m) hm)
  | inv y _ a =>
    obtain ⟨n,hn⟩ := a
    exact ⟨n,by simpa using (graph (A.E n)).inv_mem hn⟩

/-- The vertical limit describes the exact relations on the ordinary marks. -/
theorem limit (v : V) :
    (∃ n, (1,v) ∈ graph (A.E n)) ↔ ∃ w, embLevel2B25 w = 1 ∧ residues w = v := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨w,hw,gw⟩ := project (A.ok n) hn
    exact ⟨w,by simpa using hw,gw⟩
  rintro ⟨w,hw,rfl⟩
  obtain ⟨n,hn⟩ := A.eventually (x := embLevel2F2 w) hw
  have lab : (embLevel2F2 w,residues w) ∈ graph (A.E n) :=
    subset_closure (Or.inl ⟨w,rfl⟩)
  exact ⟨n,by simpa using (graph (A.E n)).mul_mem ((graph _).inv_mem hn) lab⟩

def persists : Prop := ∀ n : ℕ, ∃ m ≥ n, (1,vec 1) ∉ graph (A.E m)

theorem criterion : A.persists ↔ embLevel2B25.ker ≤ s123Chi.ker := by
  constructor
  · intro h w hw
    change embLevel2B25 w = 1 at hw
    change s123Chi w = 1
    by_contra hn
    have neq : (s123Chi w).toAdd ≠ 0 := fun hzero =>
      hn (Multiplicative.toAdd.injective hzero)
    obtain ⟨n,hn⟩ := (A.limit (residues w)).mpr ⟨w,hw,rfl⟩
    have he : residues w = vec (s123Chi w).toAdd := by
      funext i
      exact Multiplicative.toAdd.injective (line hw i)
    rw [he] at hn
    obtain ⟨m,hm,hno⟩ := h n
    exact hno (A.growsGraph hm (scale _ neq hn 1))
  intro h n
  refine ⟨n,le_rfl,?_⟩
  intro hn
  obtain ⟨w,hw,gw⟩ := (A.limit _).mp ⟨n,hn⟩
  have hc : s123Chi w = 1 := h hw
  have hn' := congrFun gw 1
  change s123Chi w = _ at hn'
  rw [hc] at hn'
  exact (by decide +kernel : (1 : C) ≠ vec 1 1) hn'

end Exhaustion

def onto : F →* level2SubgroupB25 :=
  embLevel2B25.codRestrict level2SubgroupB25 (fun w => ⟨w,trivial,rfl⟩)

theorem ontoSurj : Function.Surjective onto := by
  rintro ⟨x,w,_,rfl⟩
  exact ⟨w,rfl⟩

theorem descent (A : Exhaustion) : A.persists ↔
    ∃ ψ : level2SubgroupB25 →* C, ∀ w, ψ (onto w) = s123Chi w := by
  rw [A.criterion]
  constructor
  · intro h
    let r := Function.surjInv ontoSurj
    have hr : Function.RightInverse r onto := Function.surjInv_eq ontoSurj
    have k : onto.ker ≤ s123Chi.ker := by
      intro w hw
      exact h (show embLevel2B25 w = 1 from congrArg Subtype.val
        (show onto w = 1 from hw))
    exact ⟨(onto.liftOfRightInverse r hr) ⟨s123Chi,k⟩,
      MonoidHom.liftOfRightInverse_comp_apply onto r hr ⟨s123Chi,k⟩⟩
  rintro ⟨ψ,hψ⟩ w hw
  change s123Chi w = 1
  have he : onto w = 1 := Subtype.ext (show embLevel2B25 w = 1 from hw)
  rw [← hψ,he,map_one]

theorem unbounded (A : Exhaustion) (h : A.persists) :
    ¬ level2SubgroupB25.FiniteIndex ∧ Burnside25Infinite :=
  ordinary.2.2 ((descent A).mp h)

#print axioms Exhaustion.limit
#print axioms descent
#print axioms unbounded
end Wheel125.Polynomial
