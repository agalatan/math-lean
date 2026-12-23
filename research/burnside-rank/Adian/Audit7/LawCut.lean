import Audit7.Criterion
import Audit6.Fifty

namespace Wheel125.LawCut
open BurnsideFrontier Subgroup

variable {P C : Type*} [Group P] [Group C]

/-- With the flag off this is the derived subgroup. With the flag on
    it includes fifth powers as well. Both are taken inside P. -/
def cut (flag : Bool) (K : Subgroup P) : Subgroup P :=
  closure {w : P | (∃ a ∈ K, ∃ b ∈ K, w = a*b*a⁻¹*b⁻¹) ∨
    (flag = true ∧ ∃ a ∈ K, w = a^5)}

theorem mono (flag : Bool) {K U : Subgroup P} (le : K ≤ U) : cut flag K ≤ cut flag U := by
  apply closure_mono
  rintro _ (⟨a,ha,b,hb,rfl⟩|⟨h,a,ha,rfl⟩)
  · exact Or.inl ⟨a,le ha,b,le hb,rfl⟩
  · exact Or.inr ⟨h,a,le ha,rfl⟩

theorem finite_kills (flag : Bool) (K : Subgroup P) (perfect : K ≤ cut flag K)
    (f : P →* C) (five : IsExponentFive C) [Finite C] : K ≤ f.ker := by
  have inside (n : ℕ) : K ≤ ((⊤ : Subgroup C).lowerCentralSeries n).comap f := by
    induction n with
    | zero => rw [lowerCentralSeries_zero]; exact fun a _ => mem_top (f a)
    | succ n ih =>
      apply le_trans perfect
      rw [cut,closure_le]
      rintro _ (⟨a,ha,b,_,rfl⟩|⟨_,a,_,rfl⟩)
      · rw [SetLike.mem_coe,mem_comap,lowerCentralSeries_succ]
        have h : f a ∈ (⊤ : Subgroup C).lowerCentralSeries n := ih ha
        have d := commutator_mem_commutator h (mem_top (f b))
        simpa only [map_mul,map_inv,commutatorElement_def] using d
      · rw [SetLike.mem_coe,mem_comap,map_pow,five]
        exact one_mem _
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have pg : IsPGroup 5 C := fun g => ⟨1,by rw [pow_one]; exact five g⟩
  obtain ⟨n,hn⟩ := nilpotent_iff_lowerCentralSeries.mp pg.isNilpotent
  intro a ha
  have e : f a ∈ (⊤ : Subgroup C).lowerCentralSeries n := inside n ha
  rwa [hn,mem_bot] at e

theorem finite_cut (flag : Bool) (K : Subgroup P) (perfect : K ≤ cut flag K)
    (f : P →* C) (five : IsExponentFive C) [Finite C] :
    K ≤ cut flag f.ker := perfect.trans (mono _ (finite_kills flag K perfect f five))

theorem ordinary (flag : Bool) (K : Subgroup P) (perfect : K ≤ cut flag K)
    (f : P →* C) (five : IsExponentFive C) (x y : C)
    (gen : closure ({x,y} : Set C) = ⊤) (gap : ¬ K ≤ cut flag f.ker) :
    Infinite Burnside25 := by
  let g := burnside25Lift five x y
  have le : closure ({x,y} : Set C) ≤ g.range := by
    rw [closure_le,Set.pair_subset_iff]
    exact ⟨⟨b25A,burnside25Lift_a _ _ _⟩,⟨b25B,burnside25Lift_b _ _ _⟩⟩
  rw [gen] at le
  have onto : Function.Surjective g := fun z => le (mem_top z)
  refine ⟨fun h => ?_⟩
  have : Finite C := Finite.of_surjective g onto
  exact gap (finite_cut flag K perfect f five)

theorem iff_cut (flag : Bool) (K : Subgroup P) (perfect : K ≤ cut flag K)
    (f : P →* C) (five : IsExponentFive C) (x y : P)
    (gen : closure ({f x,f y} : Set C) = ⊤) (test : Fifty.test x y ∈ K) :
    Finite C ↔ K ≤ cut flag f.ker := by
  refine ⟨fun _ => finite_cut flag K perfect f five,fun incl => ?_⟩
  have le : cut flag f.ker ≤ f.ker := by
    rw [cut,closure_le]
    rintro _ (⟨a,ha,b,hb,rfl⟩|⟨_,a,ha,rfl⟩)
    · exact f.ker.mul_mem (f.ker.mul_mem (f.ker.mul_mem ha hb) (f.ker.inv_mem ha))
        (f.ker.inv_mem hb)
    · exact f.ker.pow_mem ha _
  have e : f (Fifty.test x y) = 1 := le (incl test)
  have he : Fifty.test (f x) (f y) = 1 := by
    simpa only [Fifty.test,Fifty.term,Fifty.diff,map_mul,map_inv] using e
  have fin := Fifty.criterion five _ _ he
  rw [gen] at fin
  exact Finite.of_injective (fun z : C => (⟨z,mem_top z⟩ : (⊤ : Subgroup C)))
    (fun _ _ h => congrArg Subtype.val h)

#print axioms finite_kills
#print axioms ordinary
#print axioms iff_cut
end Wheel125.LawCut
