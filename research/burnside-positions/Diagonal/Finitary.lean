-- codex-2f29. Finite support of a normal generator of the finite residual.
import InfinitePermAndTwistRow
import Burnside5.Core.Free

namespace Burnside5.Burnside.Cycles
open Subgroup Residual InfinitePermAndTwistRow
universe u v
variable {G : Type u} [Group G] {α : Type v} [MulAction G α]

def smallMoves (G : Type u) [Group G] (α : Type v) [MulAction G α] : Subgroup G where
  carrier := {g | Set.Finite {p : α | g • p ≠ p}}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change Set.Finite {p : α | g • p ≠ p} at hg
    change Set.Finite {p : α | h • p ≠ p} at hh
    apply (hg.union hh).subset
    intro p hp
    change (g*h) • p ≠ p at hp
    by_contra he
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at he
    exact hp (by rw [mul_smul,he.2,he.1])
  inv_mem' := by
    intro g hg
    change Set.Finite {p : α | g • p ≠ p} at hg
    apply hg.subset
    intro p hp
    change g⁻¹ • p ≠ p at hp
    exact fun h => hp (by rw [← h, inv_smul_smul,h])

instance : (smallMoves G α).Normal := by
  constructor
  intro g hg k
  change Set.Finite {p : α | g • p ≠ p} at hg
  apply (hg.image (fun p => k • p)).subset
  intro p hp
  refine ⟨k⁻¹ • p,?_,smul_inv_smul _ _⟩
  change (k*g*k⁻¹) • p ≠ p at hp
  exact fun h => hp (by rw [mul_smul,mul_smul,h,smul_inv_smul])

theorem smallOrbit [Group.FG G] (h : ∀ g : G, g ∈ smallMoves G α) (p : α) :
    (MulAction.orbit G p).Finite := by
  obtain ⟨S,gen,fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let U := ⋃ g ∈ S, {x : α | g • x ≠ x}
  have f : U.Finite := fin.biUnion (fun g _ => h g)
  have fixed (y : α) (hy : y ∉ U) (g : G) : g • y = y := by
    have le : closure S ≤ MulAction.stabilizer G y := by
      apply (closure_le _).mpr
      intro t ht
      apply MulAction.mem_stabilizer_iff.mpr
      exact by_contra fun ne => hy (Set.mem_iUnion₂.mpr ⟨t,ht,ne⟩)
    exact MulAction.mem_stabilizer_iff.mp (le (gen ▸ mem_top g))
  apply (f.insert p).subset
  rintro y ⟨g,rfl⟩
  by_cases hy : g • p ∈ U
  · exact Set.mem_insert_of_mem _ hy
  · have eq := fixed _ hy g⁻¹
    rw [inv_smul_smul] at eq
    exact Set.mem_insert_iff.mpr (Or.inl eq.symm)


theorem residualFix [Group.FG G] [(K G).FiniteIndex] (h : K G ≤ smallMoves G α)
    (p : α) (g : G) (hg : g ∈ K G) : g • p = p := by
  have f := smallOrbit (G := K G) (α := α) (fun u => h u.property) p
  have : (MulAction.stabilizer (K G) p).FiniteIndex := by
    rw [finiteIndex_iff, MulAction.index_stabilizer]
    exact (Set.ncard_pos f |>.mpr ⟨p,MulAction.mem_orbit_self _⟩).ne'
  let u : K G := ⟨g,hg⟩
  have m : u ∈ MulAction.stabilizer (K G) p := by
    rw [finiteIndex_eq_top (MulAction.stabilizer (K G) p)]
    exact mem_top _
  exact MulAction.mem_stabilizer_iff.mp m

theorem twistSmallFix (five : Five G) {a t : G} (gen : closure ({a,t} : Set G) = ⊤)
    (k : ℤ) (test : TwistTest a t k) (f : Set.Finite {p : α | cm a (cj a t) • p ≠ p})
    (p : α) (g : G) (hg : g ∈ K G) : g • p = p := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  obtain ⟨m,index⟩ := twist_normal_generator five gen k test
  apply residualFix _ p g hg
  rw [← m]
  exact normalClosure_le_normal (Set.singleton_subset_iff.mpr f)

omit [MulAction G α] in
/-- A twist representation is small if the adjacent commutator is finitary.
    Both original generators may have infinite support. -/
theorem twistSmallBound (five : Five G) {a t : G} (gen : closure ({a,t} : Set G) = ⊤)
    (k : ℤ) (test : TwistTest a t k) (ρ : G →* Equiv.Perm α)
    (f : Set.Finite {p : α | ρ (cm a (cj a t)) p ≠ p}) :
    Commute (ρ a) (cj (ρ a) (ρ t)) ∧ Finite ρ.range ∧ Nat.card ρ.range ≤ 3125 := by
  let : MulAction G α := MulAction.compHom α ρ
  have le : K G ≤ ρ.ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    exact Equiv.ext (fun p => twistSmallFix five gen k test f p g hg)
  have hc : cm a (cj a t) ∈ K G := by
    rw [← (twist_normal_generator five gen k test).1]
    exact subset_normalClosure (Set.mem_singleton _)
  have eq := MonoidHom.mem_ker.mp (le hc)
  have comm : Commute (ρ a) (cj (ρ a) (ρ t)) := by
    apply Triangle.cm_one_iff.mp
    simpa only [cm,cj,map_inv,map_mul] using eq
  let π := ρ.rangeRestrict
  have sur : Function.Surjective π := MonoidHom.rangeRestrict_surjective ρ
  have comm' : Commute (π a) (cj (π a) (π t)) := Subtype.ext comm.eq
  have ans := commuting_row_card_le_3125 (five_of_surjective five π sur) comm'
  rw [generated_of_surjective gen π sur] at ans
  have e := Subgroup.topEquiv (G := ρ.range)
  exact ⟨comm, @Finite.of_equiv _ _ ans.1 e.toEquiv, (Nat.card_congr e.toEquiv).symm.le.trans ans.2⟩


omit [MulAction G α] in
theorem finiteConjugateTest [Group.FG G] (c : G)
    (hi : (normalClosure ({c} : Set G)).FiniteIndex) :
    ∃ T : Set G, T.Finite ∧ ∀ H : Subgroup G, (∀ t ∈ T, t⁻¹*c*t ∈ H) →
      normalClosure ({c} : Set G) ≤ H := by
  let L := normalClosure ({c} : Set G)
  have : L.FiniteIndex := hi
  have fg : L.FG := (Group.fg_iff_subgroup_fg L).mp inferInstance
  obtain ⟨S,hS,fS⟩ := (Subgroup.fg_iff L).mp fg
  have step (g : G) (hg : g ∈ L) :
      ∃ T : Set G, T.Finite ∧ ∀ H : Subgroup G, (∀ t ∈ T, t⁻¹*c*t ∈ H) → g ∈ H := by
    change g ∈ closure (Group.conjugatesOfSet ({c} : Set G)) at hg
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      obtain ⟨d,hd,hc⟩ := Group.mem_conjugatesOfSet_iff.mp h
      rw [Set.mem_singleton_iff.mp hd] at hc
      obtain ⟨k,rfl⟩ := isConj_iff.mp hc
      refine ⟨{k⁻¹},Set.finite_singleton _,fun H f => ?_⟩
      simpa using f k⁻¹ (Set.mem_singleton _)
    | one => exact ⟨∅,Set.finite_empty,fun H _ => H.one_mem⟩
    | mul x y _ _ hx hy =>
      obtain ⟨A,fA,hA⟩ := hx
      obtain ⟨B,fB,hB⟩ := hy
      exact ⟨A ∪ B,fA.union fB,fun H f => H.mul_mem (hA H (fun t ht => f t (Or.inl ht)))
        (hB H (fun t ht => f t (Or.inr ht)))⟩
    | inv x _ hx =>
      obtain ⟨A,fA,hA⟩ := hx
      exact ⟨A,fA,fun H f => H.inv_mem (hA H f)⟩
  have piece (s : S) := step s.val (hS ▸ subset_closure s.property)
  choose T fT kT using piece
  have : Finite S := fS
  refine ⟨⋃ s, T s, Set.finite_iUnion fT, fun H f => ?_⟩
  change L ≤ H
  rw [← hS]
  exact (closure_le _).mpr (fun s hs => kT ⟨s,hs⟩ H (fun t ht => f t
    (Set.mem_iUnion.mpr ⟨⟨s,hs⟩,ht⟩)))


omit [MulAction G α] in
theorem adjacentIndex (five : Five G) {a t : G} (gen : closure ({a,t} : Set G) = ⊤) :
    let N := normalClosure ({cm a (cj a t)} : Set G)
    N.FiniteIndex ∧ N.index ≤ 3125 := by
  let L := normalClosure ({cm a (cj a t)} : Set G)
  let π := QuotientGroup.mk' L
  have sur := QuotientGroup.mk'_surjective L
  have comm : Commute (π a) (cj (π a) (π t)) := by
    apply Triangle.cm_one_iff.mp
    have e : π (cm a (cj a t)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
    simpa only [cm,cj,map_inv,map_mul] using e
  have ans := commuting_row_card_le_3125 (five_of_surjective five π sur) comm
  rw [generated_of_surjective gen π sur] at ans
  have e := Subgroup.topEquiv (G := G ⧸ L)
  refine ⟨finiteIndex_iff_finite_quotient.mpr (@Finite.of_equiv _ _ ans.1 e.toEquiv),?_⟩
  change L.index ≤ 3125
  rw [index_eq_card]
  exact (Nat.card_congr e.toEquiv).symm.le.trans ans.2

open Free in
/-- The same finite set of tests works in every action, even without any twist. -/
theorem universalOrbitTest :
    ∃ T : Set B, T.Finite ∧ ∀ (X : Type v) (_ : MulAction B X) (p : X),
      (∀ t ∈ T, cm x (cj x y) • (t • p) = t • p) →
      (MulAction.orbit B p).Finite ∧ (MulAction.orbit B p).ncard ≤ 3125 := by
  have : Group.FG B := Group.fg_iff.mpr ⟨_,generated,by simp⟩
  obtain ⟨hi,bd⟩ := adjacentIndex five generated
  obtain ⟨T,fin,test⟩ := finiteConjugateTest _ hi
  refine ⟨T,fin,?_⟩
  intro X act p hp
  have incl := test (MulAction.stabilizer B p) (by
    intro t ht
    apply MulAction.mem_stabilizer_iff.mpr
    rw [mul_smul,mul_smul,hp t ht,inv_smul_smul])
  have ind := finiteIndex_of_le incl
  have b := (index_antitone incl).trans bd
  rw [MulAction.index_stabilizer] at b
  refine ⟨?_,b⟩
  apply Set.finite_of_ncard_ne_zero
  rw [← MulAction.index_stabilizer]
  exact ind.index_ne_zero

#print axioms smallOrbit
#print axioms residualFix
#print axioms twistSmallFix
#print axioms twistSmallBound
#print axioms finiteConjugateTest
#print axioms adjacentIndex
#print axioms universalOrbitTest
end Burnside5.Burnside.Cycles
