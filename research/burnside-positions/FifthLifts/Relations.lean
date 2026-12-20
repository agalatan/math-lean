-- codex-2f29. An equation among commuting fifth powers detects ordinary finiteness.
import ReadFiber
namespace Fifth.Lamp
open Subgroup Burnside5.Burnside Free
open scoped Classical commutatorElement

variable {E : Type*} [Group E]

theorem products (h : ∀ g : E, g^25 = 1) (k : ∀ u v : E, Commute (u^5) (v^5))
    (l : List E) : (Power42.powers l)^5 = 1 := by
  induction l with
  | nil => simp [Power42.powers]
  | cons a l ih =>
    have c : Commute (a^5) (Power42.powers l) := by
      unfold Power42.powers
      apply Commute.list_prod_right
      intro b hb
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
      exact k _ _
    change (a^5 * Power42.powers l)^5 = 1
    rw [c.mul_pow,ih,mul_one,← pow_mul]
    exact h a

theorem finite_law (fin : Finite B) (h : ∀ g : E, g^25 = 1)
    (k : ∀ u v : E, Commute (u^5) (v^5)) (u v : E) :
    (FortyTwo.word u v)^5 = 1 := by
  let f : FreeGroup Bool →* E := FreeGroup.lift (fun b => if b then v else u)
  have ex : f (FreeGroup.of false) = u := by simp [f]
  have ey : f (FreeGroup.of true) = v := by simp [f]
  obtain ⟨l,e⟩ := Power42.finite_iff_list.mp fin
  have t := congrArg f e
  rw [Power42.target,FortyTwo.naturality,ex,ey] at t
  rw [← t]
  have m : f (Power42.powers l) = Power42.powers (l.map f) := by
    simp [Power42.powers,MonoidHom.map_list_prod,List.map_map,Function.comp_def]
  rw [m]
  exact products h k _

theorem criterion : Finite B ↔
    ∀ (D : Type) [Group D], (∀ g : D, g^25 = 1) →
    (∀ a b : D, Commute (a^5) (b^5)) →
    ∀ a b : D, a^5 = 1 → b^5 = 1 → (FortyTwo.word a b)^5 = 1 := by
  constructor
  · exact fun fin _ _ h k a b _ _ => finite_law fin h k a b
  · intro l
    exact fifth_iff.mp
      (l (Ext B) (twentyFive five) (commute_five five) (X x) (Y y)
        (X_five five x) (Y_five five y))

abbrev F₂ := FreeGroup Bool

def seeds : Set F₂ :=
  {FreeGroup.of false ^ 5, FreeGroup.of true ^ 5} ∪
  Set.range (fun u : F₂ => u ^ 25) ∪
  Set.range (fun p : F₂ × F₂ => ⁅p.1 ^ 5,p.2 ^ 5⁆)

def R : Subgroup F₂ := normalClosure seeds

instance : R.Normal := by unfold R; infer_instance

theorem fifth_relations : Power42.target ^ 5 ∈ R ↔ Finite B := by
  constructor
  · intro hr
    let f : F₂ →* Ext B := FreeGroup.lift (fun b => if b then Y y else X x)
    have ex : f (FreeGroup.of false) = X x := by simp [f]
    have ey : f (FreeGroup.of true) = Y y := by simp [f]
    have le : R ≤ f.ker := by
      apply normalClosure_le_normal
      intro z hz
      rw [SetLike.mem_coe,MonoidHom.mem_ker]
      rcases hz with ((e|e)|⟨u,rfl⟩)|⟨⟨u,v⟩,rfl⟩
      · rw [e,map_pow,ex,X_five five]
      · rw [Set.mem_singleton_iff.mp e,map_pow,ey,Y_five five]
      · rw [map_pow,twentyFive five]
      · change f ⁅u^5,v^5⁆ = 1
        rw [map_commutatorElement,map_pow,map_pow]
        exact commutatorElement_eq_one_iff_commute.mpr (commute_five five _ _)
    have q := MonoidHom.mem_ker.mp (le hr)
    rw [map_pow,Power42.target,FortyTwo.naturality,ex,ey] at q
    exact fifth_iff.mp q
  · intro fin
    let f := QuotientGroup.mk' R
    have sur : Function.Surjective f := QuotientGroup.mk'_surjective _
    have a (v : F₂) (hv : v ∈ seeds) : f v = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure hv)
    have e : ∀ g : F₂ ⧸ R, g^25 = 1 := by
      intro g
      obtain ⟨u,rfl⟩ := sur g
      rw [← map_pow]
      exact a _ (Or.inl (Or.inr ⟨u,rfl⟩))
    have c : ∀ u v : F₂ ⧸ R, Commute (u^5) (v^5) := by
      intro u v
      obtain ⟨s,rfl⟩ := sur u
      obtain ⟨t,rfl⟩ := sur v
      apply commutatorElement_eq_one_iff_commute.mp
      rw [← map_pow,← map_pow,← map_commutatorElement]
      exact a _ (Or.inr ⟨(s,t),rfl⟩)
    apply (QuotientGroup.eq_one_iff _).mp
    change f (Power42.target ^ 5) = 1
    rw [map_pow,Power42.target,FortyTwo.naturality]
    exact finite_law fin e c _ _

#print axioms products
#print axioms finite_law
#print axioms criterion
#print axioms fifth_relations
end Fifth.Lamp
