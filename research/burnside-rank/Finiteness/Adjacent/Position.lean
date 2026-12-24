import Compression

namespace Burnside5.Burnside.Last.Compression
open Subgroup Triangle Residual FortyTwo
variable {G : Type} [Group G]

/-- A consequence of MixedPartners §§1–4, external here. For two normally
cofinite elements that commute, in a two-generator group, the set
of mixed finite-pair positions is a subgroup. If it is all positions then
the second element has finite normal closure, so the group is finite. -/
def Positions : Prop := ∀ (L : Type) [Group L], Five L → (∃ i j : L, closure ({i,j} : Set L) = ⊤) →
    ∀ u v : L, (normalClosure ({u} : Set L)).FiniteIndex →
    (normalClosure ({v} : Set L)).FiniteIndex → Commute u v →
    ∃ H : Subgroup L, (∀ t, Commute (cj u t) v → t ∈ H) ∧ (H = ⊤ → Finite L)

set_option maxHeartbeats 1600000 in
private theorem full {p q : G} (h : Five G)
    (gen : closure ({p,q} : Set G) = ⊤)
    (u : Commute (core p q) (mark p q))
    (v : Commute (cj (core p q) (half p q)) (mark p q))
    (pos : Positions) : Finite G := by
  have indexed (a : G) (suff : ∀ (D : Type) [Group D], Five D →
      ∀ f : G →* D, closure ({f p,f q} : Set D) = ⊤ → f a = 1 → Finite D) :
      (normalClosure ({a} : Set G)).FiniteIndex := by
    apply finiteIndex_iff_finite_quotient.mpr
    let N := normalClosure ({a} : Set G)
    let f := QuotientGroup.mk' N
    have sur : Function.Surjective f := QuotientGroup.mk'_surjective N
    exact suff _ (five_of_surjective h f sur) f (generated_of_surjective gen f sur)
      ((QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _)))
  have hi : (normalClosure ({core p q} : Set G)).FiniteIndex := by
    apply indexed
    intro D _ hd f g e
    have u' : r (f p) ((f p)⁻¹ * f q) = 1 := by
      have fr (a b : D) : r a (a⁻¹*b) = core a b := by unfold r core half; group
      rw [fr]
      simpa only [core,half,map_mul,map_inv] using e
    have gg : closure ({f p,(f p)⁻¹ * f q} : Set D) = ⊤ := by
      apply top_unique
      rw [← g]
      apply (closure_le _).mpr
      apply Set.pair_subset_iff.mpr
      let S := closure ({f p,(f p)⁻¹ * f q} : Set D)
      have a : f p ∈ S := subset_closure (by simp)
      have b : (f p)⁻¹ * f q ∈ S := subset_closure (by simp)
      exact ⟨a,by simpa using S.mul_mem a b⟩
    exact r_finite hd gg (by rw [u']; exact one_mem _)
  have hj : (normalClosure ({mark p q} : Set G)).FiniteIndex := by
    apply indexed
    intro D _ hd f g e
    simp only [mark,map_mul,map_inv] at e
    have eq : f q = f p * f p := by
      calc
        _ = f p * (f p * (f q)⁻¹ * f p)⁻¹ * f p := by group
        _ = _ := by rw [e]; simp
    have fc : Finite (zpowers (f p)) :=
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by decide, hd (f p)⟩).finite_zpowers
    have le : (⊤ : Subgroup D) ≤ zpowers (f p) := by
      rw [← g,eq]
      exact (closure_le _).mpr (Set.pair_subset_iff.mpr
        ⟨mem_zpowers _, (zpowers (f p)).mul_mem (mem_zpowers _) (mem_zpowers _)⟩)
    have : Finite (⊤ : Subgroup D) :=
      Set.finite_coe_iff.mpr ((Set.finite_coe_iff.mp fc).subset le)
    exact Finite.of_surjective (⊤ : Subgroup D).subtype fun z ↦ ⟨⟨z,mem_top z⟩,rfl⟩
  obtain ⟨H,mem,fin⟩ := pos G h ⟨p,q,gen⟩ _ _ hi hj u
  have a := mem (core p q) (by rwa [cj_fix (Commute.refl _)])
  have b := mem (mark p q) (by rwa [cj_fix u])
  have pq := generate h a b (mem _ v)
  apply fin
  apply top_unique
  rw [← gen]
  exact (closure_le _).mpr (Set.pair_subset_iff.mpr pq)

open Free

theorem finite_of_76 (pos : Positions) (e : cm (near x y) (short x y) = 1) : Finite B := by
  let p := cm y x
  let q := cj p x
  let L := closure ({p,q} : Set B)
  let a : L := ⟨p,subset_closure (by simp)⟩
  let b : L := ⟨q,subset_closure (by simp)⟩
  have gen : closure ({a,b} : Set L) = ⊤ := by
    apply Subgroup.map_injective L.subtype_injective
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton, Subgroup.map_top,
      Subgroup.range_subtype]
    rfl
  have f : Finite L := by
    apply full (fun z : L => Subtype.ext (five z.val)) gen _ _ pos
    · have h := cm_one_iff.mp e
      rw [factor] at h
      exact show core a b * mark a b = mark a b * core a b from Subtype.ext h.eq
    · have h := second e
      rw [factor] at h
      exact show cj (core a b) (half a b) * mark a b =
        mark a b * cj (core a b) (half a b) from Subtype.ext h.eq
  have g := (Engel.step five y x).mp ((Single.adjacent five p x).mp f)
  rw [Set.pair_comm,generated] at g
  exact Finite.of_surjective (⊤ : Subgroup B).subtype fun z ↦ ⟨⟨z,mem_top z⟩,rfl⟩

#print axioms finite_of_76
end Burnside5.Burnside.Last.Compression
