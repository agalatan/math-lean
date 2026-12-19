-- Burnside5/Core/LFRadical.lean
import Mathlib.GroupTheory.Schreier

namespace Burnside5

/-!
The locally finite radical of a group. No exponent or finite generation
assumption is needed. The key extension argument uses Schreier's lemma
inside each finitely generated subgroup.
-/

namespace Burnside.LF
open Subgroup
variable {G D : Type*} [Group G] [Group D]

/-- Every finitely generated subgroup is finite. -/
def Local (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Finite H

theorem local_of_finite (G : Type*) [Group G] [Finite G] : Local G :=
  fun _ _ => inferInstance

theorem Local.finite (h : Local G) [Group.FG G] : Finite G := by
  have : Finite (⊤ : Subgroup G) := h _ (Group.fg_def.mp inferInstance)
  exact Finite.of_injective (fun x : G => (⟨x,mem_top _⟩ : (⊤ : Subgroup G)))
    (fun _ _ he => congrArg Subtype.val he)

theorem Local.finite_range (h : Local D) [Group.FG G] (f : G →* D) : Finite f.range :=
  h _ ((Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective f.rangeRestrict_surjective))

theorem Local.finite_of_injective (h : Local D) [Group.FG G] (f : G →* D)
    (hf : Function.Injective f) : Finite G := by
  have := h.finite_range f
  exact Finite.of_injective f.rangeRestrict (fun _ _ e => hf (congrArg Subtype.val e))

theorem Local.of_injective (h : Local D) (f : G →* D) (hf : Function.Injective f) :
    Local G := by
  intro H fg
  have : Group.FG H := (Group.fg_iff_subgroup_fg _).mpr fg
  exact h.finite_of_injective (f.comp H.subtype) (hf.comp H.subtype_injective)

theorem Local.mono {M N : Subgroup G} (h : Local N) (le : M ≤ N) : Local M :=
  h.of_injective (inclusion le) (inclusion_injective le)

/-- Lift a finite generating set along a surjection. -/
theorem Local.of_surjective (h : Local G) (f : G →* D) (hf : Function.Surjective f) :
    Local D := by
  intro H fg
  obtain ⟨s,gen,hs⟩ := (Subgroup.fg_iff H).mp fg
  let t := Function.surjInv hf '' s
  have : Finite (closure t) :=
    h _ ((Subgroup.fg_iff _).mpr ⟨t,rfl,hs.image _⟩)
  have he : (closure t).map f = H := by
    rw [MonoidHom.map_closure,show t = Function.surjInv hf '' s from rfl,Set.image_image]
    simp only [Function.surjInv_eq,Set.image_id',gen]
  rw [← he]
  exact Finite.of_surjective _ (f.subgroupMap_surjective _)

theorem Local.map {M : Subgroup G} (h : Local M) (f : G →* D) : Local (M.map f) :=
  h.of_surjective _ (f.subgroupMap_surjective M)

/-- The preimage of a locally finite subgroup under a homomorphism
with locally finite kernel is locally finite. -/
theorem Local.comap {M : Subgroup D} (h : Local M) (f : G →* D)
    (hk : Local f.ker) : Local (M.comap f) := by
  intro H fg
  have : Group.FG H := (Group.fg_iff_subgroup_fg _).mpr fg
  let i := (M.comap f).subtype.comp H.subtype
  let q := (f.comp i).codRestrict M (fun x => x.val.property)
  have := h.finite_range q
  have hi : q.ker.FiniteIndex :=
    finiteIndex_iff_finite_quotient.mpr
      (Finite.of_injective _ (QuotientGroup.quotientKerEquivRange q).injective)
  let r : q.ker →* f.ker := (i.comp q.ker.subtype).codRestrict f.ker fun x =>
    MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp x.property))
  have hr : Function.Injective r := by
    intro a b e
    exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun u : f.ker => u.val) e)))
  exact (finite_iff_finite_and_finiteIndex q.ker).mpr ⟨hk.finite_of_injective r hr,hi⟩

/-- Extensions of locally finite groups are locally finite. -/
theorem Local.extension (f : G →* D) (hk : Local f.ker) (h : Local D) : Local G := by
  have hd : Local (⊤ : Subgroup D) := h.of_injective _ (⊤ : Subgroup D).subtype_injective
  have e := hd.comap f hk
  rw [Subgroup.comap_top] at e
  exact e.of_surjective _ (show Function.Surjective (⊤ : Subgroup G).subtype from
    fun x => ⟨⟨x,mem_top _⟩,rfl⟩)

/-- The join is locally finite if the second subgroup is normal. -/
theorem Local.sup {M N : Subgroup G} [N.Normal] (hm : Local M) (hn : Local N) :
    Local ↥(M ⊔ N : Subgroup G) := by
  let q := QuotientGroup.mk' N
  have he : q.ker = N := QuotientGroup.ker_mk' _
  have h := (hm.map q).comap q (he.symm ▸ hn)
  rwa [Subgroup.comap_map_eq,he] at h

/-- The union of the locally finite normal subgroups. -/
def radical (G : Type*) [Group G] : Subgroup G where
  carrier := {x | ∃ M : Subgroup G, M.Normal ∧ Local M ∧ x ∈ M}
  one_mem' := ⟨⊥,inferInstance,local_of_finite _,Subgroup.one_mem _⟩
  inv_mem' := by
    rintro a ⟨M,hn,hf,ha⟩
    exact ⟨M,hn,hf,M.inv_mem ha⟩
  mul_mem' := by
    rintro a b ⟨M,hn,hf,ha⟩ ⟨N,hn',hf',hb⟩
    exact ⟨M ⊔ N,inferInstance,hf.sup hf',
      mem_sup_of_normal_right.mpr ⟨a,ha,b,hb,rfl⟩⟩

instance radical_normal : (radical G).Normal := by
  constructor
  rintro a ⟨M,hn,hf,ha⟩ g
  exact ⟨M,hn,hf,hn.conj_mem _ ha g⟩

theorem le_radical {H : Subgroup G} [H.Normal] (h : Local H) : H ≤ radical G :=
  fun _ hx => ⟨H,inferInstance,h,hx⟩

/-- Finitely many elements of the radical lie in a common locally finite
normal subgroup. -/
theorem finite_cover {s : Set G} (hs : s.Finite) (h : s ⊆ radical G) :
    ∃ M : Subgroup G, M.Normal ∧ Local M ∧ s ⊆ M := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨⊥,inferInstance,local_of_finite _,Set.empty_subset _⟩
  | @insert a s _ hs ih =>
    obtain ⟨M,hn,hf,hm⟩ := ih (Set.Subset.trans (Set.subset_insert a s) h)
    obtain ⟨N,hn',hf',ha⟩ := h (Set.mem_insert a s)
    refine ⟨M ⊔ N,inferInstance,hf.sup hf',?_⟩
    intro b hb
    rcases Set.mem_insert_iff.mp hb with rfl | hb
    · exact (show N ≤ M ⊔ N from le_sup_right) ha
    · exact (show M ≤ M ⊔ N from le_sup_left) (hm hb)

/-- The union is itself locally finite. -/
theorem local_radical (G : Type*) [Group G] : Local (radical G) := by
  intro H fg
  have : Group.FG H := (Group.fg_iff_subgroup_fg _).mpr fg
  obtain ⟨s,gen,hs⟩ := (Subgroup.fg_iff H).mp fg
  let i := (radical G).subtype
  have incl : i '' s ⊆ radical G := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  obtain ⟨M,_,hm,hM⟩ := finite_cover (hs.image i) incl
  have le : H.map i ≤ M := by
    rw [← gen,MonoidHom.map_closure]
    exact (closure_le _).mpr hM
  exact hm.finite_of_injective ((inclusion le).comp (i.subgroupMap H))
    ((inclusion_injective le).comp (i.subgroupMap_injective H (radical G).subtype_injective))

theorem map_radical_le (f : G →* D) (hf : Function.Surjective f) :
    (radical G).map f ≤ radical D := by
  have : ((radical G).map f).Normal := radical_normal.map _ hf
  exact le_radical ((local_radical G).map f)

/-- A surjection with locally finite kernel pulls the radical back exactly. -/
theorem comap_radical_eq (f : G →* D) (hf : Function.Surjective f) (hk : Local f.ker) :
    (radical D).comap f = radical G :=
  le_antisymm (le_radical ((local_radical D).comap f hk))
    (map_le_iff_le_comap.mp (map_radical_le f hf))

/-- The locally finite radical of the quotient is trivial. -/
theorem quotient (G : Type*) [Group G] : radical (G ⧸ radical G) = ⊥ := by
  let q := QuotientGroup.mk' (radical G)
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have ker : q.ker = radical G := QuotientGroup.ker_mk' _
  have hk : Local q.ker := ker.symm ▸ local_radical G
  have e := congrArg (Subgroup.map q) (comap_radical_eq q sur hk)
  rw [map_comap_eq_self_of_surjective sur] at e
  exact e.trans ((Subgroup.map_eq_bot_iff _).mpr ker.symm.le)

end Burnside.LF

end Burnside5
