-- Burnside5/Core/FC.lean
import Burnside5.Core.Recover
import Burnside5.Core.FCNormal

namespace Burnside5

/-!
For a finitely generated group of exponent five, the union of its finite
normal subgroups has a quotient with trivial FC-centre. Indeed, if an element
centralizes a finite-index subgroup modulo this union, it does so modulo
one finite normal subgroup, by Schreier's lemma. Apply the finite-conjugacy
lemma in that intermediate quotient, and pull the finite normal subgroup back.

This gives the forward Burnside implication independently of any bound on
the orders of finite quotients.
-/

namespace Burnside.FC
open Subgroup Residual
universe u
variable {B : Type u} [Group B]

private theorem finite_join (M N : Subgroup B) [Finite M] [Finite N] [N.Normal] :
    Finite ↥(M ⊔ N : Subgroup B) := by
  let f : M × N → ↥(M ⊔ N : Subgroup B) := fun p =>
    ⟨p.1.val * p.2.val, mem_sup_of_normal_right.mpr ⟨_,p.1.property,_,p.2.property,rfl⟩⟩
  apply Finite.of_surjective f
  intro z
  obtain ⟨a,ha,b,hb,h⟩ := mem_sup_of_normal_right.mp z.property
  exact ⟨(⟨a,ha⟩,⟨b,hb⟩), Subtype.ext h⟩

/-- Union of all finite normal subgroups. -/
def radical (B : Type*) [Group B] : Subgroup B where
  carrier := {x | ∃ M : Subgroup B, M.Normal ∧ Finite M ∧ x ∈ M}
  one_mem' := ⟨⊥, inferInstance, inferInstance, Subgroup.one_mem _⟩
  inv_mem' := by
    rintro a ⟨M,hn,hf,ha⟩
    exact ⟨M,hn,hf,M.inv_mem ha⟩
  mul_mem' := by
    rintro a b ⟨M,hn,hf,ha⟩ ⟨N,hn',hf',hb⟩
    exact ⟨M ⊔ N, inferInstance, finite_join M N,
      mem_sup_of_normal_right.mpr ⟨a,ha,b,hb,rfl⟩⟩

instance radical_normal : (radical B).Normal := by
  constructor
  rintro a ⟨M,hn,hf,ha⟩ g
  exact ⟨M,hn,hf,hn.conj_mem _ ha g⟩

/-- Every finite subset of the radical is contained in a single finite
normal subgroup. -/
theorem finite_normal_cover {s : Set B} (hs : s.Finite) (h : s ⊆ radical B) :
    ∃ M : Subgroup B, M.Normal ∧ Finite M ∧ s ⊆ M := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨⊥,inferInstance,inferInstance,Set.empty_subset _⟩
  | @insert a s _ hs ih =>
    obtain ⟨M,hn,hf,hm⟩ := ih (Set.Subset.trans (Set.subset_insert a s) h)
    obtain ⟨N,hn',hf',ha⟩ := h (Set.mem_insert a s)
    refine ⟨M ⊔ N,inferInstance,finite_join M N,?_⟩
    intro b hb
    rcases Set.mem_insert_iff.mp hb with rfl | hb
    · exact (show N ≤ M ⊔ N from le_sup_right) ha
    · exact (show M ≤ M ⊔ N from le_sup_left) (hm hb)

/-- A finite subgroup in a quotient by a finite normal subgroup has finite
preimage. -/
private theorem finite_pullback (M : Subgroup B) [M.Normal] [Finite M]
    (N : Subgroup (B ⧸ M)) [Finite N] :
    Finite (N.comap (QuotientGroup.mk' M)) := by
  let q := QuotientGroup.mk' M
  let p := Function.surjInv (QuotientGroup.mk'_surjective M)
  have hp (z) : q (p z) = z := Function.surjInv_eq (QuotientGroup.mk'_surjective M) z
  let L := N.comap q
  have hm (z : L) : (p (q z.val))⁻¹ * z.val ∈ M :=
    QuotientGroup.eq.mp (hp _)
  let f : L → N × M := fun z => (⟨q z.val,z.property⟩,⟨_,hm z⟩)
  apply Finite.of_injective f
  intro u v huv
  have e : q u.val = q v.val := congrArg (fun w : N × M => w.1.val) huv
  have eq : (p (q u.val))⁻¹ * u.val = (p (q v.val))⁻¹ * v.val :=
    congrArg (fun w : N × M => w.2.val) huv
  rw [e] at eq
  exact Subtype.ext (mul_left_cancel eq)

private theorem comm_mod (M : Subgroup B) [M.Normal] {z w : B} :
    cm z w ∈ M ↔ cm (QuotientGroup.mk' M z) (QuotientGroup.mk' M w) = 1 := by
  rw [← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' M (cm z w) = 1 ↔ _
  simp only [cm,cj,map_inv,map_mul]

/-- Pull a centralizer condition down to a quotient by a finite normal
subgroup. Only finitely many commutators need to be controlled. -/
theorem approximate [Group.FG B] (z : B) (L : Subgroup B) [L.FiniteIndex]
    (h : ∀ w ∈ L, cm z w ∈ radical B) :
    ∃ M : Subgroup B, ∃ _ : M.Normal, Finite M ∧
      (centralizer ({QuotientGroup.mk' M z} : Set (B ⧸ M))).FiniteIndex := by
  obtain ⟨s,gen,hs⟩ := (Subgroup.fg_iff L).mp ((Group.fg_iff_subgroup_fg L).mp inferInstance)
  have hsub : cm z '' s ⊆ radical B := by
    rintro _ ⟨a,ha,rfl⟩
    exact h a (gen ▸ subset_closure ha)
  obtain ⟨M,hn,hf,hM⟩ := finite_normal_cover (hs.image (cm z)) hsub
  let q := QuotientGroup.mk' M
  have : (L.map q).FiniteIndex :=
    FiniteIndex.map_of_surjective L (QuotientGroup.mk'_surjective M)
  refine ⟨M,hn,hf,finiteIndex_of_le (H := L.map q) ?_⟩
  rw [← gen, MonoidHom.map_closure]
  apply (closure_le _).mpr
  rintro _ ⟨a,ha,rfl⟩
  apply mem_centralizer_singleton_iff.mpr
  exact (Square.cm_eq_one.mp ((comm_mod M).mp (hM ⟨a,ha,rfl⟩))).symm

/-- The radical quotient has trivial FC-centre. -/
theorem rigid [Group.FG B] (five : Five B) :
    Recover.Rigid (B ⧸ radical B) := by
  intro H hH z hz
  let π := QuotientGroup.mk' (radical B)
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (radical B) z
  have hc : ∀ b ∈ H.comap π, cm a b ∈ radical B := by
    intro b hb
    exact (comm_mod _).mpr (hz _ hb)
  obtain ⟨M,hn,hf,hi⟩ := approximate a (H.comap π) hc
  let q := QuotientGroup.mk' M
  have hq := five_of_surjective five q (QuotientGroup.mk'_surjective M)
  obtain ⟨N,hn',hf',ha⟩ := in_finite_normal hq (q a)
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact ⟨N.comap q, inferInstance, finite_pullback M N, ha⟩

theorem radical_iff_finiteIndex (five : Five B) (a : B) :
    a ∈ radical B ↔ (centralizer ({a} : Set B)).FiniteIndex := by
  constructor
  · rintro ⟨N,hn,hf,ha⟩
    rw [finiteIndex_iff_finite_conjugates]
    apply (Set.toFinite (N : Set B)).subset
    intro b hb
    obtain ⟨c,rfl⟩ := isConj_iff.mp hb
    exact hn.conj_mem _ ha c
  · intro h
    exact in_finite_normal five a

/-- A surjection to a rigid group kills every finite normal subgroup. -/
theorem radical_le_ker {D : Type*} [Group D] (five : Five D) (rig : Recover.Rigid D)
    (f : B →* D) (hf : Function.Surjective f) : radical B ≤ f.ker := by
  rintro a ⟨M,hn,hf',ha⟩
  have hm : f a ∈ radical D :=
    ⟨M.map f, hn.map _ hf, Finite.of_surjective _ (f.subgroupMap_surjective M),
      mem_map.mpr ⟨a,ha,rfl⟩⟩
  have hi := (radical_iff_finiteIndex five (f a)).mp hm
  apply MonoidHom.mem_ker.mpr
  apply rig (centralizer ({f a} : Set D))
  intro b hb
  exact Square.cm_eq_one.mpr (mem_centralizer_singleton_iff.mp hb).symm

/-- Every generating pair lifts to an endomorphism of the radical quotient. -/
theorem pairLifts (five : Five B) (rig : Recover.Rigid (B ⧸ radical B))
    {x y : B} (free : ∀ a b : B, ∃ f : B →* B, f x = a ∧ f y = b) :
    PairLifts (QuotientGroup.mk' (radical B) x) (QuotientGroup.mk' (radical B) y) := by
  let π := QuotientGroup.mk' (radical B)
  intro s t gen
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (radical B) s
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (radical B) t
  obtain ⟨α, hx, hy⟩ := free a b
  have hα : Function.Surjective (π.comp α) := by
    apply MonoidHom.range_eq_top.mp
    apply top_of_contains_pair gen
    · exact ⟨x, by simp only [MonoidHom.comp_apply, hx, π]⟩
    · exact ⟨y, by simp only [MonoidHom.comp_apply, hy, π]⟩
  have hπ := five_of_surjective five π (QuotientGroup.mk'_surjective _)
  refine ⟨QuotientGroup.lift _ _ (radical_le_ker hπ rig _ hα), ?_, ?_⟩
  · change π (α x) = π a
    rw [hx]
  · change π (α y) = π b
    rw [hy]

theorem trivial_of_commute (rig : Recover.Rigid B) {x y : B}
    (gen : closure ({x,y} : Set B) = ⊤) (h : cm x y = 1) :
    ∀ z : B, z = 1 := by
  have hc : closure ({x,y} : Set B) ≤ centralizer ({x,y} : Set B) := by
    apply (closure_le _).mpr
    intro a ha
    apply mem_centralizer_iff.mpr
    intro b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact cm_eq_one_iff.mp h
    · exact (cm_eq_one_iff.mp h).symm
    · rfl
  rw [← centralizer_closure, gen] at hc
  intro z
  apply rig ⊤
  intro a ha
  exact cm_eq_one_iff.mpr (mem_centralizer_iff.mp (hc (mem_top z)) a ha)

/-- For a finitely generated group, triviality of the radical quotient
implies finiteness of the entire group. -/
theorem finite_of_trivial [Group.FG B] (h : ∀ a : B ⧸ radical B, a = 1) :
    Finite B := by
  obtain ⟨s,gen,hs⟩ := Group.fg_iff.mp (inferInstance : Group.FG B)
  have incl : s ⊆ radical B := fun z _ => (QuotientGroup.eq_one_iff _).mp (h _)
  obtain ⟨M,_,hf,hm⟩ := finite_normal_cover hs incl
  have le : ⊤ ≤ M := gen ▸ (closure_le M).mpr hm
  exact Finite.of_injective (fun z : B => (⟨z,le (mem_top z)⟩ : M))
    (fun _ _ h => congrArg Subtype.val h)

/-- Reduce a word identity on a relatively free marked group to the rigid
case, with no restricted Burnside hypothesis. -/
theorem transfer {x y : B} (five : Five B) (gen : closure ({x,y} : Set B) = ⊤)
    (free : ∀ a b : B, ∃ f : B →* B, f x = a ∧ f y = b)
    (law : Words.omega x y = 1)
    (r : ∀ {G : Type u} [Group G] {a b : G}, Five G →
      closure ({a,b} : Set G) = ⊤ → PairLifts a b → Recover.Rigid G →
      Law.Holds G → cm a b = 1) : Finite B := by
  have : Group.FG B := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  let π := QuotientGroup.mk' (radical B)
  have surj := QuotientGroup.mk'_surjective (radical B)
  have fg := generated_of_surjective gen π surj
  have h := rigid five
  have hc := r (five_of_surjective five π surj) fg (pairLifts five h free) h
    (Recover.on_quotient free law π surj)
  exact finite_of_trivial (trivial_of_commute h fg hc)

end Burnside.FC

end Burnside5
