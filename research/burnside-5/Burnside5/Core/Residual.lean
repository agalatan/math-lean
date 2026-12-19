-- Burnside5/Core/Residual.lean
import Burnside5.Core.Base
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.FiniteAbelian.Basic

namespace Burnside5

/-!
The finite residual and its centralizer.

The definition of the residual uses all finite-index subgroups. The finite-index
hypothesis on the residual itself is separated from the elementary arguments.
For the Burnside application this hypothesis comes from the restricted problem.
-/

namespace Burnside.Residual

open Subgroup

variable {B D : Type*} [Group B] [Group D]

/-- Intersection of all finite-index subgroups, with no normality condition. -/
def K (B : Type*) [Group B] : Subgroup B :=
  ⨅ H : Subgroup B, ⨅ _ : H.FiniteIndex, H

/-- The centralizer of the finite residual. -/
def C (B : Type*) [Group B] : Subgroup B :=
  centralizer (K B : Set B)

theorem mem_K_iff {b : B} :
    b ∈ K B ↔ ∀ H : Subgroup B, H.FiniteIndex → b ∈ H := by
  simp only [K, mem_iInf]

theorem K_le (H : Subgroup B) [H.FiniteIndex] : K B ≤ H :=
  fun _ hb => mem_K_iff.mp hb H inferInstance

/-- Functoriality uses the preimage of a finite-index subgroup. -/
theorem K_le_comap (f : B →* D) : K B ≤ (K D).comap f := by
  intro b hb
  apply mem_K_iff.mpr
  intro H hH
  exact K_le (H.comap f) hb

instance K_characteristic : (K B).Characteristic :=
  characteristic_iff_le_comap.mpr fun e => K_le_comap e.toMonoidHom

instance C_characteristic : (C B).Characteristic :=
  characteristic_centralizer

theorem finite_image_kills_K [Finite D] (f : B →* D) : K B ≤ f.ker :=
  K_le f.ker

/-- It suffices to intersect normal finite-index subgroups. -/
theorem mem_K_iff_normal {b : B} :
    b ∈ K B ↔ ∀ H : Subgroup B, H.Normal → H.FiniteIndex → b ∈ H := by
  refine ⟨fun hb H _ _ => K_le H hb, fun h => mem_K_iff.mpr ?_⟩
  intro H hH
  exact H.normalCore_le (h H.normalCore inferInstance inferInstance)

/-- Any finite quotient dominating all finite quotients identifies the residual. -/
theorem K_eq_of_maximal_quotient [Finite D] (f : B →* D)
    (h : ∀ H : Subgroup B, H.Normal → H.FiniteIndex → f.ker ≤ H) :
    K B = f.ker :=
  le_antisymm (finite_image_kills_K f)
    (fun _ hb => mem_K_iff_normal.mpr fun H hn hi => h H hn hi hb)

theorem finite_iff_K_eq_bot [(K B).FiniteIndex] : Finite B ↔ K B = ⊥ := by
  refine ⟨fun h => bot_unique (K_le ⊥), fun h => finiteIndex_bot_iff.mp ?_⟩
  rw [← h]
  infer_instance

/-- Every subgroup of finite index in the residual is the full residual. -/
theorem finiteIndex_eq_top [(K B).FiniteIndex] (H : Subgroup (K B)) [H.FiniteIndex] :
    H = ⊤ := by
  have : (H.map (K B).subtype).FiniteIndex := by
    rw [finiteIndex_iff, index_map_subtype]
    exact mul_ne_zero H.index_ne_zero (K B).index_ne_zero
  apply map_subtype_inj.mp
  rw [Subgroup.map_top, range_subtype]
  exact le_antisymm (map_subtype_le H) (K_le _)

/-- The residual has no nontrivial homomorphism to a finite group. -/
theorem hom_eq_one [(K B).FiniteIndex] [Finite D] (f : K B →* D) (b : K B) :
    f b = 1 := by
  apply MonoidHom.mem_ker.mp
  rw [finiteIndex_eq_top f.ker]
  exact mem_top _

theorem torsion_of_five (five : Five B) : IsMulTorsion B :=
  fun b => isOfFinOrder_iff_pow_eq_one.mpr ⟨5, by decide, five b⟩

/-- Schreier gives finite generation of the residual. Its abelianization is
a finitely generated torsion abelian group, so the preceding lemma kills it. -/
theorem perfect_of_torsion [Group.FG B] [(K B).FiniteIndex] (h : IsMulTorsion B) :
    Group.IsPerfect (K B) := by
  have hs := Group.Abelianization.surjective_of (K B)
  have : Group.FG (Group.Abelianization (K B)) := Group.fg_of_surjective hs
  have : Finite (Group.Abelianization (K B)) :=
    CommGroup.finite_of_fg_isMulTorsion _
      (IsMulTorsion.of_surjective hs (h.subgroup (K B)))
  apply Group.subsingleton_abelianization_iff_isPerfect.mp
  constructor
  intro a b
  obtain ⟨a, rfl⟩ := hs a
  obtain ⟨b, rfl⟩ := hs b
  exact (hom_eq_one Group.Abelianization.of a).trans
    (hom_eq_one Group.Abelianization.of b).symm

theorem perfect [Group.FG B] [(K B).FiniteIndex] (five : Five B) :
    Group.IsPerfect (K B) :=
  perfect_of_torsion (torsion_of_five five)

/-- If the finite quotient has class at most n, the residual equals γ_(n+1).
Mathlib starts its numbering with the full subgroup at zero. -/
theorem eq_lowerCentralSeries [Group.FG B] [(K B).FiniteIndex] (five : Five B)
    (n : ℕ) (h : (⊤ : Subgroup (B ⧸ K B)).lowerCentralSeries n = ⊥) :
    K B = (⊤ : Subgroup B).lowerCentralSeries n := by
  have : Group.IsPerfect (K B) := perfect five
  apply le_antisymm
  · have hm : (K B).lowerCentralSeries n ≤ (⊤ : Subgroup B).lowerCentralSeries n := lowerCentralSeries_mono n (show K B ≤ ⊤ from le_top)
    rw [Group.IsPerfect.lowerCentralSeries_eq_top] at hm
    exact hm
  · have hm : ((⊤ : Subgroup B).lowerCentralSeries n).map (QuotientGroup.mk' (K B)) = ⊥ := by
      rw [map_lowerCentralSeries, Subgroup.map_top,
        MonoidHom.range_eq_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
      exact h
    simpa only [QuotientGroup.ker_mk'] using (Subgroup.map_eq_bot_iff _).mp hm

/-- A perfect subgroup equals its own commutator subgroup. The three-subgroups
lemma then upgrades centralization modulo its centralizer to centralization. -/
theorem centralizer_lift {N L : Subgroup B} [Group.IsPerfect N]
    (h : ⁅L, N⁆ ≤ centralizer (N : Set B)) : L ≤ centralizer (N : Set B) := by
  have h₁ : ⁅⁅L, N⁆, N⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr h
  have h₂ : ⁅⁅N, L⁆, N⁆ = ⊥ := by rw [commutator_comm N L, h₁]
  have h₃ : ⁅⁅N, N⁆, L⁆ = ⊥ := commutator_commutator_eq_bot_of_rotate h₂ h₁
  rw [Subgroup.commutator_eq_self, commutator_comm] at h₃
  exact commutator_eq_bot_iff_le_centralizer.mp h₃

theorem cm_eq_one_iff {a b : B} : cm a b = 1 ↔ b * a = a * b := by
  unfold cm cj
  rw [inv_mul_eq_one, mul_assoc, eq_inv_mul_iff_mul_eq]

section FinitelyGenerated

variable [Group.FG B] [(K B).FiniteIndex]

/-- Every subgroup of finite index in the centralizer quotient has trivial
centralizer. The formulation permits any presentation of this quotient. -/
theorem centralizer_eq_bot_of_ker (five : Five B) (q : B →* D)
    (hq : Function.Surjective q) (hk : q.ker = C B)
    (H : Subgroup D) [H.FiniteIndex] : centralizer (H : Set D) = ⊥ := by
  have : Group.IsPerfect (K B) := perfect five
  let L := (centralizer (H : Set D)).comap q
  have hL : L ≤ C B := by
    apply centralizer_lift
    change ⁅L, K B⁆ ≤ C B
    rw [← hk]
    apply commutator_le.mpr
    intro a ha b hb
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    have ha' : q a ∈ centralizer (H : Set D) := ha
    have hb' : q b ∈ H := K_le (H.comap q) hb
    exact (mem_centralizer_iff.mp ha' _ hb').symm
  apply bot_unique
  intro z hz
  obtain ⟨b, rfl⟩ := hq z
  have hb : b ∈ q.ker := hk.symm ▸ hL (show b ∈ L from hz)
  exact MonoidHom.mem_ker.mp hb

theorem centralizer_eq_bot (five : Five B)
    (H : Subgroup (B ⧸ C B)) [H.FiniteIndex] :
    centralizer (H : Set (B ⧸ C B)) = ⊥ :=
  centralizer_eq_bot_of_ker five _ (QuotientGroup.mk'_surjective _) (QuotientGroup.ker_mk' _) H

theorem centralizes_finiteIndex (five : Five B)
    (H : Subgroup (B ⧸ C B)) [H.FiniteIndex] (z : B ⧸ C B)
    (hz : ∀ h ∈ H, cm z h = 1) : z = 1 := by
  have hz' : z ∈ centralizer (H : Set (B ⧸ C B)) :=
    mem_centralizer_iff.mpr fun h hh => cm_eq_one_iff.mp (hz h hh)
  rw [centralizer_eq_bot five H] at hz'
  exact hz'

theorem centerless (five : Five B) : center (B ⧸ C B) = ⊥ := by
  have h := centralizer_eq_bot five (⊤ : Subgroup (B ⧸ C B))
  rwa [coe_top, centralizer_univ] at h

/-- Every surjection onto the centralizer quotient annihilates C. -/
theorem C_le_ker_of_surjective (five : Five B) (f : B →* B ⧸ C B)
    (hf : Function.Surjective f) : C B ≤ f.ker := by
  have : ((K B).map f).FiniteIndex := FiniteIndex.map_of_surjective (K B) hf
  intro z hz
  apply MonoidHom.mem_ker.mpr
  apply centralizes_finiteIndex five ((K B).map f)
  intro h hh
  obtain ⟨k, hk, rfl⟩ := mem_map.mp hh
  rw [cm_eq_one_iff, ← map_mul, ← map_mul]
  exact congrArg f (mem_centralizer_iff.mp hz k hk)

/-- Surjectivity modulo C suffices for an endomorphism to preserve C. -/
theorem preserve_C (five : Five B) (α : B →* B)
    (hα : Function.Surjective ((QuotientGroup.mk' (C B)).comp α)) :
    C B ≤ (C B).comap α := by
  intro z hz
  have h := C_le_ker_of_surjective five _ hα hz
  exact (QuotientGroup.eq_one_iff (N := C B) (α z)).mp (MonoidHom.mem_ker.mp h)

/-- The resulting substitution on the quotient. -/
def descend (five : Five B) (α : B →* B)
    (hα : Function.Surjective ((QuotientGroup.mk' (C B)).comp α)) :
    B ⧸ C B →* B ⧸ C B :=
  QuotientGroup.map _ _ α (preserve_C five α hα)

theorem descend_mk (five : Five B) (α : B →* B)
    (hα : Function.Surjective ((QuotientGroup.mk' (C B)).comp α)) (b : B) :
    descend five α hα (QuotientGroup.mk' (C B) b) = QuotientGroup.mk' (C B) (α b) := rfl

end FinitelyGenerated

/-- A uniform bound on the indices of finite-index normal subgroups suffices.
A subgroup of maximal finite index lies in all finite-index subgroups. -/
theorem finiteIndex_of_bound (n : ℕ)
    (bound : ∀ H : Subgroup B, H.Normal → H.FiniteIndex → H.index ≤ n) :
    (K B).FiniteIndex := by
  classical
  have bound' (H : Subgroup B) [H.FiniteIndex] : H.index ≤ n :=
    (index_antitone H.normalCore_le).trans (bound H.normalCore inferInstance inferInstance)
  let P (i : ℕ) := ∃ H : Subgroup B, H.FiniteIndex ∧ H.index = i
  have ht : P (⊤ : Subgroup B).index := ⟨⊤, inferInstance, rfl⟩
  obtain ⟨M, hM, hmax⟩ := Nat.findGreatest_spec (P := P) (bound' ⊤) ht
  apply finiteIndex_of_le (H := M)
  intro x hx
  apply mem_K_iff.mpr
  intro H hH
  suffices M ≤ H from this hx
  by_contra hn
  have hlt : M ⊓ H < M := lt_of_le_not_ge inf_le_left (fun h => hn (h.trans inf_le_right))
  have hi := index_strictAnti hlt
  rw [hmax] at hi
  exact Nat.findGreatest_is_greatest (P := P) hi (bound' (M ⊓ H))
    ⟨M ⊓ H, inferInstance, rfl⟩

/-- Version accepting a bound on the cardinality of finite quotients. -/
theorem finiteIndex_of_finite_quotient_bound {G : Type*} [Group G] (n : ℕ)
    (bound : ∀ (H : Subgroup G) [H.Normal] [Finite (G ⧸ H)], Nat.card (G ⧸ H) ≤ n) :
    (K G).FiniteIndex := by
  apply finiteIndex_of_bound n
  intro H hn hi
  rw [index_eq_card]
  exact bound H

theorem five_of_surjective (five : Five B) (f : B →* D) (hf : Function.Surjective f) :
    Five D := by
  intro x
  obtain ⟨x, rfl⟩ := hf x
  rw [← map_pow, five, map_one]

theorem generated_of_surjective {x y : B} (gen : closure ({x, y} : Set B) = ⊤)
    (f : B →* D) (hf : Function.Surjective f) :
    closure ({f x, f y} : Set D) = ⊤ := by
  have h := f.map_closure ({x, y} : Set B)
  rw [gen, Subgroup.map_top, MonoidHom.range_eq_top.mpr hf, Set.image_insert_eq,
    Set.image_singleton] at h
  exact h.symm

/-- If the centralizer quotient is trivial, then K is perfect and abelian. -/
theorem finite_of_quotient_trivial [Group.FG B] [(K B).FiniteIndex]
    (five : Five B) (h : ∀ z : B ⧸ C B, z = 1) : Finite B := by
  have : Group.IsPerfect (K B) := perfect five
  have hK : K B ≤ C B := fun z _ => (QuotientGroup.eq_one_iff _).mp (h _)
  have he : ⁅K B, K B⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr hK
  rw [Subgroup.commutator_eq_self] at he
  exact finite_iff_K_eq_bot.mpr he

/-- Commutation of a generating pair in the centralizer quotient suffices. -/
theorem finite_of_cm_eq_one [Group.FG B] [(K B).FiniteIndex] (five : Five B)
    {x y : B ⧸ C B} (gen : closure ({x, y} : Set (B ⧸ C B)) = ⊤)
    (hxy : cm x y = 1) : Finite B := by
  apply finite_of_quotient_trivial five
  have hg : closure ({x, y} : Set (B ⧸ C B)) ≤ centralizer ({x, y} : Set (B ⧸ C B)) := by
    apply (closure_le _).mpr
    intro z hz
    apply mem_centralizer_iff.mpr
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht hz
    rcases hz with rfl | rfl <;> rcases ht with rfl | rfl
    · rfl
    · exact cm_eq_one_iff.mp hxy
    · exact (cm_eq_one_iff.mp hxy).symm
    · rfl
  rw [← centralizer_closure, gen, coe_top, centralizer_univ, centerless five] at hg
  exact fun z => hg (mem_top z)

end Burnside.Residual

end Burnside5
