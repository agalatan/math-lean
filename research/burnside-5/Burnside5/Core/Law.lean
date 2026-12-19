-- Burnside5/Core/Law.lean
import Burnside5.Core.Free
import Burnside5.Core.Input

namespace Burnside5

/-!
Endomorphic values of the single word. The hypotheses on the largest finite
quotient and on finiteness of the quotient by word values are kept explicit.
-/

namespace Burnside.Law

open Burnside.Words Burnside.Free Burnside.Residual Subgroup

section WordMaps

variable {G D : Type*} [Group G] [Group D] (f : G →* D)

private theorem map_cj (u v : G) : f (cj u v) = cj (f u) (f v) := by
  simp only [cj, map_mul, map_inv]

private theorem map_cm (u v : G) : f (cm u v) = cm (f u) (f v) := by
  simp only [cm, map_cj, map_mul, map_inv]

private theorem map_mid (u v : G) : f (mid u v) = mid (f u) (f v) := by
  simp only [mid, map_mul, map_inv, map_pow]

theorem map_M (u v : G) : f (M u v) = M (f u) (f v) := by
  simp only [M, Q, Input.map_L, map_cm, map_cj, map_inv, map_mul, map_pow]

theorem map_d (u v : G) : f (d u v) = d (f u) (f v) := by
  simp only [d, map_M, map_cj, map_pow]

theorem map_corr (u v : G) : f (corr u v) = corr (f u) (f v) := by
  simp only [corr, Ac, T, Words.D, c, map_cm, map_cj, map_mul, map_inv, map_pow]

theorem map_F (u v : G) : f (F u v) = F (f u) (f v) := by
  simp only [F, piAll, psigma, piY, prho, pj, map_mid, map_corr, map_inv, map_pow]

theorem map_omega (u v : G) : f (Words.omega u v) = Words.omega (f u) (f v) := by
  simp only [Words.omega, X, Y, Z, V1, U1, D0, map_mid, map_F, map_M, map_d,
    Input.map_L, map_inv, map_mul, map_pow]

end WordMaps

/-- The law in a target group quantifies over all evaluations. -/
def Holds (G : Type*) [Group G] : Prop := ∀ u v : G, Words.omega u v = 1

/-- For every pair, its generated subgroup is finite. -/
def FinitePairs (G : Type*) [Group G] : Prop :=
  ∀ u v : G, Finite (closure ({u, v} : Set G))

theorem holds_iff : Holds B ↔ Words.omega x y = 1 := by
  constructor
  · exact fun h => h x y
  · intro h u v
    have e := congrArg (lift five u v) h
    simpa only [map_omega, lift_x, lift_y, map_one] using e

/-- Plain subgroup generation suffices because the set is closed under conjugacy. -/
def values : Set B := Set.range fun α : B →* B => α (Words.omega x y)
def J : Subgroup B := closure values

theorem mem_values (α : B →* B) : α (Words.omega x y) ∈ values :=
  ⟨α, rfl⟩

theorem omega_mem_J : Words.omega x y ∈ J :=
  subset_closure (mem_values (MonoidHom.id B))

theorem J_fully_invariant (f : B →* B) : J ≤ J.comap f := by
  apply (closure_le _).mpr
  rintro _ ⟨α, rfl⟩
  exact subset_closure (mem_values (f.comp α))

instance J_normal : J.Normal := by
  constructor
  intro u hu g
  exact J_fully_invariant (MulAut.conj g).toMonoidHom hu

theorem J_le_K (h : Words.omega x y ∈ K B) : J ≤ K B := by
  apply (closure_le _).mpr
  rintro _ ⟨α, rfl⟩
  exact K_le_comap α h

theorem J_eq_K (h : Words.omega x y ∈ K B) (hfin : Finite (B ⧸ J)) : J = K B := by
  let : J.FiniteIndex := finiteIndex_of_finite_quotient
  exact le_antisymm (J_le_K h) (K_le J)

theorem J_quotient_five : Five (B ⧸ J) := by
  intro u
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective J u
  rw [← map_pow, five, map_one]

theorem J_quotient_law : Holds (B ⧸ J) := by
  intro u v
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective J u
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective J v
  rw [← map_omega, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  have e : lift five a b (Words.omega x y) ∈ J :=
    subset_closure (mem_values (lift five a b))
  simpa only [map_omega, lift_x, lift_y] using e

theorem J_quotient_generated :
    closure ({QuotientGroup.mk' J x, QuotientGroup.mk' J y} : Set (B ⧸ J)) = ⊤ := by
  rw [← Set.image_pair, ← MonoidHom.map_closure, generated, Subgroup.map_top]
  exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)

/-- The same values, now taken inside the residual. -/
def Kvalues (h : Words.omega x y ∈ K B) : Set (K B) :=
  Set.range fun f : B →* B => (⟨f (Words.omega x y), K_le_comap f h⟩ : K B)

theorem closure_Kvalues (h : Words.omega x y ∈ K B) (hfin : Finite (B ⧸ J)) :
    closure (Kvalues h) = ⊤ := by
  apply map_subtype_inj.mp
  rw [MonoidHom.map_closure, Subgroup.map_top, range_subtype]
  unfold Kvalues
  rw [← Set.range_comp']
  exact J_eq_K h hfin

theorem normalClosure_Kvalues (h : Words.omega x y ∈ K B) (hfin : Finite (B ⧸ J)) :
    normalClosure (Kvalues h) = ⊤ := by
  apply top_unique
  exact (closure_Kvalues h hfin).symm.le.trans closure_le_normalClosure

section Targets
variable {G : Type*} [Group G]

/-- Every homomorphism to a group satisfying the law factors through B/J. -/
theorem J_le_ker (law : Holds G) (f : B →* G) : J ≤ f.ker := by
  apply (closure_le _).mpr
  rintro _ ⟨α, rfl⟩
  change f (α (Words.omega x y)) = 1
  rw [map_omega, map_omega]
  apply law

theorem pairs_of_law (hfin : Finite (B ⧸ J)) (h : Five G) (law : Holds G) :
    FinitePairs G := by
  intro u v
  rw [← range_lift h]
  let f := lift h u v
  have hk : J ≤ f.rangeRestrict.ker := by
    intro a ha
    apply MonoidHom.mem_ker.mpr
    exact Subtype.ext (MonoidHom.mem_ker.mp (J_le_ker law f ha))
  apply Finite.of_surjective (QuotientGroup.lift J f.rangeRestrict hk)
  intro w
  obtain ⟨a, rfl⟩ := f.rangeRestrict_surjective w
  exact ⟨QuotientGroup.mk' J a, rfl⟩

theorem law_of_pairs (hw : Words.omega x y ∈ K B) (h : Five G) (pairs : FinitePairs G) :
    Holds G := by
  intro u v
  have : Finite (lift h u v).range := by rw [range_lift]; exact pairs u v
  have e := MonoidHom.mem_ker.mp (finite_image_kills_K (lift h u v).rangeRestrict hw)
  have e' : lift h u v (Words.omega x y) = 1 := congrArg Subtype.val e
  simpa only [map_omega, lift_x, lift_y] using e'

theorem law_iff_pairs (hw : Words.omega x y ∈ K B) (hfin : Finite (B ⧸ J))
    (h : Five G) : Holds G ↔ FinitePairs G :=
  ⟨pairs_of_law hfin h, law_of_pairs hw h⟩

end Targets

/-! Transfer the single-word finiteness criterion to the quotient by its values. -/

abbrev xJ : B ⧸ J := QuotientGroup.mk' J x
abbrev yJ : B ⧸ J := QuotientGroup.mk' J y

theorem J_universal {G : Type*} [Group G] (h : Five G) (law : Holds G) (u v : G) :
    ∃! f : (B ⧸ J) →* G, f xJ = u ∧ f yJ = v := by
  let e := QuotientGroup.lift J (lift h u v) (J_le_ker law (lift h u v))
  have ex : e xJ = u := lift_x h u v
  have ey : e yJ = v := lift_y h u v
  refine ⟨e, ⟨ex, ey⟩, ?_⟩
  intro f hf
  apply MonoidHom.eq_of_eqOn_dense J_quotient_generated
  intro a ha
  change a ∈ ({xJ, yJ} : Set (B ⧸ J)) at ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl
  · exact hf.1.trans ex.symm
  · exact hf.2.trans ey.symm

theorem J_quotient_free :
    ∀ a b : B ⧸ J, ∃ f : (B ⧸ J) →* B ⧸ J, f xJ = a ∧ f yJ = b :=
  fun a b => (J_universal J_quotient_five J_quotient_law a b).exists

theorem K_quotient (hK : (K B).FiniteIndex) :
    K (B ⧸ J) = (K B).map (QuotientGroup.mk' J) := by
  have : ((K B).map (QuotientGroup.mk' J)).FiniteIndex :=
    FiniteIndex.map_of_surjective (K B) (QuotientGroup.mk'_surjective J)
  exact le_antisymm (K_le _) (map_le_iff_le_comap.mpr (K_le_comap _))

theorem J_quotient_index (hK : (K B).FiniteIndex) : (K (B ⧸ J)).FiniteIndex := by
  rw [K_quotient hK]
  exact FiniteIndex.map_of_surjective (K B) (QuotientGroup.mk'_surjective J)

/-- The form of the finiteness implication needed on quotients.
The generator hypothesis concerns only self-maps of the group in question. -/
def Criterion (G : Type*) [Group G] : Prop :=
  ∀ a b : G, Five G → (K G).FiniteIndex → closure ({a, b} : Set G) = ⊤ →
    (∀ u v : G, ∃ f : G →* G, f a = u ∧ f b = v) →
    Words.omega a b = 1 → Finite G

theorem finite_J_quotient (hK : (K B).FiniteIndex) (criterion : Criterion (B ⧸ J)) :
    Finite (B ⧸ J) :=
  criterion xJ yJ J_quotient_five (J_quotient_index hK) J_quotient_generated
    J_quotient_free (J_quotient_law xJ yJ)

theorem generation (hK : (K B).FiniteIndex) (hw : Words.omega x y ∈ K B)
    (criterion : Criterion (B ⧸ J)) : J = K B :=
  J_eq_K hw (finite_J_quotient hK criterion)

theorem word_iff_finite (hK : (K B).FiniteIndex) (hw : Words.omega x y ∈ K B)
    (criterion : Criterion (B ⧸ J)) : Words.omega x y = 1 ↔ Finite B := by
  rw [finite_iff_K_eq_bot, ← generation hK hw criterion]
  constructor
  · intro e
    apply bot_unique
    apply (closure_le _).mpr
    rintro _ ⟨α, rfl⟩
    change α (Words.omega x y) = 1
    rw [e, map_one]
  · intro e
    have hm := omega_mem_J
    rw [e, mem_bot] at hm
    exact hm

theorem law_iff (hK : (K B).FiniteIndex) (hw : Words.omega x y ∈ K B)
    (criterion : Criterion (B ⧸ J)) {G : Type*} [Group G] (h : Five G) :
    Holds G ↔ FinitePairs G :=
  law_iff_pairs hw (finite_J_quotient hK criterion) h

end Burnside.Law

end Burnside5
