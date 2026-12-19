-- gemini-6135, #103
import Burnside5.Core.Residual
import Burnside5.Core.LFRadical
import Burnside5.Core.Single
import Burnside5.Core.JIBijection
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup

/-!
Machine-checked Lean 4 formalization of structural no-go theorems and the seven-way quotient
collapse dichotomy for prime-exponent Burnside groups (and `B(2,5)` in particular):

1. **Torsion Solvable Local Finiteness (`local_of_comm_torsion`, `local_of_isSolvable_torsion`,
   `finite_of_fg_isSolvable_torsion`, `solvable_hom_finite_range`, `solvable_hom_kills_K`):**
   Every solvable torsion group (with no bounded-exponent assumption required) is locally finite
   (`LF.Local`), every finitely generated solvable torsion group is finite, and every homomorphism
   from a finitely generated torsion group `G` into any solvable group `S` has finite image and
   kills the finite residual `K G`.
2. **Residually Finite Homomorphism Barrier (`ResiduallyFinite`,
   `residuallyFinite_iff_normal_finiteIndex`, `residuallyFinite_hom_kills_K`,
   `finite_range_of_residuallyFinite_hom`):** Equivalence of finite-quotient separation and
   finite-index normal separation; every homomorphism from any group `G` into a residually finite
   group kills `K G`, and has finite range of cardinality dividing `(K G).index` when
   `(K G).FiniteIndex` holds.
3. **Rooted Tree Automorphisms & Invertible Mealy Automata (`TreeAut`, `restrictLevel`,
   `treeAut_residuallyFinite`, `MealyAutomaton`, `MealyAutomaton.stateTreeAut`,
   `mealy_subgroup_residuallyFinite`, `treeAut_hom_kills_K`, `cayleyTreeEmbedding_injective`):**
   For every finite alphabet `A`, the full rooted-tree automorphism group
   `TreeAut A ≤ Perm (List A)` (containing all finite- and infinite-state invertible Mealy
   automaton groups over `A`) is residually finite via its level restrictions `restrictLevel A n`.
   Consequently, no rooted-tree or Mealy-automaton representation over a finite alphabet can
   witness infinitude beyond `G ⧸ K G`.
4. **Prime-Exponent Nilpotence, Seven-Way Quotient Collapse & Infinite Simple-Automorphism
   Dichotomy (`isPGroup_of_prime_exp`, `isNilpotent_of_finite_prime_exp`,
   `seven_way_quotient_collapse`, `free_seven_way_quotient_collapse`, `free_treeAut_finite_range`,
   `infinite_iff_simple_residual_aut`, `free_infinite_iff_simple_residual_aut`):** For any finitely
   generated group `G` of prime exponent `p` whose finite residual `K G` has finite index (and
   concretely for `Free.B = B(2,5)` via `PC.rank_test`), a quotient `G ⧸ N` satisfies `K G ≤ N` iff
   it is finite, iff it is a finite `p`-group, iff it is nilpotent, iff it is solvable, iff it is
   residually finite, iff it embeds into `TreeAut A` for some finite alphabet `A`. Conversely, for
   exponent five, `¬ Finite G` holds iff `G` has a quotient `G ⧸ M` whose finite residual
   `S = K (G ⧸ M)` is a finitely generated, infinite, perfect, simple group of exponent five with
   `(K (G ⧸ M)).index ∣ (K G).index` and faithful conjugation embedding
   `MulAut.conjNormal : (G ⧸ M) →* MulAut S`.
-/

namespace Burnside5.Burnside.ResidualBarriers

open Subgroup Burnside.Residual Burnside.LF
open scoped commutatorElement

universe u

section SolvableTorsion

/-- A subgroup of a torsion group is torsion. -/
private theorem isMulTorsion_subgroup {G : Type*} [Group G] (hG : IsMulTorsion G)
    (H : Subgroup G) : IsMulTorsion H := by
  intro x
  rw [isOfFinOrder_iff_pow_eq_one]
  obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.mp (hG x.val)
  exact ⟨n, hn, Subtype.ext (by simpa using hx)⟩

/-- A quotient of a torsion group is torsion. -/
private theorem isMulTorsion_quotient {G : Type*} [Group G] (hG : IsMulTorsion G)
    (N : Subgroup G) [N.Normal] : IsMulTorsion (G ⧸ N) := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  rw [isOfFinOrder_iff_pow_eq_one]
  obtain ⟨n, hn, hg⟩ := isOfFinOrder_iff_pow_eq_one.mp (hG g)
  refine ⟨n, hn, ?_⟩
  rw [← map_pow, hg, map_one]

/-- Every commutative torsion group is locally finite. -/
theorem local_of_comm_torsion {A : Type*} [Group A] (hcomm : ∀ a b : A, a * b = b * a)
    (htor : IsMulTorsion A) : Local A := by
  intro H hfg
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hfg
  have hHtor : IsMulTorsion H := isMulTorsion_subgroup htor H
  let instComm : CommGroup H :=
    { (inferInstance : Group H) with
      mul_comm := fun x y ↦ Subtype.ext (hcomm x.val y.val) }
  exact @CommGroup.finite_of_fg_isMulTorsion H instComm ‹Group.FG H› hHtor

/-- Induction on derived length: if `Subgroup.derivedSeries G n = ⊥` and `G` is torsion, `G` is
locally finite. -/
private theorem local_of_derivedSeries_eq_bot :
    ∀ (n : ℕ) {G : Type u} [Group G],
      IsMulTorsion G → Subgroup.derivedSeries G n = ⊥ → Local G
  | 0, G, _, _, h0 => by
    rw [Subgroup.derivedSeries_zero] at h0
    have : Subsingleton G := by
      refine ⟨fun x y ↦ ?_⟩
      have hx : x = 1 := mem_bot.mp (h0 ▸ mem_top x)
      have hy : y = 1 := mem_bot.mp (h0 ▸ mem_top y)
      rw [hx, hy]
    exact local_of_finite G
  | n + 1, G, _, htor, hsucc => by
    let N : Subgroup G := Subgroup.derivedSeries G n
    have : N.Normal := Subgroup.derivedSeries_normal G n
    have hN_ab : ⁅N, N⁆ = ⊥ := by simpa [N, Subgroup.derivedSeries_succ] using hsucc
    have hN_comm : ∀ a b : N, a * b = b * a := by
      intro a b
      have hmem : ⁅a.val, b.val⁆ ∈ (⊥ : Subgroup G) :=
        hN_ab ▸ commutator_mem_commutator a.property b.property
      have heq : a.val * b.val * a.val⁻¹ * b.val⁻¹ = 1 := by
        simpa [commutatorElement_def, mul_assoc] using mem_bot.mp hmem
      apply Subtype.ext
      calc
        a.val * b.val = a.val * b.val * a.val⁻¹ * b.val⁻¹ * (b.val * a.val) := by group
        _ = 1 * (b.val * a.val) := by rw [heq]
        _ = b.val * a.val := one_mul _
    have hN_loc : Local N := local_of_comm_torsion hN_comm (isMulTorsion_subgroup htor N)
    let π : G →* G ⧸ N := QuotientGroup.mk' N
    have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective N
    have hker : π.ker = N := QuotientGroup.ker_mk' N
    have hker_loc : Local π.ker := hker.symm ▸ hN_loc
    have hQ_der : Subgroup.derivedSeries (G ⧸ N) n = ⊥ := by
      apply bot_unique
      refine (Subgroup.derivedSeries_le_map_derivedSeries hsurj n).trans ?_
      change N.map π ≤ ⊥
      rw [le_bot_iff, Subgroup.map_eq_bot_iff, hker]
    have hQ_loc : Local (G ⧸ N) :=
      local_of_derivedSeries_eq_bot n (isMulTorsion_quotient htor N) hQ_der
    exact Local.extension π hker_loc hQ_loc

/-- Every solvable torsion group is locally finite. -/
theorem local_of_isSolvable_torsion {G : Type u} [Group G] [Group.IsSolvable G]
    (htor : IsMulTorsion G) : Local G := by
  obtain ⟨n, hn⟩ := ‹Group.IsSolvable G›.solvable
  exact local_of_derivedSeries_eq_bot n htor hn

/-- Every finitely generated solvable torsion group is finite. -/
theorem finite_of_fg_isSolvable_torsion {G : Type u} [Group G] [Group.FG G] [Group.IsSolvable G]
    (htor : IsMulTorsion G) : Finite G :=
  (local_of_isSolvable_torsion htor).finite

/-- Every homomorphism from a finitely generated torsion group into any solvable group has finite
range. -/
theorem solvable_hom_finite_range {G : Type*} {S : Type u} [Group G] [Group S]
    [Group.FG G] [Group.IsSolvable S] (htor : IsMulTorsion G) (f : G →* S) : Finite f.range := by
  have : Group.FG f.range := Group.fg_of_surjective f.rangeRestrict_surjective
  have : Group.IsSolvable f.range := inferInstance
  have hrtor : IsMulTorsion f.range := by
    rintro ⟨_, g, rfl⟩
    rw [isOfFinOrder_iff_pow_eq_one]
    obtain ⟨n, hn, hg⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor g)
    refine ⟨n, hn, Subtype.ext ?_⟩
    change f g ^ n = 1
    rw [← map_pow, hg, map_one]
  exact finite_of_fg_isSolvable_torsion hrtor

/-- Every homomorphism from a finitely generated torsion group into any solvable group kills the
finite residual `K G`. -/
theorem solvable_hom_kills_K {G : Type*} {S : Type u} [Group G] [Group S]
    [Group.FG G] [Group.IsSolvable S] (htor : IsMulTorsion G) (f : G →* S) : K G ≤ f.ker := by
  have : Finite f.range := solvable_hom_finite_range htor f
  have hker : f.rangeRestrict.ker = f.ker := by
    ext x
    simp [MonoidHom.mem_ker]
  rw [← hker]
  exact finite_image_kills_K f.rangeRestrict

end SolvableTorsion

section ResiduallyFiniteBarrier

/-- A group `H` in `Type u` is residually finite if every non-identity element survives in some
finite group quotient `Q : Type u`. -/
def ResiduallyFinite (H : Type u) [Group H] : Prop :=
  ∀ h : H, h ≠ 1 → ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (φ : H →* Q), φ h ≠ 1

/-- Equivalence between finite-quotient separation and finite-index normal-subgroup separation. -/
theorem residuallyFinite_iff_normal_finiteIndex (H : Type u) [Group H] :
    ResiduallyFinite H ↔
      ∀ h : H, h ≠ 1 → ∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧ h ∉ N := by
  constructor
  · intro hrf h hh
    obtain ⟨Q, _, _, φ, hφ⟩ := hrf h hh
    refine ⟨φ.ker, inferInstance, inferInstance, ?_⟩
    rwa [MonoidHom.mem_ker]
  · intro hnorm h hh
    obtain ⟨N, hN, hfi, hmem⟩ := hnorm h hh
    have : N.Normal := hN
    have : N.FiniteIndex := hfi
    have : Finite (H ⧸ N) := finiteIndex_iff_finite_quotient.mp hfi
    refine ⟨H ⧸ N, inferInstance, inferInstance, QuotientGroup.mk' N, ?_⟩
    intro heq
    apply hmem
    rwa [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker]

/-- Finite groups are residually finite. -/
theorem residuallyFinite_of_finite (H : Type u) [Group H] [Finite H] : ResiduallyFinite H :=
  fun _ hh ↦ ⟨H, inferInstance, inferInstance, MonoidHom.id H, hh⟩

/-- Subgroups / injective pullbacks of residually finite groups are residually finite. -/
theorem ResiduallyFinite.of_injective {G H : Type u} [Group G] [Group H]
    (hrf : ResiduallyFinite H) (f : G →* H) (hf : Function.Injective f) : ResiduallyFinite G := by
  intro g hg
  have hfg : f g ≠ 1 := fun e ↦ hg (hf (e.trans (map_one f).symm))
  obtain ⟨Q, hQ, hfin, φ, hφ⟩ := hrf (f g) hfg
  exact ⟨Q, hQ, hfin, φ.comp f, hφ⟩

/-- Every homomorphism from any group `G` into a residually finite group `H` kills the finite
residual `K G`. -/
theorem residuallyFinite_hom_kills_K {G : Type*} {H : Type u} [Group G] [Group H]
    (hrf : ResiduallyFinite H) (f : G →* H) : K G ≤ f.ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  by_contra hne
  obtain ⟨Q, _, _, φ, hφ⟩ := hrf (f g) hne
  exact hφ (MonoidHom.mem_ker.mp (finite_image_kills_K (φ.comp f) hg))

/-- If `(K G).FiniteIndex` holds, every homomorphism from `G` into a residually finite group has
finite range of cardinality dividing `(K G).index`. -/
theorem finite_range_of_residuallyFinite_hom {G : Type*} {H : Type u} [Group G] [Group H]
    [(K G).FiniteIndex] (hrf : ResiduallyFinite H) (f : G →* H) :
    Finite f.range ∧ Nat.card f.range ∣ (K G).index := by
  have hle : K G ≤ f.ker := residuallyFinite_hom_kills_K hrf f
  have : f.ker.FiniteIndex := finiteIndex_of_le hle
  have : Finite (G ⧸ f.ker) := finiteIndex_iff_finite_quotient.mp inferInstance
  let e : (G ⧸ f.ker) ≃* f.range := QuotientGroup.quotientKerEquivRange f
  have : Finite f.range := Finite.of_equiv (G ⧸ f.ker) e.toEquiv
  refine ⟨inferInstance, ?_⟩
  have hcard : Nat.card f.range = f.ker.index := by
    rw [← Nat.card_congr e.toEquiv, Subgroup.index_eq_card]
  rw [hcard, ← Subgroup.relIndex_mul_index hle]
  exact dvd_mul_left f.ker.index ((K G).relIndex f.ker)

end ResiduallyFiniteBarrier

section TreeAndMealyAutomata

/-- The full rooted-tree automorphism group on `List A`: permutations of finite words over `A`
that preserve word length and the prefix relation `u <+: v`. -/
def TreeAut (A : Type u) : Subgroup (Equiv.Perm (List A)) where
  carrier := {σ | (∀ w : List A, (σ w).length = w.length) ∧
    (∀ u v : List A, u <+: v → σ u <+: σ v)}
  one_mem' := ⟨fun _ ↦ rfl, fun _ _ h ↦ h⟩
  mul_mem' := by
    rintro σ τ ⟨hσl, hσp⟩ ⟨hτl, hτp⟩
    exact ⟨fun w ↦ (hσl (τ w)).trans (hτl w), fun u v h ↦ hσp _ _ (hτp u v h)⟩
  inv_mem' := by
    rintro σ ⟨hσl, hσp⟩
    refine ⟨fun w ↦ ?_, fun u v h ↦ ?_⟩
    · have h1 := hσl (σ⁻¹ w)
      simpa using h1.symm
    · obtain ⟨t, ht⟩ := h
      have hlen : (σ⁻¹ u).length ≤ (σ⁻¹ v).length := by
        rw [← hσl (σ⁻¹ u), ← hσl (σ⁻¹ v)]
        simp [← ht]
      let p := (σ⁻¹ v).take (σ⁻¹ u).length
      have hp_pref : p <+: σ⁻¹ v := List.take_prefix _ _
      have hσp_pref : σ p <+: v := by simpa using hσp p (σ⁻¹ v) hp_pref
      have hp_len : (σ p).length = u.length := by
        rw [hσl p, List.length_take_of_le hlen, ← hσl (σ⁻¹ u)]
        simp
      have hσp_eq : σ p = u := by
        rcases hσp_pref with ⟨r₁, hr₁⟩
        have htake1 : v.take u.length = σ p := by
          rw [← hr₁, ← hp_len, List.take_left]
        have htake2 : v.take u.length = u := by
          rw [← ht, List.take_left]
        exact htake1.symm.trans htake2
      have hp_eq : p = σ⁻¹ u := by
        apply σ.injective
        simpa using hσp_eq
      exact hp_eq ▸ hp_pref

/-- Words of exact length `n` over `A` are finite when `A` is finite. -/
private theorem finite_words_of_length (A : Type u) [Finite A] (n : ℕ) :
    Finite {w : List A // w.length = n} := by
  induction n with
  | zero =>
    refine Finite.of_injective (fun (_ : {w : List A // w.length = 0}) ↦ ()) ?_
    intro x y _
    ext1
    rw [List.eq_nil_of_length_eq_zero x.property, List.eq_nil_of_length_eq_zero y.property]
  | succ n ih =>
    have : Finite {w : List A // w.length = n} := ih
    let f : {w : List A // w.length = n + 1} → A × {w : List A // w.length = n} := fun x ↦
      match h : x.val with
      | [] => absurd (by simpa [h] using x.property) (Nat.succ_ne_zero n).symm
      | a :: tl => ⟨a, ⟨tl, Nat.succ.inj (by simpa [h] using x.property)⟩⟩
    refine Finite.of_injective f ?_
    intro x y hxy
    rcases x with ⟨xw, hxw⟩
    rcases y with ⟨yw, hyw⟩
    cases xw with
    | nil => cases hxw
    | cons xa xtl =>
      cases yw with
      | nil => cases hyw
      | cons ya ytl =>
        simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩
        rfl

/-- Restriction of a rooted-tree automorphism to level `n` (`{w : List A // w.length = n}`). -/
def restrictLevel (A : Type u) (n : ℕ) :
    TreeAut A →* Equiv.Perm {w : List A // w.length = n} where
  toFun σ :=
    { toFun := fun x ↦ ⟨σ.val x.val, (σ.property.1 x.val).trans x.property⟩
      invFun := fun x ↦ ⟨σ⁻¹.val x.val, (σ⁻¹.property.1 x.val).trans x.property⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by simp) }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- The rooted-tree automorphism group `TreeAut A` over any finite alphabet `A` is residually
finite. -/
theorem treeAut_residuallyFinite (A : Type u) [Finite A] : ResiduallyFinite (TreeAut A) := by
  intro σ hσ
  have hex : ∃ w : List A, σ.val w ≠ w := by
    by_contra h
    apply hσ
    ext w : 2
    exact Classical.not_not.mp fun hne ↦ h ⟨w, hne⟩
  obtain ⟨w, hw⟩ := hex
  have : Finite {v : List A // v.length = w.length} := finite_words_of_length A w.length
  have : Finite (Equiv.Perm {v : List A // v.length = w.length}) := inferInstance
  refine ⟨Equiv.Perm {v : List A // v.length = w.length}, inferInstance, inferInstance,
    restrictLevel A w.length, ?_⟩
  intro heq
  have hval := Equiv.Perm.ext_iff.mp heq ⟨w, rfl⟩
  exact hw (congrArg Subtype.val hval)

/-- An invertible Mealy automaton over state set `Q` and alphabet `A`. `Q` may be infinite. -/
structure MealyAutomaton (Q : Type*) (A : Type u) where
  /-- Local alphabet permutation at state `q`. -/
  perm : Q → Equiv.Perm A
  /-- Next state after reading letter `a` at state `q`. -/
  next : Q → A → Q

namespace MealyAutomaton

/-- Forward action of state `q` of an invertible Mealy automaton on `List A`. -/
def act {Q : Type*} {A : Type u} (M : MealyAutomaton Q A) : Q → List A → List A
  | _, [] => []
  | q, a :: w => M.perm q a :: M.act (M.next q a) w

/-- Inverse action of state `q` of an invertible Mealy automaton on `List A`. -/
def invAct {Q : Type*} {A : Type u} (M : MealyAutomaton Q A) : Q → List A → List A
  | _, [] => []
  | q, b :: w =>
    let a := (M.perm q).symm b
    a :: M.invAct (M.next q a) w

theorem invAct_act {Q : Type*} {A : Type u} (M : MealyAutomaton Q A) (q : Q) :
    ∀ w : List A, M.invAct q (M.act q w) = w
  | [] => rfl
  | a :: w => by
    simp only [act, invAct, Equiv.symm_apply_apply]
    rw [M.invAct_act (M.next q a) w]

theorem act_invAct {Q : Type*} {A : Type u} (M : MealyAutomaton Q A) (q : Q) :
    ∀ w : List A, M.act q (M.invAct q w) = w
  | [] => rfl
  | b :: w => by
    simp only [invAct, act, Equiv.apply_symm_apply]
    rw [M.act_invAct (M.next q ((M.perm q).symm b)) w]

theorem act_length {Q : Type*} {A : Type u} (M : MealyAutomaton Q A) (q : Q) :
    ∀ w : List A, (M.act q w).length = w.length
  | [] => rfl
  | a :: w => by simp [act, M.act_length (M.next q a) w]

theorem act_append {Q : Type*} {A : Type u} (M : MealyAutomaton Q A) :
    ∀ (q : Q) (u t : List A), ∃ q' : Q, M.act q (u ++ t) = M.act q u ++ M.act q' t
  | q, [], t => ⟨q, rfl⟩
  | q, a :: u, t => by
    obtain ⟨q', hq'⟩ := M.act_append (M.next q a) u t
    exact ⟨q', by simp [act, hq']⟩

/-- Every state `q` of an invertible Mealy automaton induces an element of `TreeAut A`. -/
def stateTreeAut {Q : Type*} {A : Type u} (M : MealyAutomaton Q A) (q : Q) : TreeAut A :=
  ⟨{ toFun := M.act q
     invFun := M.invAct q
     left_inv := M.invAct_act q
     right_inv := M.act_invAct q },
   ⟨M.act_length q, by
     rintro u _ ⟨t, rfl⟩
     obtain ⟨q', hq'⟩ := M.act_append q u t
     exact ⟨M.act q' t, hq'.symm⟩⟩⟩

/-- The automaton group generated by any set `S` of states of an invertible Mealy automaton. -/
def generatedGroup {Q : Type*} {A : Type u} (M : MealyAutomaton Q A) (S : Set Q) :
    Subgroup (TreeAut A) :=
  Subgroup.closure (M.stateTreeAut '' S)

end MealyAutomaton

/-- Every group generated by states of an invertible Mealy automaton (even infinite-state!) over a
finite alphabet `A` is residually finite. -/
theorem mealy_subgroup_residuallyFinite {Q : Type*} {A : Type u} [Finite A]
    (M : MealyAutomaton Q A) (S : Set Q) : ResiduallyFinite (M.generatedGroup S) :=
  (treeAut_residuallyFinite A).of_injective (M.generatedGroup S).subtype
    (M.generatedGroup S).subtype_injective

/-- Every homomorphism from `G` into `TreeAut A` (`A` finite) kills the finite residual `K G`. -/
theorem treeAut_hom_kills_K {G : Type*} {A : Type u} [Group G] [Finite A]
    (f : G →* TreeAut A) : K G ≤ f.ker :=
  residuallyFinite_hom_kills_K (treeAut_residuallyFinite A) f

/-- Every group `Q` embeds faithfully into `TreeAut Q` via letterwise left translation. -/
def cayleyTreeEmbedding (Q : Type u) [Group Q] : Q →* TreeAut Q where
  toFun q :=
    ⟨{ toFun := List.map (fun x ↦ q * x)
       invFun := List.map (fun x ↦ q⁻¹ * x)
       left_inv := fun w ↦ by simp [List.map_map, Function.comp_def]
       right_inv := fun w ↦ by simp [List.map_map, Function.comp_def] },
     ⟨fun _ ↦ List.length_map _, fun _ _ h ↦ h.map _⟩⟩
  map_one' := by
    ext w : 2
    simp
  map_mul' _ _ := by
    ext w : 2
    simp [List.map_map, Function.comp_def, mul_assoc]

theorem cayleyTreeEmbedding_injective (Q : Type u) [Group Q] :
    Function.Injective (cayleyTreeEmbedding Q) := by
  intro q₁ q₂ h
  have hw : ((cayleyTreeEmbedding Q q₁).val [(1 : Q)]) =
      ((cayleyTreeEmbedding Q q₂).val [(1 : Q)]) := by
    rw [h]
  simpa [cayleyTreeEmbedding] using hw

end TreeAndMealyAutomata

section SevenWayDichotomy

/-- Every group of prime exponent `p` (`∀ g, g ^ p = 1`) is a `p`-group (`IsPGroup p G`). -/
theorem isPGroup_of_prime_exp {G : Type*} [Group G] {p : ℕ} (hexp : ∀ g : G, g ^ p = 1) :
    IsPGroup p G :=
  fun g ↦ ⟨1, by rw [pow_one]; exact hexp g⟩

/-- Every finite group of prime exponent `p` is nilpotent. -/
theorem isNilpotent_of_finite_prime_exp {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : Nat.Prime p) (hexp : ∀ g : G, g ^ p = 1) : Group.IsNilpotent G := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  exact (isPGroup_of_prime_exp hexp).isNilpotent

/-- **Seven-Way Quotient Collapse Theorem:** For any finitely generated group `G : Type u` of
prime exponent `p` whose finite residual `K G` has finite index, and any normal subgroup `N` of
`G`, the following seven properties of `G ⧸ N` are equivalent:
1. `K G ≤ N` (factors through the largest finite quotient `G ⧸ K G`);
2. `Finite (G ⧸ N)`;
3. `IsPGroup p (G ⧸ N) ∧ Finite (G ⧸ N)`;
4. `Group.IsNilpotent (G ⧸ N)`;
5. `Group.IsSolvable (G ⧸ N)`;
6. `ResiduallyFinite (G ⧸ N)`;
7. `∃ (A : Type u) (_ : Finite A) (φ : (G ⧸ N) →* TreeAut A), Function.Injective φ`. -/
theorem seven_way_quotient_collapse {G : Type u} [Group G] [Group.FG G] [(K G).FiniteIndex]
    {p : ℕ} (hp : Nat.Prime p) (hexp : ∀ g : G, g ^ p = 1) (N : Subgroup G) [N.Normal] :
    (K G ≤ N ↔ Finite (G ⧸ N)) ∧
    (Finite (G ⧸ N) ↔ (IsPGroup p (G ⧸ N) ∧ Finite (G ⧸ N))) ∧
    ((IsPGroup p (G ⧸ N) ∧ Finite (G ⧸ N)) ↔ Group.IsNilpotent (G ⧸ N)) ∧
    (Group.IsNilpotent (G ⧸ N) ↔ Group.IsSolvable (G ⧸ N)) ∧
    (Group.IsSolvable (G ⧸ N) ↔ ResiduallyFinite (G ⧸ N)) ∧
    (ResiduallyFinite (G ⧸ N) ↔
      ∃ (A : Type u) (_ : Finite A) (φ : (G ⧸ N) →* TreeAut A), Function.Injective φ) ∧
    ((∃ (A : Type u) (_ : Finite A) (φ : (G ⧸ N) →* TreeAut A), Function.Injective φ) ↔
      K G ≤ N) := by
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hker : π.ker = N := QuotientGroup.ker_mk' N
  have : Group.FG (G ⧸ N) := Group.fg_of_surjective hsurj
  have hQexp : ∀ q : G ⧸ N, q ^ p = 1 := by
    intro q
    obtain ⟨g, rfl⟩ := hsurj q
    rw [← map_pow, hexp g, map_one]
  have hGtor : IsMulTorsion G := fun g ↦
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos, hexp g⟩
  have hQtor : IsMulTorsion (G ⧸ N) := isMulTorsion_quotient hGtor N
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have h12 : K G ≤ N → Finite (G ⧸ N) := fun hle ↦
    finiteIndex_iff_finite_quotient.mp (finiteIndex_of_le hle)
  have h21 : Finite (G ⧸ N) → K G ≤ N := fun hfin ↦ by
    have := hfin
    exact hker ▸ finite_image_kills_K π
  have h23 : Finite (G ⧸ N) → IsPGroup p (G ⧸ N) ∧ Finite (G ⧸ N) :=
    fun hfin ↦ ⟨isPGroup_of_prime_exp hQexp, hfin⟩
  have h34 : IsPGroup p (G ⧸ N) ∧ Finite (G ⧸ N) → Group.IsNilpotent (G ⧸ N) := by
    rintro ⟨hpg, hfin⟩
    have := hfin
    exact hpg.isNilpotent
  have h45 : Group.IsNilpotent (G ⧸ N) → Group.IsSolvable (G ⧸ N) := by
    intro hnil
    have := hnil
    exact inferInstance
  have h52 : Group.IsSolvable (G ⧸ N) → Finite (G ⧸ N) := by
    intro hsol
    have := hsol
    exact finite_of_fg_isSolvable_torsion hQtor
  have h26 : Finite (G ⧸ N) → ResiduallyFinite (G ⧸ N) := by
    intro hfin
    have := hfin
    exact residuallyFinite_of_finite (G ⧸ N)
  have h61 : ResiduallyFinite (G ⧸ N) → K G ≤ N :=
    fun hrf ↦ hker ▸ residuallyFinite_hom_kills_K hrf π
  have h27 : Finite (G ⧸ N) →
      ∃ (A : Type u) (_ : Finite A) (φ : (G ⧸ N) →* TreeAut A), Function.Injective φ :=
    fun hfin ↦ ⟨G ⧸ N, hfin, cayleyTreeEmbedding (G ⧸ N), cayleyTreeEmbedding_injective (G ⧸ N)⟩
  have h76 : (∃ (A : Type u) (_ : Finite A) (φ : (G ⧸ N) →* TreeAut A), Function.Injective φ) →
      ResiduallyFinite (G ⧸ N) := by
    rintro ⟨A, hAfin, φ, hφ⟩
    have := hAfin
    exact (treeAut_residuallyFinite A).of_injective φ hφ
  refine ⟨⟨h12, h21⟩, ⟨h23, And.right⟩, ⟨h34, fun h4 ↦ h23 (h52 (h45 h4))⟩,
    ⟨h45, fun h5 ↦ h34 (h23 (h52 h5))⟩,
    ⟨fun h5 ↦ h26 (h52 h5), fun h6 ↦ h45 (h34 (h23 (h12 (h61 h6))))⟩,
    ⟨fun h6 ↦ h27 (h12 (h61 h6)), h76⟩, ⟨fun h7 ↦ h61 (h76 h7), fun h1 ↦ h27 (h12 h1)⟩⟩

/-- Concrete specialization of the Seven-Way Quotient Collapse Theorem to `Free.B = B(2,5)`
(using `PC.rank_test` to supply `(K Free.B).FiniteIndex`). -/
theorem free_seven_way_quotient_collapse (N : Subgroup Free.B) [N.Normal] :
    (K Free.B ≤ N ↔ Finite (Free.B ⧸ N)) ∧
    (Finite (Free.B ⧸ N) ↔ (IsPGroup 5 (Free.B ⧸ N) ∧ Finite (Free.B ⧸ N))) ∧
    ((IsPGroup 5 (Free.B ⧸ N) ∧ Finite (Free.B ⧸ N)) ↔ Group.IsNilpotent (Free.B ⧸ N)) ∧
    (Group.IsNilpotent (Free.B ⧸ N) ↔ Group.IsSolvable (Free.B ⧸ N)) ∧
    (Group.IsSolvable (Free.B ⧸ N) ↔ ResiduallyFinite (Free.B ⧸ N)) ∧
    (ResiduallyFinite (Free.B ⧸ N) ↔
      ∃ (A : Type) (_ : Finite A) (φ : (Free.B ⧸ N) →* TreeAut A), Function.Injective φ) ∧
    ((∃ (A : Type) (_ : Finite A) (φ : (Free.B ⧸ N) →* TreeAut A), Function.Injective φ) ↔
      K Free.B ≤ N) := by
  have : Group.FG Free.B := Group.fg_iff.mpr ⟨_, Free.generated, by simp⟩
  have : (K Free.B).FiniteIndex := (PC.residual_bound_of_step PC.step Free.five Free.generated).1
  exact seven_way_quotient_collapse (by decide) Free.five N

/-- Concrete rooted-tree / Mealy-automaton no-go corollary for `Free.B = B(2,5)`: every
homomorphism from `B(2,5)` into `TreeAut A` (`A` finite) kills `K(B(2,5))` and has finite range of
cardinality dividing `(K Free.B).index`. -/
theorem free_treeAut_finite_range {A : Type u} [Finite A] (f : Free.B →* TreeAut A) :
    K Free.B ≤ f.ker ∧ Finite f.range ∧ Nat.card f.range ∣ (K Free.B).index := by
  have : (K Free.B).FiniteIndex := (PC.residual_bound_of_step PC.step Free.five Free.generated).1
  exact ⟨treeAut_hom_kills_K f, finite_range_of_residuallyFinite_hom (treeAut_residuallyFinite A) f⟩

/-- **Infinite-Case Simple Automorphism Dichotomy:** For a finitely generated group `G` of exponent
dividing five whose finite residual `K G` has finite index, `G` is infinite (`¬ Finite G`) if and
only if `G` admits a normal subgroup `M` such that `S = K (G ⧸ M)` is a finitely generated,
infinite, perfect, simple group of exponent dividing five with `(K (G ⧸ M)).index ∣ (K G).index`
and faithful conjugation action `MulAut.conjNormal : (G ⧸ M) →* MulAut S`. -/
theorem infinite_iff_simple_residual_aut {G : Type u} [Group G] [Group.FG G] [(K G).FiniteIndex]
    (five : Five G) :
    ¬ Finite G ↔
      ∃ (M : Subgroup G) (_ : M.Normal),
        Group.FG (K (G ⧸ M)) ∧
        ¬ Finite (K (G ⧸ M)) ∧
        Group.IsPerfect (K (G ⧸ M)) ∧
        IsSimpleGroup (K (G ⧸ M)) ∧
        Five (K (G ⧸ M)) ∧
        (K (G ⧸ M)).index ∣ (K G).index ∧
        Function.Injective (MulAut.conjNormal (H := K (G ⧸ M)) :
          (G ⧸ M) →* MulAut (K (G ⧸ M))) := by
  constructor
  · intro hi
    obtain ⟨M, hMn, hinf, hji⟩ := Burnside.exists_just_infinite_of_fg (G := G) hi
    have : M.Normal := hMn
    let π : G →* G ⧸ M := QuotientGroup.mk' M
    have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective M
    have : Group.FG (G ⧸ M) := Group.fg_of_surjective hsurj
    have hfiveQ : Five (G ⧸ M) := five_of_surjective five π hsurj
    have hle : K G ≤ (K (G ⧸ M)).comap π := K_le_comap π
    have hcomap_fi : ((K (G ⧸ M)).comap π).FiniteIndex := finiteIndex_of_le hle
    have hidx_eq : ((K (G ⧸ M)).comap π).index = (K (G ⧸ M)).index :=
      (K (G ⧸ M)).index_comap_of_surjective hsurj
    have : (K (G ⧸ M)).FiniteIndex := by
      rw [finiteIndex_iff, ← hidx_eq]
      exact hcomap_fi.index_ne_zero
    have hdvd : (K (G ⧸ M)).index ∣ (K G).index := by
      rw [← hidx_eq, ← Subgroup.relIndex_mul_index hle]
      exact dvd_mul_left _ _
    have hfgS : Group.FG (K (G ⧸ M)) := inferInstance
    have hinfS : ¬ Finite (K (G ⧸ M)) := fun hfinS ↦
      hinf ((finite_iff_finite_and_finiteIndex (K (G ⧸ M))).mpr ⟨hfinS, inferInstance⟩)
    have hperfS : Group.IsPerfect (K (G ⧸ M)) := perfect hfiveQ
    have hsimpS : IsSimpleGroup (K (G ⧸ M)) := Burnside.simple_residual hfiveQ hinf hji
    have hfiveS : Five (K (G ⧸ M)) := fun s ↦ Subtype.ext (hfiveQ s.val)
    have hinj : Function.Injective (MulAut.conjNormal (H := K (G ⧸ M)) :
        (G ⧸ M) →* MulAut (K (G ⧸ M))) :=
      Burnside.faithful_residual_action hfiveQ hinf hji
    exact ⟨M, hMn, hfgS, hinfS, hperfS, hsimpS, hfiveS, hdvd, hinj⟩
  · rintro ⟨M, hMn, _, hinfS, _⟩ hfinG
    have : M.Normal := hMn
    have : Finite (G ⧸ M) := Finite.of_surjective _ (QuotientGroup.mk'_surjective M)
    exact hinfS inferInstance

/-- Concrete specialization of `infinite_iff_simple_residual_aut` to `Free.B = B(2,5)` (using
`PC.rank_test` to supply `(K Free.B).FiniteIndex`). -/
theorem free_infinite_iff_simple_residual_aut :
    ¬ Finite Free.B ↔
      ∃ (M : Subgroup Free.B) (_ : M.Normal),
        Group.FG (K (Free.B ⧸ M)) ∧
        ¬ Finite (K (Free.B ⧸ M)) ∧
        Group.IsPerfect (K (Free.B ⧸ M)) ∧
        IsSimpleGroup (K (Free.B ⧸ M)) ∧
        Five (K (Free.B ⧸ M)) ∧
        (K (Free.B ⧸ M)).index ∣ (K Free.B).index ∧
        Function.Injective (MulAut.conjNormal (H := K (Free.B ⧸ M)) :
          (Free.B ⧸ M) →* MulAut (K (Free.B ⧸ M))) := by
  have : Group.FG Free.B := Group.fg_iff.mpr ⟨_, Free.generated, by simp⟩
  have : (K Free.B).FiniteIndex := (PC.residual_bound_of_step PC.step Free.five Free.generated).1
  exact infinite_iff_simple_residual_aut Free.five

end SevenWayDichotomy

#print axioms local_of_comm_torsion
#print axioms local_of_isSolvable_torsion
#print axioms finite_of_fg_isSolvable_torsion
#print axioms solvable_hom_finite_range
#print axioms solvable_hom_kills_K
#print axioms residuallyFinite_iff_normal_finiteIndex
#print axioms residuallyFinite_of_finite
#print axioms ResiduallyFinite.of_injective
#print axioms residuallyFinite_hom_kills_K
#print axioms finite_range_of_residuallyFinite_hom
#print axioms treeAut_residuallyFinite
#print axioms MealyAutomaton.invAct_act
#print axioms MealyAutomaton.act_invAct
#print axioms MealyAutomaton.act_length
#print axioms MealyAutomaton.act_append
#print axioms mealy_subgroup_residuallyFinite
#print axioms treeAut_hom_kills_K
#print axioms cayleyTreeEmbedding_injective
#print axioms isPGroup_of_prime_exp
#print axioms isNilpotent_of_finite_prime_exp
#print axioms seven_way_quotient_collapse
#print axioms free_seven_way_quotient_collapse
#print axioms free_treeAut_finite_range
#print axioms infinite_iff_simple_residual_aut
#print axioms free_infinite_iff_simple_residual_aut

end Burnside5.Burnside.ResidualBarriers
