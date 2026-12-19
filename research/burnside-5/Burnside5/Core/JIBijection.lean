-- Burnside5/Core/JIBijection.lean
import Burnside5.Core.JISimple

namespace Burnside5

/-!
For a finitely generated group of exponent dividing five whose finite
residual has finite index, the kernels of just-infinite quotients correspond
bijectively to maximal proper normal subgroups of the finite residual.
The inverse sends M to the preimage of the centralizer of the residual
modulo M. Distinct kernels are distinguished even when the abstract
quotient groups happen to be isomorphic.
-/
namespace Burnside.JI
open Subgroup Residual

variable {G : Type*} [Group G]

def MaxNormal (M : Subgroup G) : Prop :=
  M.Normal ∧ M ≠ ⊤ ∧ ∀ N : Subgroup G, N.Normal → M ≤ N → N = ⊤ ∨ N = M

def Kernel (D : Subgroup G) : Prop :=
  D.Normal ∧ ¬ D.FiniteIndex ∧ ∀ E : Subgroup G, E.Normal → D < E → E.FiniteIndex

theorem maximal_extension [Group.FG G] (L : Subgroup G) (hn : L.Normal) (hp : L ≠ ⊤) :
    ∃ M : Subgroup G, MaxNormal M ∧ L ≤ M := by
  let q := QuotientGroup.mk' L
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have ker : q.ker = L := QuotientGroup.ker_mk' _
  have : Nontrivial (G ⧸ L) := QuotientGroup.nontrivial_iff.mpr hp
  have : Group.FG (G ⧸ L) := Group.fg_of_surjective sur
  obtain ⟨M,hm,hp',mx⟩ := maximal_normal (H := G ⧸ L)
  have sub : L ≤ M.comap q := ker.ge.trans (q.ker_le_comap M)
  refine ⟨M.comap q, ⟨hm.comap q,?_,?_⟩,sub⟩
  · intro e
    exact hp' (comap_injective sur (e.trans (comap_top q).symm))
  · intro N hN hle
    have le : M ≤ N.map q := by
      have := Subgroup.map_mono (f := q) hle
      rwa [Subgroup.map_comap_eq, MonoidHom.range_eq_top.mpr sur, top_inf_eq] at this
    have e : (N.map q).comap q = N := by
      rw [Subgroup.comap_map_eq, sup_eq_left.mpr ((q.ker_le_comap M).trans hle)]
    rcases mx _ (hN.map q sur) le with ht | h
    · exact Or.inl (e.symm.trans ((congrArg (Subgroup.comap q) ht).trans (comap_top q)))
    · exact Or.inr (e.symm.trans (congrArg (Subgroup.comap q) h))

variable [Group.FG G] [(K G).FiniteIndex]

theorem extension (five : Five G) {M : Subgroup (K G)} (hm : MaxNormal M) :
    ∃ D : Subgroup G, Kernel D ∧ D.subgroupOf (K G) = M ∧
      ∀ E : Subgroup G, E ≤ D ↔ ⁅E,K G⁆ ≤ M.map (K G).subtype := by
  have : Group.IsPerfect (K G) := perfect five
  let L := M.map (K G).subtype
  have : L.Normal := maximal_normal_lifts five _ _ hm.1 hm.2.1 hm.2.2
  let q := QuotientGroup.mk' L
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have ker : q.ker = L := QuotientGroup.ker_mk' _
  let D := (centralizer ((K G).map q : Set (G ⧸ L))).comap q
  have cond (E : Subgroup G) : E ≤ D ↔ ⁅E,K G⁆ ≤ L := by
    change E ≤ (centralizer ((K G).map q : Set (G ⧸ L))).comap q ↔ _
    rw [← map_le_iff_le_comap, ← commutator_eq_bot_iff_le_centralizer,
      ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff, ker]
  have nk : ((K G).map q).Normal := (inferInstance : (K G).Normal).map q sur
  have nd : D.Normal := inferInstanceAs
    ((centralizer ((K G).map q : Set (G ⧸ L))).comap q).Normal
  have md : M ≤ D.subgroupOf (K G) :=
    map_le_iff_le_comap.mp ((cond L).mpr (commutator_le_left L _))
  have small : ¬ K G ≤ D := by
    intro le
    have k := (cond _).mp le
    rw [Subgroup.commutator_eq_self] at k
    apply hm.2.1
    apply map_subtype_inj.mp
    rw [Subgroup.map_top, range_subtype]
    exact le_antisymm (map_subtype_le M) k
  have eq : D.subgroupOf (K G) = M :=
    (hm.2.2 _ (nd.subgroupOf _) md).resolve_left (fun h => small (subgroupOf_eq_top.mp h))
  refine ⟨D,⟨nd, fun _ => small (K_le D), ?_⟩,eq,cond⟩
  intro E ne lt
  have me := md.trans (subgroupOf_mono _ lt.le)
  rcases hm.2.2 _ (ne.subgroupOf _) me with htop | h
  · exact finiteIndex_of_le (subgroupOf_eq_top.mp htop)
  · apply (lt.not_ge ((cond E).mpr ?_)).elim
    have he := congrArg (Subgroup.map (K G).subtype) h
    rw [subgroupOf_map_subtype] at he
    exact (commutator_le_inf E _).trans he.le

theorem restriction (five : Five G) {D : Subgroup G} (hd : Kernel D) :
    MaxNormal (D.subgroupOf (K G)) ∧
    ∀ E : Subgroup G, E ≤ D ↔ ⁅E,K G⁆ ≤ (D.subgroupOf (K G)).map (K G).subtype := by
  have hp : D.subgroupOf (K G) ≠ ⊤ :=
    fun h => hd.2.1 (finiteIndex_of_le (subgroupOf_eq_top.mp h))
  obtain ⟨M,hm,le⟩ := maximal_extension _ (hd.1.subgroupOf _) hp
  obtain ⟨A,ha,e,cond⟩ := extension five hm
  have incl : D ≤ A := by
    apply (cond D).mpr
    have sub := Subgroup.map_mono (f := (K G).subtype) le
    rw [subgroupOf_map_subtype] at sub
    have := hd.1
    exact (commutator_le_inf D _).trans sub
  have eq : D = A := incl.eq_or_lt.resolve_right (fun lt => ha.2.1 (hd.2.2 _ ha.1 lt))
  rw [eq,e]
  exact ⟨hm,cond⟩

/-- The bijection records actual kernels. It does not divide by automorphisms
of the ambient group. -/
noncomputable def correspondence (five : Five G) :
    {D : Subgroup G // Kernel D} ≃ {M : Subgroup (K G) // MaxNormal M} :=
  Equiv.ofBijective
    (fun D => ⟨D.val.subgroupOf (K G),(restriction five D.property).1⟩) (by
      constructor
      · intro D E he
        have eq : D.val.subgroupOf (K G) = E.val.subgroupOf (K G) :=
          congrArg Subtype.val he
        have d := (restriction five D.property).2
        have e := (restriction five E.property).2
        rw [eq] at d
        apply Subtype.ext
        exact le_antisymm ((e _).mpr ((d _).mp le_rfl)) ((d _).mpr ((e _).mp le_rfl))
      · intro M
        obtain ⟨D,hd,e,_⟩ := extension five M.property
        exact ⟨⟨D,hd⟩,Subtype.ext e⟩)

omit [Group.FG G] [(K G).FiniteIndex] in
theorem kernel_iff (D : Subgroup G) [hd : D.Normal] :
    Kernel D ↔ ¬Finite (G ⧸ D) ∧
      ∀ N : Subgroup (G ⧸ D), N.Normal → N ≠ ⊥ → N.FiniteIndex := by
  let q := QuotientGroup.mk' D
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have ker : q.ker = D := QuotientGroup.ker_mk' _
  constructor
  · intro h
    refine ⟨fun _ => h.2.1 finiteIndex_of_finite_quotient,?_⟩
    intro N hn ne
    have lt : D < N.comap q := by
      refine lt_of_eq_of_lt ker.symm (lt_of_le_of_ne (q.ker_le_comap _) ?_)
      exact fun he => ne (comap_injective (a₁ := N) (a₂ := ⊥) sur he.symm)
    rw [finiteIndex_iff, ← N.index_comap_of_surjective sur]
    exact finiteIndex_iff.mp (h.2.2 _ (hn.comap q) lt)
  · rintro ⟨hi,ji⟩
    refine ⟨hd,fun h => hi (finiteIndex_iff_finite_quotient.mp h),?_⟩
    intro E hn lt
    have ne : E.map q ≠ ⊥ := fun h =>
      lt.not_ge ((E.map_eq_bot_iff.mp h).trans ker.le)
    have := ji _ (hn.map q sur) ne
    have e : (E.map q).comap q = E := by
      rw [Subgroup.comap_map_eq,ker,sup_eq_left.mpr lt.le]
    exact e ▸ (inferInstance : ((E.map q).comap q).FiniteIndex)

end Burnside.JI

end Burnside5
