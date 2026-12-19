-- burnside-5/Burnside5/Core/FixedDescent.lean
import Burnside5.Core.SecondLift
import Mathlib.GroupTheory.Nilpotent

namespace Burnside5.Burnside.FixedDescent
open Subgroup Residual

variable {G : Type*} [Group G]

/-- At each step take the normal closure of the elements in N fixed
modulo the preceding step by conjugation by y. -/
def stage (N : Subgroup G) (y : G) : ℕ → Subgroup G
  | 0 => ⊥
  | i+1 => normalClosure {g : G | g ∈ N ∧ cm g y ∈ stage N y i}

instance normal_stage (N : Subgroup G) (y : G) (i : ℕ) : (stage N y i).Normal := by
  cases i <;> simp only [stage] <;> infer_instance

private theorem comm_mem (A : Subgroup G) [A.Normal] {u : G} (hu : u ∈ A) (v : G) :
    cm u v ∈ A :=
  A.mul_mem (A.inv_mem hu) ((inferInstance : A.Normal).conj_mem' _ hu v)

private theorem chain (N : Subgroup G) [N.Normal] (y : G) {x : G} (hx : x ∈ N)
    (i j : ℕ) (u : Engel.seq x y i ∈ stage N y j) : x ∈ stage N y (j+i) := by
  induction i generalizing j with
  | zero => exact u
  | succ i ih =>
    rw [show j+i.succ = (j+1)+i by omega]
    apply ih
    rw [stage]
    apply subset_normalClosure
    refine ⟨?_,u⟩
    clear ih u
    induction i with
    | zero => exact hx
    | succ i ih => exact comm_mem N ih _

/-- An arbitrary conjugate of the fourth Engel word suffices at the first step. -/
theorem stage_of_conjugate {x y v : G} (N : Subgroup G) [N.Normal] (hx : x ∈ N)
    (c : Commute y (cj (Engel.seq x y 4) v)) : x ∈ stage N y 5 := by
  have E (i : ℕ) : Engel.seq x y i ∈ N := by
    induction i with
    | zero => exact hx
    | succ i ih => exact comm_mem N ih _
  have f : cj (Engel.seq x y 4) v ∈ stage N y 1 := by
    apply subset_normalClosure
    exact ⟨(inferInstance : N.Normal).conj_mem' _ (E 4) v,
      mem_bot.mpr (cm_eq_one_iff.mpr c)⟩
  apply chain N y hx 4 1
  have u := (normal_stage N y 1).conj_mem _ f v
  rwa [show v * cj (Engel.seq x y 4) v * v⁻¹ = Engel.seq x y 4 by unfold cj; group] at u

/-- Five steps suffice in every finite marked group. -/
theorem finite_stage {D : Type} [Group D] [Finite D] (h : Five D)
    (x y : D) : x ∈ stage (normalClosure ({x} : Set D)) y 5 := by
  let r := Engel.seq x y 1 * Engel.seq x y 2
  have u : Engel.seq x y 4 = (cj (SecondLift.word x y) r)⁻¹ :=
    eq_inv_of_mul_eq_one_right (SecondLift.conjugate h x y)
  apply stage_of_conjugate (v := r⁻¹) _ (subset_normalClosure (Set.mem_singleton _))
  have p := (SecondLift.test h x y).mp (by infer_instance)
  rw [u,show cj (cj (SecondLift.word x y) r)⁻¹ r⁻¹ = (SecondLift.word x y)⁻¹
    by unfold cj; group]
  exact p.inv_right

theorem increasing (N : Subgroup G) (y : G) : Monotone (stage N y) := by
  apply monotone_nat_of_le_succ
  intro i
  induction i with
  | zero => exact bot_le
  | succ i ih =>
    change normalClosure {g : G | g ∈ N ∧ cm g y ∈ stage N y i} ≤
      normalClosure {g : G | g ∈ N ∧ cm g y ∈ stage N y (i+1)}
    exact normalClosure_mono (fun g hg => ⟨hg.1,ih hg.2⟩)

theorem maps {D : Type*} [Group D] (q : G →* D) (y : G)
    {N : Subgroup G} {M : Subgroup D} (le : N ≤ M.comap q) (i : ℕ) :
    stage N y i ≤ (stage M (q y) i).comap q := by
  induction i with
  | zero => exact bot_le
  | succ i ih =>
    rw [stage]
    apply normalClosure_le_normal
    intro w hw
    change q w ∈ stage M (q y) (i+1)
    rw [stage]
    apply subset_normalClosure
    refine ⟨le hw.1,?_⟩
    simpa only [mem_comap,cm,cj,map_mul,map_inv] using ih hw.2

theorem trivial_stages {N : Subgroup G} {y : G}
    (free : ∀ u ∈ N, Commute u y → u = 1) (i : ℕ) : stage N y i = ⊥ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [stage,ih]
    apply bot_unique
    apply normalClosure_le_normal
    intro u hu
    exact mem_bot.mpr (free u hu.1 (Triangle.cm_one_iff.mp (mem_bot.mp hu.2)))

theorem quotient_fixed {x y : G}
    (S : Subgroup G) [S.Normal] (e : S = ⨆ i,stage (normalClosure ({x} : Set G)) y i) :
    let q := QuotientGroup.mk' S
    ∀ u ∈ normalClosure ({q x} : Set (G ⧸ S)), Commute u (q y) → u = 1 := by
  let N := normalClosure ({x} : Set G)
  let q := QuotientGroup.mk' S
  have r : N.map q = normalClosure ({q x} : Set (G ⧸ S)) := by
    unfold N
    rw [map_normalClosure _ _ (QuotientGroup.mk'_surjective S),
      Set.image_singleton]
  dsimp only
  intro u hu c
  rw [← r] at hu
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hu
  have b : q (cm w y) = 1 := by
    simpa only [cm,cj,q,map_mul,map_inv] using Triangle.cm_one_iff.mpr c
  have z : cm w y ∈ S := (QuotientGroup.eq_one_iff _).mp b
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [e,mem_iSup_of_directed (increasing N y).directed_le] at z ⊢
  obtain ⟨i,hi⟩ := z
  exact ⟨i+1,subset_normalClosure ⟨hw,hi⟩⟩

/-- The universal test for a quotient in which the acting generator
has trivial centralizer in the base. -/
theorem free_iff :
    (∀ i, Free.x ∉ stage (normalClosure ({Free.x} : Set Free.B)) Free.y i) ↔
    ∃ (D : Type) (_ : Group D), Five D ∧ ¬Finite D ∧ ∃ x y : D,
      closure ({x,y} : Set D) = ⊤ ∧ x ≠ 1 ∧
        ∀ u ∈ normalClosure ({x} : Set D), Commute u y → u = 1 := by
  constructor
  · intro hn
    let N := normalClosure ({Free.x} : Set Free.B)
    let S := ⨆ i,stage N Free.y i
    let q := QuotientGroup.mk' S
    have sur : Function.Surjective q := QuotientGroup.mk'_surjective S
    have h := five_of_surjective Free.five q sur
    have gen := generated_of_surjective Free.generated q sur
    have fix := quotient_fixed (x := Free.x) (y := Free.y) S rfl
    have ne : q Free.x ≠ 1 := by
      intro c
      have m : Free.x ∈ S := (QuotientGroup.eq_one_iff _).mp c
      obtain ⟨i,hi⟩ := (mem_iSup_of_directed (increasing N Free.y).directed_le).mp m
      exact hn i hi
    refine ⟨Free.B ⧸ S,inferInstance,h,?_,q Free.x,q Free.y,gen,ne,fix⟩
    intro fin
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have pg : IsPGroup 5 (Free.B ⧸ S) := fun z => ⟨1,by simpa only [pow_one] using h z⟩
    have := pg.isNilpotent
    have nt : normalClosure ({q Free.x} : Set (Free.B ⧸ S)) ≠ ⊥ :=
      ne_bot_iff_exists_ne_one.mpr ⟨⟨q Free.x,subset_normalClosure (Set.mem_singleton _)⟩,
        fun he => ne (congrArg Subtype.val he)⟩
    obtain ⟨v,nv⟩ := ne_bot_iff_exists_ne_one.mp
      (Group.IsNilpotent.inf_center_ne_bot_of_normal nt)
    exact nv (Subtype.ext (fix v.val v.property.1 (mem_center_iff.mp v.property.2 (q Free.y)).symm))
  · rintro ⟨D,g,h,_,x,y,_,ne,fix⟩ i hi
    let q := Free.lift h x y
    have le : normalClosure ({Free.x} : Set Free.B) ≤
        (normalClosure ({x} : Set D)).comap q := by
      apply normalClosure_le_normal
      apply Set.singleton_subset_iff.mpr
      change Free.lift h x y Free.x ∈ normalClosure ({x} : Set D)
      rw [Free.lift_x]
      exact subset_normalClosure (Set.mem_singleton _)
    have r := maps q Free.y le i hi
    rw [mem_comap,show q Free.x = x from Free.lift_x _ _ _,
      show q Free.y = y from Free.lift_y _ _ _,trivial_stages fix] at r
    exact ne (mem_bot.mp r)

theorem infinite_of_fifth
    (avoid : Free.x ∉ stage (normalClosure ({Free.x} : Set Free.B)) Free.y 5) :
    ¬Finite Free.B :=
  fun _ => avoid (finite_stage Free.five _ _)

end Burnside5.Burnside.FixedDescent
