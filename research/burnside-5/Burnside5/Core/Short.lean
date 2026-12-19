-- Burnside5/Core/Short.lean
import Burnside5.Core.EngelCriterion

namespace Burnside5

/-! A 50-letter cyclically reduced normal generator of the finite residual. -/
namespace Burnside.Short
open Subgroup Residual Engel

/-- Lowercase letters are the generators, uppercase letters their inverses. -/
def letters : String := "YxyxYXyxYxyXYXyXXYxyxYXyxYxyXYXyxYxyxYXyXXYxyXYXyx"

variable {G : Type*} [Group G] {x y : G}

def letter (x y : G) (c : Char) : G :=
  if c = 'x' then x else if c = 'y' then y else if c = 'X' then x⁻¹ else y⁻¹

def word (x y : G) : G := (letters.toList.map (letter x y)).prod

def valid : List Char → Bool
  | [] => true
  | a :: l =>
    let inv := if a == 'x' then 'X' else if a == 'y' then 'Y' else if a == 'X' then 'x' else 'y'
    ['x','y','X','Y'].contains a && l.head? != some inv && valid l

/-- Two consecutive copies have no freely cancelling adjacent letters. -/
theorem spelling : letters.toList.length = 50 ∧
    valid (letters.toList ++ letters.toList) = true := by
  constructor <;> rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
/-- The short word is obtained by cyclically reducing the commutator. -/
theorem expansion (x y : G) :
    cm (seq y x 3) (seq y x 4) = cj (word x y) (x^3) := by
  have e : word x y = List.prod
      [y⁻¹,x,y,x,y⁻¹,x⁻¹,y,x,y⁻¹,x,
       y,x⁻¹,y⁻¹,x⁻¹,y,x⁻¹,x⁻¹,y⁻¹,x,y,
       x,y⁻¹,x⁻¹,y,x,y⁻¹,x,y,x⁻¹,y⁻¹,
       x⁻¹,y,x,y⁻¹,x,y,x,y⁻¹,x⁻¹,y,
       x⁻¹,x⁻¹,y⁻¹,x,y,x⁻¹,y⁻¹,x⁻¹,y,x] := by rfl
  rw [e]
  simp only [List.prod_cons,List.prod_nil,seq,cm,cj,pow_succ,pow_zero,one_mul]
  group

theorem zero_iff (x y : G) :
    word x y = 1 ↔ cm (seq y x 3) (seq y x 4) = 1 := by
  rw [expansion,cj]
  constructor
  · intro h
    rw [h,mul_one,inv_mul_cancel]
  · intro h
    apply mul_left_cancel (a := (x^3)⁻¹)
    apply mul_right_cancel (b := x^3)
    rw [h,mul_one,inv_mul_cancel]

theorem finite_of_zero (h : Five G) (hz : word x y = 1) :
    Finite (closure ({x,y} : Set G)) := by
  rw [Set.pair_comm]
  apply (Engel.iterate h y x 3).mp
  apply Fibonacci.finite_pair h
  apply Triangle.cm_one_iff.mp
  rw [Depth.self_cj]
  exact (zero_iff x y).mp hz

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem rows :
    PC.entry 2 1 = [3] ∧ PC.entry 3 1 = [4] ∧ PC.entry 4 1 = [6] ∧
    ∀ i ∈ PC.entry 6 1, 6 < i ∧ PC.entry i 6 = [] := by decide +kernel

private theorem commute_row {g : ℕ → G} (m : PC.Matches g PC.entry)
    (w : PC.W) (ok : ∀ i ∈ w, 6 < i ∧ PC.entry i 6 = []) :
    Commute (g 6) (PC.value g w) := by
  induction w with
  | nil => exact Commute.one_right _
  | cons a w ih =>
    obtain ⟨lt,nil⟩ := ok a (by simp)
    have e := m a 6 lt
    rw [nil] at e
    rw [PC.vcons]
    exact (Triangle.cm_one_iff.mp e).symm.mul_right (ih (fun i hi => ok i (List.mem_cons_of_mem _ hi)))

theorem naturality {H : Type*} [Group H] (f : G →* H) (x y : G) :
    f (word x y) = word (f x) (f y) := by
  have e := congrArg f (expansion x y)
  rw [show f (cm (seq y x 3) (seq y x 4)) = cm (seq (f y) (f x) 3) (seq (f y) (f x) 4)
    by simp only [cm,cj,map_mul,map_inv,Engel.naturality],expansion] at e
  simp only [cj,map_mul,map_inv,map_pow,mul_left_inj,mul_right_inj] at e
  exact e.symm

section Small
variable {H : Type} [Group H] {u v : H}

/-- In the HWW marking, the third Engel element is g₆ and every factor
of the fourth Engel element commutes with g₆. -/
theorem finite_word [Finite H] (h : Five H) (x y : H) : word x y = 1 := by
  apply (zero_iff x y).mpr
  obtain ⟨g,rfl,rfl,_,_,m⟩ := PC.Good.of_finite PC.step H h x y
  obtain ⟨a,b,c,d⟩ := rows
  have s1 := m 2 1 (by decide)
  have s2 := m 3 1 (by decide)
  have s3 := m 4 1 (by decide)
  rw [a,PC.vcons] at s1
  rw [b,PC.vcons] at s2
  rw [c,PC.vcons] at s3
  have z : PC.value g [] = 1 := rfl
  simp only [z,mul_one] at s1 s2 s3
  simp only [seq,s1,s2,s3,m 6 1 (by decide)]
  exact Triangle.cm_one_iff.mpr (commute_row m _ d)

theorem pair_iff (h : Five H) (x y : H) :
    Finite (closure ({x,y} : Set H)) ↔ word x y = 1 := by
  refine ⟨fun hf => ?_,finite_of_zero h⟩
  let A := closure ({x,y} : Set H)
  let a : A := ⟨x,subset_closure (by simp)⟩
  let b : A := ⟨y,subset_closure (by simp)⟩
  have ha : Five A := fun g => Subtype.ext (h g.val)
  have e := congrArg A.subtype (finite_word ha a b)
  rw [naturality,map_one] at e
  exact e

theorem mem (h : Five H) (x y : H) : word x y ∈ K H := by
  apply mem_K_iff_normal.mpr
  intro N _ _
  let f := QuotientGroup.mk' N
  have hf := five_of_surjective h f (QuotientGroup.mk'_surjective N)
  have e := finite_word hf (f x) (f y)
  rw [← naturality] at e
  exact (QuotientGroup.eq_one_iff _).mp e

theorem quotient (h : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    Finite (G ⧸ normalClosure ({word x y} : Set G)) := by
  let L := normalClosure ({word x y} : Set G)
  let q := QuotientGroup.mk' L
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective L
  have hz : word (q x) (q y) = 1 := by
    rw [← naturality]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  have fin := finite_of_zero (five_of_surjective h q sur) hz
  rw [generated_of_surjective gen q sur] at fin
  exact Finite.of_surjective (⊤ : Subgroup (G ⧸ L)).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

theorem ordinary (h : Five H) (gen : closure ({u,v} : Set H) = ⊤) :
    normalClosure ({word u v} : Set H) = K H := by
  have := finiteIndex_iff_finite_quotient.mpr (quotient h gen)
  exact le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr (mem h u v)))
    (K_le _)

theorem internal (h : Five H) (gen : closure ({u,v} : Set H) = ⊤) :
    normalClosure ({⟨word u v,mem h u v⟩} : Set (K H)) = ⊤ := by
  have : Group.FG H := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  exact (JI.single_relation h _).mp (quotient h gen)

/-- The same conclusions for the original commutator, before cyclic reduction. -/
theorem commutator_iff (h : Five H) (x y : H) :
    Finite (closure ({x,y} : Set H)) ↔ Commute (seq y x 3) (seq y x 4) :=
  ((pair_iff h x y).trans (zero_iff x y)).trans Triangle.cm_one_iff

theorem commutator_mem (h : Five H) (x y : H) :
    cm (seq y x 3) (seq y x 4) ∈ K H := by
  rw [expansion]
  exact (inferInstance : (K H).Normal).conj_mem' _ (mem h x y) _

theorem commutator_ordinary (h : Five H) (gen : closure ({u,v} : Set H) = ⊤) :
    normalClosure ({cm (seq v u 3) (seq v u 4)} : Set H) = K H := by
  apply le_antisymm
  · exact normalClosure_le_normal (Set.singleton_subset_iff.mpr (commutator_mem h u v))
  rw [← ordinary h gen,expansion]
  apply normalClosure_le_normal
  apply Set.singleton_subset_iff.mpr
  let L := normalClosure ({cj (word u v) (u^3)} : Set H)
  have m : cj (word u v) (u^3) ∈ L := subset_normalClosure (Set.mem_singleton _)
  have p := (inferInstance : L.Normal).conj_mem _ m (u^3)
  rw [show u^3 * cj (word u v) (u^3) * (u^3)⁻¹ = word u v by unfold cj; group] at p
  exact p

theorem commutator_internal (h : Five H) (gen : closure ({u,v} : Set H) = ⊤) :
    normalClosure ({⟨cm (seq v u 3) (seq v u 4),commutator_mem h u v⟩} :
      Set (K H)) = ⊤ := by
  have : Group.FG H := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  apply (JI.single_relation h _).mp
  have f := finiteIndex_iff_finite_quotient.mpr (quotient h gen)
  rw [ordinary h gen,← commutator_ordinary h gen] at f
  exact finiteIndex_iff_finite_quotient.mp f

theorem free_ordinary :
    normalClosure ({word Free.x Free.y} : Set Free.B) = K Free.B :=
  ordinary Free.five Free.generated

theorem free_internal :
    normalClosure ({⟨word Free.x Free.y,mem Free.five Free.x Free.y⟩} :
      Set (K Free.B)) = ⊤ :=
  internal Free.five Free.generated

theorem free_finite_iff :
    Finite Free.B ↔ word Free.x Free.y = 1 := by
  refine ⟨fun _ => finite_word Free.five _ _, fun hz => ?_⟩
  have fin := finite_of_zero Free.five hz
  rw [Free.generated] at fin
  exact Finite.of_surjective (⊤ : Subgroup Free.B).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

end Small

end Burnside.Short

end Burnside5
