-- Burnside5/Core/EngelCriterion.lean
import Burnside5.Core.EngelSix
import Burnside5.Core.Single

namespace Burnside5

/-! If an Engel sequence ever reaches one, the generating pair is finite.
In particular one relation suffices, with the commutator taken in a
single specified order at the given pair. -/
namespace Burnside.Engel
open Subgroup Residual
variable {G : Type*} [Group G] {x y : G}

theorem step (h : Five G) (x y : G) :
    Finite (closure ({cm x y,y} : Set G)) ↔ Finite (closure ({x,y} : Set G)) := by
  have he : closure ({cm x y,y} : Set G) = closure ({cm y x,y} : Set G) := by
    rw [Triangle.cm_swap y x]
    apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
    · exact ⟨(closure ({cm y x,y} : Set G)).inv_mem (subset_closure (Set.mem_insert _ _)),
        subset_closure (by simp)⟩
    · refine ⟨?_,subset_closure (by simp)⟩
      change cm y x ∈ closure ({(cm y x)⁻¹,y} : Set G)
      simpa only [inv_inv] using (closure ({(cm y x)⁻¹,y} : Set G)).inv_mem
        (show (cm y x)⁻¹ ∈ _ from subset_closure (Set.mem_insert _ _))
  have he' : closure ({cm y x,y} : Set G) = closure ({y,cj y x} : Set G) :=
    Fibonacci.stage_succ y x 0
  rw [he,he',Single.adjacent h,Set.pair_comm y x]

theorem iterate (h : Five G) (x y : G) (n : ℕ) :
    Finite (closure ({seq x y n,y} : Set G)) ↔ Finite (closure ({x,y} : Set G)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [seq,step h,ih]

theorem finite_of_zero (h : Five G) {n : ℕ} (hz : seq x y n = 1) :
    Finite (closure ({x,y} : Set G)) := by
  apply (iterate h x y n).mp
  rw [hz]
  apply Fibonacci.finite_pair h
  exact Commute.one_left _

theorem naturality {H : Type*} [Group H] (f : G →* H) (x y : G) (n : ℕ) :
    f (seq x y n) = seq (f x) (f y) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [seq,cm,cj,map_mul,map_inv,ih]

theorem quotient (h : Five G) (gen : closure ({x,y} : Set G) = ⊤) (n : ℕ) :
    Finite (G ⧸ normalClosure ({seq x y n} : Set G)) := by
  let L := normalClosure ({seq x y n} : Set G)
  let q := QuotientGroup.mk' L
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective L
  have hz : seq (q x) (q y) n = 1 := by
    rw [← naturality]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  have fin := finite_of_zero (five_of_surjective h q sur) hz
  rw [generated_of_surjective gen q sur] at fin
  exact Finite.of_surjective (⊤ : Subgroup (G ⧸ L)).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)


section Small
variable {H : Type} [Group H] {u v : H}

theorem pair_iff_six (h : Five H) (x y : H) :
    Finite (closure ({x,y} : Set H)) ↔ seq x y 6 = 1 := by
  refine ⟨fun hf => ?_,finite_of_zero h⟩
  let A := closure ({x,y} : Set H)
  let a : A := ⟨x,subset_closure (by simp)⟩
  let b : A := ⟨y,subset_closure (by simp)⟩
  have ha : Five A := fun g => Subtype.ext (h g.val)
  have e := congrArg A.subtype (six_of_finite ha a b)
  rw [naturality,map_one] at e
  exact e

theorem dichotomy (h : Five H) (x y : H) :
    (∃ n : ℕ, seq x y n = 1) ↔ seq x y 6 = 1 :=
  ⟨fun ⟨_,e⟩ => (pair_iff_six h x y).mp (finite_of_zero h e),fun e => ⟨6,e⟩⟩

theorem deep_mem (h : Five H) (u v : H) {n : ℕ} (hn : 6 ≤ n) :
    seq u v n ∈ K H := by
  induction n,hn using Nat.le_induction with
  | base => exact six_mem_any h u v
  | succ n _ ih =>
    exact (K H).mul_mem ((K H).inv_mem ih) ((inferInstance : (K H).Normal).conj_mem' _ ih v)

theorem ordinary (h : Five H) (gen : closure ({u,v} : Set H) = ⊤)
    {n : ℕ} (hn : 6 ≤ n) :
    normalClosure ({seq u v n} : Set H) = K H := by
  have := finiteIndex_iff_finite_quotient.mpr (quotient h gen n)
  exact le_antisymm (normalClosure_le_normal
    (Set.singleton_subset_iff.mpr (deep_mem h u v hn))) (K_le _)

theorem internal (h : Five H) (gen : closure ({u,v} : Set H) = ⊤)
    {n : ℕ} (hn : 6 ≤ n) :
    normalClosure ({⟨seq u v n,deep_mem h u v hn⟩} : Set (K H)) = ⊤ := by
  have : Group.FG H := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  exact (JI.single_relation h _).mp (quotient h gen n)

theorem free_six :
    normalClosure ({seq Free.x Free.y 6} : Set Free.B) = K Free.B :=
  ordinary Free.five Free.generated le_rfl

theorem free_finite_iff :
    Finite Free.B ↔ seq Free.x Free.y 6 = 1 := by
  refine ⟨fun _ => six_of_finite Free.five _ _, fun hz => ?_⟩
  have fin := finite_of_zero Free.five hz
  rw [Free.generated] at fin
  exact Finite.of_surjective (⊤ : Subgroup Free.B).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

end Small
end Burnside.Engel

end Burnside5
