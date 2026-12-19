-- Burnside5/Core/Cascade.lean
import Burnside5.Core.EngelCriterion

namespace Burnside5

/-! One pair inside the residual stays infinite in every nontrivial quotient
of the residual. In particular it witnesses the failure of the Engel property
in every such quotient. -/
namespace Burnside.Cascade
open Subgroup Residual Engel
variable {G : Type} [Group G] {x y : G}

/-- Replacing a pair by two consecutive Engel values preserves finiteness in both directions. -/
theorem adjacent_terms (h : Five G) (x y : G) (n : ℕ) :
    Finite (closure ({seq x y n,seq x y (n+1)} : Set G)) ↔
    Finite (closure ({x,y} : Set G)) := by
  have E := Fibonacci.stage_succ (seq x y n) y 0
  change closure ({cm (seq x y n) y,seq x y n} : Set G) =
    closure ({seq x y n,cj (seq x y n) y} : Set G) at E
  rw [Set.pair_comm,seq,E,Single.adjacent h,iterate h]

def term (h : Five G) (x y : G) (i : ℕ) : K G :=
  ⟨seq x y (6+i), deep_mem h x y (by omega)⟩

theorem internal (h : Five G) (gen : closure ({x,y} : Set G) = ⊤) (i n : ℕ) :
    normalClosure ({seq (term h x y i) (term h x y (i+1)) n} : Set (K G)) = ⊤ := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  apply (JI.single_relation h _).mp
  let z := seq (term h x y i) (term h x y (i+1)) n
  let L := normalClosure ({z.val} : Set G)
  let q := QuotientGroup.mk' L
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective L
  have hq := five_of_surjective h q sur
  have gq := generated_of_surjective gen q sur
  have hz : q ((K G).subtype z) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  dsimp only [z] at hz
  rw [naturality,naturality] at hz
  change seq (q (seq x y (6+i))) (q (seq x y (6+i+1))) n = 1 at hz
  rw [naturality,naturality] at hz
  have fin := (adjacent_terms hq (q x) (q y) (6+i)).mp (finite_of_zero hq hz)
  rw [gq] at fin
  exact Finite.of_surjective (⊤ : Subgroup (G ⧸ L)).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

/-- A nontrivial homomorphism sends the specified pair to an infinite pair. -/
theorem infinite_image (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    {A : Type} [Group A] (f : K G →* A) (hne : f.ker ≠ ⊤) (i : ℕ) :
    ¬ Finite (closure ({f (term h x y i),f (term h x y (i+1))} : Set A)) := by
  intro fin
  let U := term h x y i
  let V := term h x y (i+1)
  let S := closure ({f U,f V} : Set A)
  have p : S ≤ f.range := (closure_le _).mpr
    (Set.pair_subset_iff.mpr ⟨⟨U,rfl⟩,⟨V,rfl⟩⟩)
  let a : S := ⟨f U,subset_closure (by simp)⟩
  let b : S := ⟨f V,subset_closure (by simp)⟩
  have he : Five S := by
    intro w
    apply Subtype.ext
    change w.val^5 = 1
    obtain ⟨t,ht⟩ := p w.property
    rw [← ht,← map_pow,show t^5 = 1 from Subtype.ext (h t.val),map_one]
  have e := congrArg S.subtype (six_of_finite he a b)
  rw [naturality,map_one] at e
  change seq (f U) (f V) 6 = 1 at e
  rw [← naturality] at e
  have sub : normalClosure ({seq U V 6} : Set (K G)) ≤ f.ker :=
    normalClosure_le_normal (Set.singleton_subset_iff.mpr (MonoidHom.mem_ker.mpr e))
  apply hne
  apply top_unique
  exact (internal h gen i 6).ge.trans sub


/-- A single explicit diagonal difference, with no condition on the maximal spectrum. -/
theorem one_difference (h : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    ∃ k ∈ K G, ∃ hw : cm x (cj x k) ∈ K G,
      normalClosure ({cm x (cj x k)} : Set G) = K G ∧
      normalClosure ({⟨cm x (cj x k),hw⟩} : Set (K G)) = ⊤ := by
  let k := seq y x 6
  let d := seq y x 7
  let w := cm x (cj x k)
  have kg : k ∈ K G := six_mem_any h _ _
  have dg : d ∈ K G := deep_mem h y x (by decide)
  have eg : seq y x 8 ∈ K G := deep_mem h y x (by decide)
  have eq : w = d * seq y x 8 * d⁻¹ := by
    change cm x (cj x k) = cm k x * cm (cm k x) x * (cm k x)⁻¹
    unfold cm cj
    group
  have wg : w ∈ K G := by rw [eq]; exact (K G).mul_mem ((K G).mul_mem dg eg) ((K G).inv_mem dg)
  have gy : closure ({y,x} : Set G) = ⊤ := by rwa [Set.pair_comm]
  let N := normalClosure ({w} : Set G)
  have mw : w ∈ N := subset_normalClosure (Set.mem_singleton _)
  have le : K G ≤ N := by
    rw [← ordinary h gy (show 6 ≤ 8 by decide)]
    apply normalClosure_le_normal
    apply Set.singleton_subset_iff.mpr
    have t := (inferInstance : N.Normal).conj_mem' _ mw d
    rw [eq,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] at t
    exact t
  refine ⟨k,kg,wg,le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr wg)) le,?_⟩
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  exact (JI.single_relation h _).mp (finiteIndex_iff_finite_quotient.mp (finiteIndex_of_le le))

end Burnside.Cascade

end Burnside5
