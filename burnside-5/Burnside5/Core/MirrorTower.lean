-- Burnside5/Core/MirrorTower.lean
import Burnside5.Core.MirrorDepth

/-! Explicit fixed normal generators at arbitrary depth. -/
namespace Burnside.Mirror
open Subgroup Residual
variable {G : Type*} [Group G]

def tower (x y : G) : ℕ → G
  | 0 => x
  | n+1 => if n % 2 = 0 then M (tower x y n) y else D (tower x y n) y

theorem tower_finite (h : Five G) (x y : G) (n : ℕ) :
    F (tower x y n) y ↔ F x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tower]
    split
    · exact (M_finite h _ _).trans ih
    · exact (D_finite h _ _).trans ih

theorem tower_depth (h : Five G) (x y : G) (n : ℕ) : Depth.At n (tower x y n) := by
  induction n with
  | zero => exact Depth.at_zero _
  | succ n ih =>
    have e := ih.bracket (Depth.at_zero y)
    simp only [Nat.add_zero] at e
    rw [tower]
    split
    · exact M_normal (N:=LCS G (n+1)) h e
    · exact D_normal (N:=LCS G (n+1)) e

theorem tower_symm (h : Five G) (x y : G) (n : ℕ) :
    tower x⁻¹ y⁻¹ n = if n % 2 = 0 then (tower x y n)⁻¹ else tower x y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tower,ih]
    by_cases hn : n % 2 = 0
    · simp only [ite_eq_left hn,ite_eq_right (show (n+1)%2 ≠ 0 by omega),M_symm h]
    · simp only [ite_eq_right hn,ite_eq_left (show (n+1)%2 = 0 by omega),D_symm]

theorem tower_map {H : Type*} [Group H] (f : G →* H) (x y : G) (n : ℕ) :
    f (tower x y n) = tower (f x) (f y) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tower,tower]
    split <;> simp only [M,D,cj,z,root,map_inv,map_mul,map_pow,ih]

theorem tower_fixed (h : Five G) {f : G →* G} {x y : G}
    (fx : f x = x⁻¹) (fy : f y = y⁻¹) (n : ℕ) (hn : n % 2 = 1) :
    f (tower x y n) = tower x y n := by
  rw [tower_map,fx,fy,tower_symm h,hn,ite_eq_right (by decide : 1 ≠ (0:ℕ))]

theorem tower_quotient {x y : G} (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (n : ℕ) : Finite (G ⧸ normalClosure ({tower x y n} : Set G)) := by
  let L := normalClosure ({tower x y n} : Set G)
  let q := QuotientGroup.mk' L
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective L
  have hz : tower (q x) (q y) n = 1 := by
    rw [← tower_map]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  have hf := five_of_surjective h q sur
  have fin : F (q x) (q y) := by
    apply (tower_finite hf _ _ n).mp
    rw [hz]
    exact Fibonacci.finite_pair hf (Commute.one_left _)
  unfold F at fin
  rw [generated_of_surjective gen q sur] at fin
  exact Finite.of_surjective (⊤ : Subgroup (G ⧸ L)).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

section Small
variable {H : Type} [Group H] {x y : H}

theorem tower_mem (h : Five H) (gen : closure ({x,y} : Set H) = ⊤)
    {n : ℕ} (hn : 12 ≤ n) : tower x y n ∈ K H := by
  rw [residual_gamma h gen]
  exact (tower_depth h x y n).descend hn

theorem tower_ordinary (h : Five H) (gen : closure ({x,y} : Set H) = ⊤)
    {n : ℕ} (hn : 12 ≤ n) : normalClosure ({tower x y n} : Set H) = K H := by
  have := finiteIndex_iff_finite_quotient.mpr (tower_quotient h gen n)
  exact le_antisymm (normalClosure_le_normal
    (Set.singleton_subset_iff.mpr (tower_mem h gen hn))) (K_le _)

theorem tower_internal (h : Five H) (gen : closure ({x,y} : Set H) = ⊤)
    {n : ℕ} (hn : 12 ≤ n) :
    normalClosure ({⟨tower x y n,tower_mem h gen hn⟩} : Set (K H)) = ⊤ := by
  have : Group.FG H := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  exact (JI.single_relation h _).mp (tower_quotient h gen n)

theorem thirteen (h : Five H) (gen : closure ({x,y} : Set H) = ⊤)
    {f : H →* H} (fx : f x = x⁻¹) (fy : f y = y⁻¹) :
    f (tower x y 13) = tower x y 13 ∧
    normalClosure ({⟨tower x y 13,tower_mem h gen (by decide)⟩} : Set (K H)) = ⊤ :=
  ⟨tower_fixed h fx fy _ (by decide), tower_internal h gen (by decide)⟩

#print axioms tower_depth
#print axioms tower_quotient
#print axioms thirteen
end Small
end Burnside.Mirror
