-- Burnside5/Core/Fibonacci.lean
import Burnside5.Core.FibonacciOrbit
import Burnside5.Core.Depth

namespace Burnside5

/-!
The recursion (a,b) ↦ ([a,b],a) adds lower central weights.
The fifth first-coordinate word therefore belongs to the finite
residual. If it vanishes in an infinite marked group, the first finite
adjacent pair must be nonabelian. Only three starting pairs need testing.
-/
namespace Burnside.Fibonacci
open Subgroup Residual
variable {G : Type*} [Group G] {x y : G}

def pair (x y : G) : ℕ → G × G
  | 0 => (x,y)
  | n+1 =>
    let z := pair x y n
    (cm z.1 z.2,z.1)

def a5 (x y : G) : G := (pair x y 5).1

def stage (x y : G) (n : ℕ) :=
  closure ({(pair x y n).1,(pair x y n).2} : Set G)

theorem weight (x y : G) : a5 x y ∈ (⊤ : Subgroup G).lowerCentralSeries 12 := by
  have t₀ := Depth.at_zero x
  have t₁ := t₀.bracket (Depth.at_zero y)
  have t₂ := t₁.bracket t₀
  have t₃ := t₂.bracket t₁
  have t₄ := t₃.bracket t₂
  have t₅ : Depth.At 12 (a5 x y) := (t₄.bracket t₃).reindex rfl
  exact t₅

theorem in_residual {H : Type} [Group H] {u v : H} (h : Five H)
    (gen : closure ({u,v} : Set H) = ⊤) : a5 u v ∈ K H := by
  rw [residual_gamma h gen]
  exact weight u v

theorem free_mem : a5 Free.x Free.y ∈ K Free.B := in_residual Free.five Free.generated

theorem stage_succ (x y : G) (n : ℕ) :
    let a := (pair x y n).1
    let b := (pair x y n).2
    stage x y (n+1) = closure ({a,cj a b} : Set G) := by
  intro a b
  change closure ({cm a b,a} : Set G) = closure ({a,cj a b} : Set G)
  apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
  · let S := closure ({a,cj a b} : Set G)
    have ha : a ∈ S := subset_closure (by simp)
    exact ⟨S.mul_mem (S.inv_mem ha) (subset_closure (by simp)),ha⟩
  · let S := closure ({cm a b,a} : Set G)
    have ha : a ∈ S := subset_closure (by simp)
    have hc : cm a b ∈ S := subset_closure (by simp)
    have hp := S.mul_mem ha hc
    rw [cm,mul_inv_cancel_left] at hp
    exact ⟨ha,hp⟩

theorem descend (h : Five G) {n : ℕ} (inf : ¬Finite (stage x y n)) :
    ¬ IsMulCommutative (stage x y (n+1)) := by
  intro ab
  let a := (pair x y n).1
  let b := (pair x y n).2
  rw [stage_succ] at ab
  let S := closure ({a,cj a b} : Set G)
  let r : S := ⟨a,subset_closure (by simp)⟩
  let t : S := ⟨cj a b,subset_closure (by simp)⟩
  have p := isMulCommutative_iff.mp ab r t
  have c : Commute a (cj a b) := congrArg (fun z : S => z.val) p
  exact inf (finite_pair h c)

theorem finite_third (h : Five G) (zero : a5 x y = 1) : Finite (stage x y 3) := by
  let a := (pair x y 3).1
  let b := (pair x y 3).2
  have c : Commute (cm a b) a := Square.cm_eq_one.mp zero
  have d : Commute a (cj a b) := by
    rw [show cj a b = a * cm a b by simp [cm]]
    exact (Commute.refl _).mul_right c.symm
  exact finite_pair h d

theorem drop (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (inf : ¬Finite G) (zero : a5 x y = 1) :
    ∃ n : ℕ, n < 3 ∧ ¬Finite (stage x y n) ∧ Finite (stage x y (n+1)) ∧
      ¬ IsMulCommutative (stage x y (n+1)) := by
  have inf₀ : ¬Finite (stage x y 0) := by
    change ¬Finite (closure ({x,y} : Set G))
    rw [gen]
    exact fun fin => inf (Finite.of_surjective (⊤ : Subgroup G).subtype
      (fun z => ⟨⟨z,mem_top z⟩,rfl⟩))
  by_cases fin₁ : Finite (stage x y 1)
  · exact ⟨0,by decide,inf₀,fin₁,descend h inf₀⟩
  by_cases fin₂ : Finite (stage x y 2)
  · exact ⟨1,by decide,fin₁,fin₂,descend h fin₁⟩
  exact ⟨2,by decide,fin₂,finite_third h zero,descend h fin₂⟩

/-- An infinite two-generator counterexample to the single relation
contains an infinite marked subgroup with finite nonabelian adjacency. -/
theorem obstruction (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (inf : ¬Finite G) (zero : a5 x y = 1) :
    ∃ a b : G, ¬Finite (closure ({a,b} : Set G)) ∧
      Finite (closure ({a,cj a b} : Set G)) ∧
      ¬ IsMulCommutative (closure ({a,cj a b} : Set G)) := by
  obtain ⟨n,_,ii,ff,cc⟩ := drop h gen inf zero
  rw [stage_succ] at ff cc
  exact ⟨_,_,ii,ff,cc⟩

end Burnside.Fibonacci

end Burnside5
