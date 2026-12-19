-- Burnside5/Core/TLocal.lean
import Burnside5.Core.TValidateCore
import Burnside5.Core.LocalWitness

namespace Burnside5

/-! Local relators, subgroup words and the 25 specified endpoints. -/
namespace Burnside.TC
open Validation Subgroup
variable {G : Type*} [Group G]

def localMap (x a : G) : ℕ → G := fun i => if i = 0 then x else a

namespace Validation

def LRel (u v : Word) : Word :=
  commW (commW v (conjW v u)) (v ++ conjW v u)

def lBase : List Word :=
  [LRel [0] [2], LRel [0,0] (inverse [0,0] ++ [0,2,0,2])]

def lSub : List Word :=
  [compress true ([2] ++ conjW [2] [0]), compress true (commW [2] (conjW [2] [0]))]

def shift (i : ℕ) := conjW [2] (List.replicate i 0)
def targetW (i j : ℕ) := compress true (commW (commW [2] (shift i)) (shift j))
def lTargets : List Word :=
  (List.range 5).flatMap fun i => (List.range 5).map fun j => targetW i j

theorem ev_LRel (f : ℕ → G) (u v : Word) :
    eval f (LRel u v) = Local.rel (eval f u) (eval f v) := by
  simp only [LRel, Local.rel, ev_comm, ev_conj, ev_append]

theorem ev_lBase {x a : G} (h₁ : Local.rel x a = 1) (h₂ : Local.second x a = 1) :
    ∀ w ∈ lBase, eval (localMap x a) w = 1 := by
  have hx : letter (localMap x a) 0 = x := rfl
  have ha : letter (localMap x a) 2 = a := rfl
  intro w hw
  simp only [lBase,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · rw [ev_LRel,ev_single,ev_single,hx,ha]; exact h₁
  · rw [ev_LRel,ev_append,ev_inv]
    simp only [ev_cons, ev_nil, mul_one, hx, ha]
    simpa only [Local.second,pow_two,mul_assoc] using h₂

theorem ev_lSub (five : Five G) (x a : G) :
    ∀ w ∈ lSub, eval (localMap x a) w ∈
      closure ({Local.firstGen x a,Local.secondGen x a} : Set G) := by
  have hx : letter (localMap x a) 0 = x := rfl
  have ha : letter (localMap x a) 2 = a := rfl
  intro w hw
  simp only [lSub,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · rw [ev_compress five,ev_append,ev_conj,ev_single,ev_single,ha,hx]
    apply subset_closure
    exact Set.mem_insert _ _
  · rw [ev_compress five,ev_comm,ev_conj,ev_single,ev_single,ha,hx]
    apply subset_closure
    exact Set.mem_insert_of_mem _ rfl

theorem ev_targetW (five : Five G) (x a : G) (i j : ℕ) :
    eval (localMap x a) (targetW i j) = Local.triple x a i j := by
  have hn (k : ℕ) : eval (localMap x a) (List.replicate k 0) = x ^ k := by
    induction k with
    | zero => simp [eval]
    | succ k ih =>
      rw [List.replicate_succ,ev_cons,ih,pow_succ']
      rfl
  rw [targetW,ev_compress five,ev_comm,ev_comm,shift,shift,ev_conj,ev_conj,hn,hn,ev_single]
  rfl

theorem mem_targetW (i j : Fin 5) : targetW i.val j.val ∈ lTargets := by
  exact List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,
    List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩⟩

end Validation

def localOK (rels : Array Word) (sub targets : List Word) : Bool :=
  rels.toList.all (allowed (allRels true lBase)) && sub == lSub && targets == lTargets

theorem localOK_sound {rels : Array Word} {sub targets : List Word}
    (ok : localOK rels sub targets = true) (five : Five G) (x a : G)
    (h₁ : Local.rel x a = 1) (h₂ : Local.second x a = 1) :
    (∀ w ∈ rels, eval (localMap x a) w = 1) ∧
    (∀ w ∈ sub, eval (localMap x a) w ∈
      closure ({Local.firstGen x a,Local.secondGen x a} : Set G)) ∧
    (∀ i j : Fin 5, ∃ t ∈ targets, eval (localMap x a) t = Local.triple x a i.val j.val) := by
  simp only [localOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨h,rfl⟩,rfl⟩ := ok
  refine ⟨fun w hw => allowed_sound five _ (ev_lBase h₁ h₂) (h w ?_),ev_lSub five x a,?_⟩
  · simpa using hw
  · exact fun i j => ⟨targetW i.val j.val,mem_targetW i j,ev_targetW five x a _ _⟩

end Burnside.TC

end Burnside5
