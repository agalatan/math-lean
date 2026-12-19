-- Burnside5/Core/Depth.lean
import Burnside5.Core.OldWords
import Burnside5.Core.Main

namespace Burnside5

/-!
For Mathlib's zero-based lower central series, a weight-n element lies
in term n−1. The estimates below work for every group.
-/
namespace Burnside.Depth
open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- Three subgroups lemma modulo an arbitrary normal subgroup. -/
theorem rotate {A B C N : Subgroup G} [N.Normal]
    (h₁ : ⁅⁅B,C⁆,A⁆ ≤ N) (h₂ : ⁅⁅C,A⁆,B⁆ ≤ N) : ⁅⁅A,B⁆,C⁆ ≤ N := by
  let π := QuotientGroup.mk' N
  have eq (U : Subgroup G) : U ≤ N ↔ U.map π = ⊥ := by
    rw [Subgroup.map_eq_bot_iff,show π.ker = N from QuotientGroup.ker_mk' _]
  rw [eq,Subgroup.map_commutator,Subgroup.map_commutator] at h₁ h₂ ⊢
  exact commutator_commutator_eq_bot_of_rotate h₁ h₂

theorem lower_comm (G : Type*) [Group G] (i j : ℕ) :
    ⁅(⊤ : Subgroup G).lowerCentralSeries i,(⊤ : Subgroup G).lowerCentralSeries j⁆ ≤
      (⊤ : Subgroup G).lowerCentralSeries (i+j+1) := by
  induction i generalizing j with
  | zero =>
    rw [lowerCentralSeries_zero,commutator_comm,Nat.zero_add,lowerCentralSeries_succ]
  | succ i ih =>
    rw [lowerCentralSeries_succ]
    apply rotate
    · rw [commutator_comm (⊤ : Subgroup G),← lowerCentralSeries_succ,commutator_comm,
        show i+1+j+1 = i+(j+1)+1 by omega]
      exact ih (j+1)
    · rw [commutator_comm _ ((⊤ : Subgroup G).lowerCentralSeries i),
        show i+1+j+1 = i+j+1+1 by omega,lowerCentralSeries_succ _ (i+j+1)]
      exact commutator_mono_left (ih j)

theorem cm_mem {i j : ℕ} {a b : G}
    (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries i)
    (hb : b ∈ (⊤ : Subgroup G).lowerCentralSeries j) :
    cm a b ∈ (⊤ : Subgroup G).lowerCentralSeries (i+j+1) := by
  apply lower_comm G i j
  rw [show cm a b = ⁅a⁻¹,b⁻¹⁆ by simp [cm,cj,commutatorElement_def,mul_assoc]]
  exact commutator_mem_commutator (inv_mem ha) (inv_mem hb)

theorem self_cj (a b : G) : cm a (cj a b) = cm a (cm a b) := by
  unfold cm cj
  group

def At (n : ℕ) (a : G) : Prop := a ∈ (⊤ : Subgroup G).lowerCentralSeries n

theorem At.inv {i : ℕ} {a : G} (ha : At i a) : At i a⁻¹ :=
  ((⊤ : Subgroup G).lowerCentralSeries i).inv_mem ha

theorem At.bracket {i j : ℕ} {a b : G} (ha : At i a) (hb : At j b) :
    At (i+j+1) (cm a b) := cm_mem (i:=i) (j:=j) ha hb

theorem At.descend {i j : ℕ} {a : G} (ha : At i a) (hle : j ≤ i) : At j a :=
  (⊤ : Subgroup G).lowerCentralSeries_antitone hle ha

theorem At.move {i : ℕ} {a b : G} (ha : At i a) (eq : b = a) : At i b :=
  eq.symm ▸ ha

theorem At.conj_self {i j : ℕ} {a b : G} (ha : At i a) (hb : At j b) :
    At (i+(i+j+1)+1) (cm a (cj a b)) :=
  (ha.bracket (ha.bracket hb)).move (self_cj a b)

theorem at_zero (a : G) : At 0 a := mem_top a

theorem At.reindex {i j : ℕ} {a : G} (ha : At i a) (eq : i = j) : At j a := eq ▸ ha

theorem c_aux (x y : G) : At 1 (Words.c x y) := by
  unfold Words.c
  exact ((at_zero x).bracket (at_zero y)).reindex rfl

theorem t_aux (x y : G) : At 4 (Words.T x y) := by
  unfold Words.T Words.D
  exact ((c_aux x y).conj_self (at_zero x)).reindex rfl

theorem w_aux (x y : G) : At 7 (Old.W x y) := by
  have g : At 2 (cj (Words.c x y) y * (Words.c x y)⁻¹) :=
    (((c_aux x y).inv.bracket (at_zero y)).inv.reindex (j:=2) rfl).move (by unfold cm cj; group)
  unfold Old.W
  exact ((t_aux x y).bracket g).reindex rfl

theorem T_deep (x y : G) : Words.T x y ∈ (⊤ : Subgroup G).lowerCentralSeries 4 :=
  t_aux x y

theorem W_deep (x y : G) : Old.W x y ∈ (⊤ : Subgroup G).lowerCentralSeries 7 :=
  w_aux x y

theorem W_comm (x y h : G) :
    cm (Old.W x y) (cj (Old.W x y) h) ∈ (⊤ : Subgroup G).lowerCentralSeries 12 :=
  ((w_aux x y).conj_self (at_zero h)).descend (j:=12) (by decide)

theorem T_comm (x y h : G) (hh : h ∈ normalClosure ({Words.T x y} : Set G)) :
    cm (Words.T x y) (cj (Words.T x y) h) ∈ (⊤ : Subgroup G).lowerCentralSeries 12 := by
  have hm : At 4 h :=
    normalClosure_le_normal (Set.singleton_subset_iff.mpr (T_deep x y)) hh
  exact ((t_aux x y).conj_self hm).descend (j:=12) (by decide)

end Burnside.Depth

end Burnside5
