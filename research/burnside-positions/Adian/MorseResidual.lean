-- codex-2f29. The trial at length 160, and all later doublings.
import MorseTable
import MorseTest
namespace Burnside5.Burnside.Morse
open Free Subgroup Residual

theorem ev_map {G H : Type*} [Group G] [Group H] (f : G →* H) (a b : G) (w : List Bool) :
    f (ev a b w) = ev (f a) (f b) w := by
  induction w with
  | nil => exact map_one f
  | cons i w ih =>
    change f ((if i then b else a) * ev a b w) = _ * ev _ _ _
    rw [map_mul,ih]
    cases i <;> rfl

variable {G : Type} [Group G] {a b : G}

theorem finite_return (h : Five G) [Finite G] (a b : G) {n : ℕ} (hn : 5 ≤ n) :
    ev a b (probe n) = 1 := by
  rw [equal_test h]
  induction n, hn using Nat.le_induction with
  | base => exact finite_mark PC.step h a b
  | succ n _ ih =>
    rw [stage]
    simp only [ih]

theorem pair_test (h : Five G) (a b : G) {n : ℕ} (hn : 5 ≤ n) :
    Small a b ↔ ev a b (probe n) = 1 := by
  refine ⟨fun fin => ?_,kills h⟩
  let L := closure ({a,b} : Set G)
  let A : L := ⟨a,subset_closure (by simp)⟩
  let C : L := ⟨b,subset_closure (by simp)⟩
  have : Finite L := fin
  have law : Five L := fun g => Subtype.ext (h g.val)
  have e := congrArg L.subtype (finite_return law A C hn)
  rw [ev_map,map_one] at e
  exact e

theorem at_160 : Finite B ↔ ev x y (probe 5) = 1 :=
  ⟨fun _ => finite_return five x y le_rfl,fun e => at_free (kills five e)⟩

theorem at_160_length : (probe 5).length = 160 := (probe_length 5).trans rfl

theorem at_160_no_overlap (c : Bool) (v : List Bool) :
    ¬ List.IsInfix ((c :: v) ++ (c :: v) ++ [c]) (probe 5) :=
  fun l => word_no_overlap_infix _ c v (List.IsInfix.trans l (part 5).isInfix)

theorem residual (h : Five G) (a b : G) {n : ℕ} (hn : 5 ≤ n) :
    ev a b (probe n) ∈ K G := by
  apply mem_K_iff_normal.mpr
  intro L _ _
  let q := QuotientGroup.mk' L
  have hq := five_of_surjective h q (QuotientGroup.mk'_surjective L)
  apply (QuotientGroup.eq_one_iff _).mp
  change q _ = 1
  rw [ev_map]
  exact finite_return hq _ _ hn

theorem ordinary (h : Five G) (gen : closure ({a,b} : Set G) = ⊤)
    {n : ℕ} (hn : 5 ≤ n) : normalClosure ({ev a b (probe n)} : Set G) = K G := by
  have := finiteIndex_iff_finite_quotient.mpr (quotient_test h gen n)
  exact le_antisymm (normalClosure_le_normal
    (Set.singleton_subset_iff.mpr (residual h a b hn))) (K_le _)

theorem internal (h : Five G) (gen : closure ({a,b} : Set G) = ⊤)
    {n : ℕ} (hn : 5 ≤ n) :
    normalClosure ({⟨ev a b (probe n),residual h a b hn⟩} : Set (K G)) = ⊤ := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  exact (JI.single_relation h _).mp (quotient_test h gen n)

#print axioms ev_map
#print axioms finite_return
#print axioms pair_test
#print axioms at_160
#print axioms at_160_length
#print axioms at_160_no_overlap
#print axioms residual
#print axioms ordinary
#print axioms internal
end Burnside5.Burnside.Morse
