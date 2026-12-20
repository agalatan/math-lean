import Burnside5.Core.FortyTwo

/-! A three-syllable collision at HWW indices 4 and 6. -/
namespace Burnside5.Burnside.RadiusThree
open Subgroup Residual Engel
variable {G : Type*} [Group G]

def hit (a d : G) : Prop := a * d^2 * a = d * a^2 * d

theorem hit_iff (a d : G) : hit a d ↔ Commute (a*d) (d*a) := by
  change _ ↔ a*d*(d*a) = d*a*(a*d)
  simp only [hit, pow_two, mul_assoc]

def test (x y : G) : Prop := hit (seq y x 2) (seq y x 3)

theorem compressed (a x : G) :
    hit a (cm a x) ↔ Commute (cj a x) (cj (cj a x) a) := by
  have t : cm a x * a = cj (cj a x) a := by unfold cm cj; group
  rw [hit_iff,t,show a * cm a x = cj a x by unfold cm; group]

theorem finite_of_test (h : Five G) {x y : G} (e : test x y) :
    Finite (closure ({x,y} : Set G)) := by
  let a := seq y x 2
  have co := (compressed a x).mp e
  have f := Fibonacci.finite_pair h co
  rw [Set.pair_comm,Single.adjacent h] at f
  rw [Set.pair_comm]
  exact (Engel.iterate h y x 2).mp f

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem rows :
    PC.entry 2 1 = [3] ∧ PC.entry 3 1 = [4] ∧ PC.entry 4 1 = [6] ∧
    PC.pcMul [4,6,6] [4] = PC.pcMul [6] [4,4,6] := by decide +kernel

variable {H : Type} [Group H]

theorem test_of_finite [Finite H] (h : Five H) (x y : H) : test x y := by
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
  have e := congrArg (PC.value g) d
  rw [PC.pcMul_ok h m,PC.pcMul_ok h m] at e
  simpa only [test,hit,seq,s1,s2,s3,PC.vcons,z,mul_one,pow_two,mul_assoc] using e

theorem pair_iff (h : Five H) (x y : H) :
    Finite (closure ({x,y} : Set H)) ↔ test x y := by
  refine ⟨fun hf => ?_,finite_of_test h⟩
  let L := closure ({x,y} : Set H)
  let a : L := ⟨x,subset_closure (by simp)⟩
  let b : L := ⟨y,subset_closure (by simp)⟩
  have ha : Five L := fun g => Subtype.ext (h g.val)
  have e := test_of_finite ha a b
  unfold test hit at e
  have w := congrArg L.subtype e
  simp only [map_mul,map_pow,Engel.naturality] at w
  exact w

theorem free_iff : Finite Free.B ↔ test Free.x Free.y := by
  rw [← pair_iff Free.five,Free.generated]
  exact ⟨fun _ => inferInstance,fun _ => Finite.of_surjective (⊤ : Subgroup Free.B).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)⟩

theorem link42 (h : Five H) (x y : H) :
    test x y ↔ FortyTwo.word x y = 1 :=
  (pair_iff h x y).symm.trans (FortyTwo.pair_iff h x y)

#print axioms free_iff
#print axioms link42
end Burnside5.Burnside.RadiusThree
