-- Burnside5/Core/EngelSix.lean
import Burnside5.Core.PCStep

namespace Burnside5

namespace Burnside.Engel
open Subgroup Residual

def seq {G : Type*} [Group G] (x y : G) : ℕ → G
  | 0 => x
  | n+1 => cm (seq x y n) y

/-- Collecting just two products suffices to derive the Engel identity.
The Havas--Wall--Wamsley marking is taken in reverse order. -/
private def four : PC.W := PC.entry 6 1

private def five : PC.W := [23,23,29,29,29,29,32,32]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem products :
    PC.entry 2 1 = [3] ∧ PC.entry 3 1 = [4] ∧ PC.entry 4 1 = [6] ∧
    PC.pcMul four [1] = 1 :: PC.pcMul four five ∧
    PC.pcMul five [1] = 1 :: five := by decide +kernel

private theorem six_map_aux {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) (n : ℕ) :
    f (seq x y n) = seq (f x) (f y) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [seq,cm,cj,map_mul,map_inv,ih]

theorem six_of_finite {G : Type} [Group G] [Finite G] (h : Five G) (x y : G) :
    seq x y 6 = 1 := by
  obtain ⟨g,rfl,rfl,_,_,m⟩ := PC.Good.of_finite PC.step G h y x
  obtain ⟨a,b,c,d,e⟩ := products
  have one : PC.value g [1] = g 1 := by simp [PC.value]
  have s1 := m 2 1 (by decide)
  have s2 := m 3 1 (by decide)
  have s3 := m 4 1 (by decide)
  rw [a,PC.vcons] at s1
  rw [b,PC.vcons] at s2
  rw [c,PC.vcons] at s3
  have s4 : cm (g 6) (g 1) = PC.value g four := m 6 1 (by decide)
  have s5 : cm (PC.value g four) (g 1) = PC.value g five := by
    have he := congrArg (PC.value g) d
    rw [PC.vcons,PC.pcMul_ok h m,PC.pcMul_ok h m,one] at he
    unfold cm cj
    rw [mul_assoc (g 1)⁻¹,he]
    group
  have s6 : cm (PC.value g five) (g 1) = 1 := by
    have he := congrArg (PC.value g) e
    rw [PC.vcons,PC.pcMul_ok h m,one] at he
    unfold cm cj
    rw [mul_assoc (g 1)⁻¹,he]
    group
  have z : PC.value g [] = 1 := rfl
  simp only [z,mul_one] at s1 s2 s3
  simpa only [seq,s1,s2,s3,s4,s5] using s6

theorem six_mem_any {G : Type} [Group G] (h : Five G) (x y : G) :
    seq x y 6 ∈ K G := by
  apply mem_K_iff_normal.mpr
  intro H _ _
  let f := QuotientGroup.mk' H
  have hf := five_of_surjective h f (QuotientGroup.mk'_surjective H)
  have e := six_of_finite hf (f x) (f y)
  rw [← six_map_aux] at e
  exact (QuotientGroup.eq_one_iff _).mp e

-- Matching the marked-pair interface. The preceding result holds for every pair.
set_option linter.unusedVariables false in
theorem six_mem {G : Type} [Group G] {x y : G} (h : Five G)
    (gen : closure ({x,y} : Set G) = ⊤) :
    seq x y 6 ∈ K G := six_mem_any h x y

end Burnside.Engel

end Burnside5
