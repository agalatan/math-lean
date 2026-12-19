-- burnside-5/Burnside5/Core/SecondLift.lean
import Burnside5.Core.Weighted

namespace Burnside5.Burnside.SecondLift
open Subgroup PC

private def k : W :=
  [6,11,11,16,16,19,19,19,24,24,24,24,25,25,25,26,26,26,
   29,29,30,31,31,31,31,32,32,32,32,33,33,33,34,34,34]

private def d : W :=
  [11,11,16,16,23,23,24,24,24,25,25,26,26,26,29,29,29,29,
   30,30,30,31,31,31,31,32,32,32,32,33,33,33,34,34,34,34]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem products :
    entry 2 1 = [3] ∧ entry 3 1 = [4] ∧ entry 4 1 = [6] ∧
    pcMul k [1] = [1,6] ∧ pcMul k [4] = 4 :: 6 :: d ∧
    pcMul d [1] = 1 :: d ∧ pcMul (pcMul d [3,4]) (entry 6 1) = [3,4] := by
  decide +kernel

variable {G : Type*} [Group G]

/-- A normalized product of two translates of y. -/
def word (x y : G) : G :=
  let e := Engel.seq x y 2
  y⁻¹ * (cj y e)^2 * (cj y (e^2))⁻¹

theorem formula (x y : G) :
    word x y = cm (Engel.seq x y 3) (y⁻¹ * Engel.seq x y 2) := by
  let e := Engel.seq x y 2
  change y⁻¹ * (cj y e)^2 * (cj y (e^2))⁻¹ = cm (cm e y) (y⁻¹ * e)
  unfold cm cj
  simp only [pow_two]
  group
  simp [pow_two,mul_assoc]

theorem finite_mark (h : Five G) {g : ℕ → G}
    (m : Matches g entry) :
    word (g 2) (g 1) = value g d ∧ Commute (g 1) (value g d) ∧
    cj (value g d) (Engel.seq (g 2) (g 1) 1 * Engel.seq (g 2) (g 1) 2) *
      Engel.seq (g 2) (g 1) 4 = 1 := by
  obtain ⟨r3,r4,r6,r,s,t,u⟩ := products
  have item (i j : ℕ) (hi : 1 < i) (e : entry i 1 = [j]) :
      cm (g i) (g 1) = g j := by
    have u := m i 1 hi
    rw [e,vcons,show value g [] = 1 from rfl,mul_one] at u
    exact u
  have a := congrArg (value g) r
  have b := congrArg (value g) s
  have c := congrArg (value g) t
  rw [pcMul_ok h m,vcons,vcons,vcons,show value g [] = 1 from rfl,mul_one,mul_one] at a
  rw [pcMul_ok h m,vcons,vcons,vcons,show value g [] = 1 from rfl,mul_one] at b
  rw [pcMul_ok h m,vcons,vcons,show value g [] = 1 from rfl,mul_one] at c
  have l := congrArg (value g) u
  rw [pcMul_ok h m,pcMul_ok h m,← m 6 1 (by decide),vcons,vcons,
    show value g [] = 1 from rfl,mul_one] at l
  refine ⟨?_,c.symm,?_⟩
  case refine_2 =>
    simp only [Engel.seq,item 2 3 (by decide) r3,item 3 4 (by decide) r4,
      item 4 6 (by decide) r6,cj]
    rw [mul_assoc (g 3 * g 4)⁻¹, mul_assoc (g 3 * g 4)⁻¹,l,inv_mul_cancel]
  rw [formula,Engel.seq,Engel.seq,Engel.seq,Engel.seq,item 2 3 (by decide) r3,
    item 3 4 (by decide) r4,item 4 6 (by decide) r6]
  have z : g 1 * g 6 * (g 1)⁻¹ = value g k := by rw [← a]; group
  unfold cm cj
  calc
    _ = (g 6)⁻¹ * ((g 4)⁻¹ * ((g 1 * g 6 * (g 1)⁻¹) * g 4)) := by group
    _ = _ := by rw [z,b]; group

theorem fixed_iff (h : Five G) (x y : G) :
    Commute y (word x y) ↔
      let e := Engel.seq x y 2
      Commute y ((cj y e)^2 * (cj y (e^2))^4) := by
  have p (a : G) : a^4 = a⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h _)
  simp only [word,p]
  constructor
  · intro H
    simpa only [← mul_assoc,mul_inv_cancel_left,mul_inv_cancel,one_mul] using
      (Commute.refl y).mul_right H
  · intro H
    simpa only [mul_assoc] using (Commute.refl y).inv_right.mul_right H

theorem conjugate {D : Type} [Group D] [Finite D] (h : Five D) (x y : D) :
    cj (word x y) (Engel.seq x y 1 * Engel.seq x y 2) * Engel.seq x y 4 = 1 := by
  obtain ⟨g,rfl,rfl,_,_,m⟩ := PC.Good.of_finite PC.step D h y x
  obtain ⟨r,_,e⟩ := finite_mark h m
  rwa [r]

theorem test {D : Type} [Group D] (h : Five D) (x y : D) :
    Finite (closure ({x,y} : Set D)) ↔ Commute y (word x y) := by
  constructor
  · intro f
    let L := closure ({x,y} : Set D)
    let a : L := ⟨x,subset_closure (by simp)⟩
    let b : L := ⟨y,subset_closure (by simp)⟩
    have hL : Five L := fun w => Subtype.ext (h w.val)
    have aux (u v : L) : Commute v (word u v) := by
      obtain ⟨g,rfl,rfl,_,_,m⟩ := PC.Good.of_finite PC.step L hL v u
      obtain ⟨r,c,_⟩ := finite_mark hL m
      rwa [r]
    exact congrArg Subtype.val (aux a b)
  · intro u
    have f := Fibonacci.two_powers h y (Engel.seq x y 2) 2 4 (by decide)
      ((fixed_iff h x y).mp u)
    rw [Set.pair_comm] at f
    exact (Engel.iterate h x y 2).mp f

end Burnside5.Burnside.SecondLift
