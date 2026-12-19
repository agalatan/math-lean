-- burnside-5/Burnside5/Core/ThreeTranslates.lean
import Burnside5.Core.FibonacciOrbit

namespace Burnside5
namespace Burnside.Fibonacci
namespace Orbit

/-! A small equational calculus for words in five cyclic translates.
Each overlap in the proof is a separate application of cancellation. -/
private inductive Letter where
  | a | b | c | d | e | A | B | C | D | E
open Letter
private def step : Letter → Letter
  | a => b | b => c | c => d | d => e | e => a
  | A => B | B => C | C => D | D => E | E => A
private def flipSign : Letter → Letter
  | a => A | b => B | c => C | d => D | e => E
  | A => a | B => b | C => c | D => d | E => e
private abbrev Word := List Letter
private def opp (w : Word) : Word := w.reverse.map flipSign
private def move (n : ℕ) (w : Word) : Word := w.map (step^[n])
private def orient (m i k : ℕ) (w : Word) : Word :=
  let v := move m (if i = 0 then w else opp w)
  v.drop k ++ v.take k

variable {G : Type*} [Group G] {t : G} {f : Letter → G}
private def val (f : Letter → G) (w : Word) : G := (w.map f).prod
private def good (f : Letter → G) (w : Word) := val f w = 1

private structure Rules (t : G) (f : Letter → G) : Prop where
  turn : ∀ s, f (step s) = cj (f s) t
  neg : ∀ s, f (flipSign s) = (f s)⁻¹

private theorem join (u v : Word) : val f (u ++ v) = val f u * val f v := by
  simp [val]

private theorem backwards (r : Rules t f) (w : Word) : val f (opp w) = (val f w)⁻¹ := by
  induction w with
  | nil => simp [opp,val]
  | cons s w ih =>
    rw [show opp (s::w) = opp w ++ [flipSign s] by simp [opp],join,ih]
    simp [val,r.neg]

private theorem advance (r : Rules t f) (w : Word) (n : ℕ) :
    val f (move n w) = cj (val f w) (t^n) := by
  have act (s : Letter) : f (step^[n] s) = cj (f s) (t^n) := by
    induction n with
    | zero => simp [cj]
    | succ n ih =>
      rw [Function.iterate_succ_apply',r.turn,ih,pow_succ]
      unfold cj
      group
  induction w with
  | nil => simp [move,val,cj]
  | cons s w ih =>
    change f (step^[n] s) * val f (move n w) = cj (f s * val f w) (t^n)
    rw [act,ih]
    unfold cj
    group

private theorem turn (r : Rules t f) (m i k : ℕ) {w : Word} (h : good f w) :
    good f (orient m i k w) := by
  let v := move m (if i = 0 then w else opp w)
  have g : val f v = 1 := by
    unfold v
    rw [advance r]
    unfold good at h
    split <;> simp [h,backwards r,cj]
  have z : val f (v.take k) * val f (v.drop k) = 1 := by rw [← join,List.take_append_drop,g]
  change val f (v.drop k ++ v.take k) = 1
  rw [join,eq_inv_of_mul_eq_one_left z,mul_inv_cancel]

private theorem paste (r : Rules t f) (k : ℕ) {u v : Word} (h : good f u) (g : good f v)
    (same : u.take k = v.take k) : good f (u.drop k ++ opp (v.drop k)) := by
  have split (p : Word) (hp : good f p) : val f (p.take k) * val f (p.drop k) = 1 := by
    rw [← join,List.take_append_drop]
    exact hp
  have e := split u h
  rw [same] at e
  have m := mul_left_cancel (e.trans (split v g).symm)
  unfold good
  rw [join,backwards r,m,mul_inv_cancel]

private theorem orbitNorm (r : Rules t f) (h : Five G) (w : Word) (k : ℕ) :
    good f (w ++ move k w ++ move (k*2) w ++ move (k*3) w ++ move (k*4) w) := by
  unfold good
  simp only [join,advance r,pow_mul]
  calc
    _ = (val f w * (t^k)⁻¹)^5 * (t^k)^5 := by
      unfold cj
      generalize val f w = z
      generalize t^k = v
      simp only [pow_succ,pow_zero,one_mul]
      group
    _ = 1 := by rw [h,h,one_mul]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem diagonal (r : Rules t f) (h : Five G)
    (u : good f [A,B,c,a,C,b]) (v : good f [A,A,B,c,a,a,C,b]) :
    good f [C,A,c,a] := by
  have p0 : good f [C,D,e,c,E,d] :=
    turn r 2 0 0 u
  have p1 : good f [C,E,B,D,A] :=
    orbitNorm r h [C] 2
  have p2 : good f [C,A,C,E,D,c,B] :=
    turn r 1 1 6 (paste r 2 (turn r 3 1 2 p0) (turn r 0 0 4 p1) rfl)
  have p3 : good f [C,D,E,A,B] :=
    orbitNorm r h [C] 1
  have p4 : good f [C,D,E,A,e,c,a,d] :=
    turn r 1 0 0 (paste r 1 (turn r 0 0 3 p3) (turn r 0 0 4 p1) rfl)
  have p5 : good f [C,B,C,E,B,c,b,D,A] :=
    turn r 4 0 2 (paste r 3 (turn r 4 0 5 p2) (turn r 3 0 7 p4) rfl)
  have p6 : good f [C,C,C,C,C] :=
    orbitNorm r h [C] 0
  have p7 : good f [C,C,C,C,b,a,e,d] :=
    turn r 2 1 0 (paste r 1 (turn r 0 0 3 p3) (turn r 3 0 0 p6) rfl)
  have p8 : good f [C,C,C,a,C,b,e,d] :=
    turn r 0 1 5 (paste r 3 (turn r 0 1 2 p7) (turn r 3 0 0 p0) rfl)
  have p9 : good f [C,A,A,A,d,A,B,c,b,D,A] :=
    turn r 1 0 5 (paste r 3 (turn r 4 0 1 p5) (turn r 2 1 0 p8) rfl)
  have p10 : good f [C,D,A,B,C,D,c,E,d] :=
    turn r 4 1 7 (paste r 1 (turn r 1 1 3 p0) (turn r 0 0 3 p3) rfl)
  have p11 : good f [C,b,D,c,E,d,A,e,B,a] :=
    orbitNorm r h [C,b] 1
  have p12 : good f [C,D,c,b,E,d,A,e,B,a] :=
    turn r 2 0 9 (paste r 3 (turn r 2 1 0 p0) (turn r 0 1 0 p11) rfl)
  have p13 : good f [C,B,c,E,A,b,a,C,D,A,B] :=
    turn r 3 1 10 (paste r 4 (turn r 2 1 0 p10) (turn r 0 1 0 p12) rfl)
  have p14 : good f [C,A,A,A,c,d,c,b,e,A] :=
    turn r 3 0 1 (paste r 6 (turn r 2 0 4 p9) (turn r 3 0 2 p13) rfl)
  have p15 : good f [C,A,C,A,C,A,C,A,C,A] :=
    orbitNorm r h [C,A] 0
  have p16 : good f [C,A,C,A,C,A,C,d,b,e,A] :=
    turn r 0 0 1 (paste r 2 (turn r 0 0 1 p15) (turn r 0 0 4 p1) rfl)
  have p17 : good f [C,A,C,A,C,d,C,D,C,a,a] :=
    turn r 0 0 5 (paste r 5 (turn r 0 1 8 p14) (turn r 0 1 9 p16) rfl)
  have p18 : good f [C,C,D,c,a,d,c,A] :=
    turn r 0 0 7 (paste r 3 (turn r 3 0 7 p4) (turn r 3 0 5 p0) rfl)
  have p19 : good f [C,C,D,E,B,c,A] :=
    turn r 0 1 6 (paste r 2 (turn r 3 0 0 p0) (turn r 0 0 3 p3) rfl)
  have p20 : good f [C,B,D,D,E,d,c,A,C] :=
    turn r 3 1 3 (paste r 3 (turn r 3 1 1 p18) (turn r 2 0 2 p19) rfl)
  have p21 : good f [C,C,D,D,E,E,A,A,B,B] :=
    orbitNorm r h [C,C] 1
  have p22 : good f [C,C,D,D,E,E,A,e,d,c,B] :=
    turn r 0 0 1 (paste r 2 (turn r 0 0 7 p21) (turn r 0 0 3 p3) rfl)
  have p23 : good f [C,B,C,C,D,D,E,d,c,c,A] :=
    turn r 1 0 10 (paste r 3 (turn r 3 0 9 p22) (turn r 2 0 5 p0) rfl)
  have p24 : good f [C,A,C,C,B,c,c,b,c,a] :=
    turn r 3 0 9 (paste r 5 (turn r 2 0 2 p20) (turn r 2 0 4 p23) rfl)
  have p25 : good f [C,C,D,e,c,c,E,d] :=
    turn r 2 0 0 v
  have p26 : good f [C,C,D,E,a,B,c,A,A] :=
    turn r 0 1 8 (paste r 2 (turn r 3 0 1 p25) (turn r 0 0 3 p3) rfl)
  have p27 : good f [C,b,A,e,D,c,B,a,E,d] :=
    orbitNorm r h [C,b] 3
  have p28 : good f [C,E,a,d,B,c,D,e,A,b] :=
    turn r 0 0 9 (paste r 3 (turn r 1 0 4 p0) (turn r 0 0 2 p27) rfl)
  have p29 : good f [C,C,D,D,c,E,B,a,d,A,A] :=
    turn r 4 0 2 (paste r 4 (turn r 1 0 3 p26) (turn r 2 0 6 p28) rfl)
  have p30 : good f [C,C,C,C,D,e,C,E,d] :=
    turn r 2 1 0 (paste r 1 (turn r 3 0 0 p0) (turn r 3 0 0 p6) rfl)
  have p31 : good f [C,C,E,a,D,a,a,B,c,a] :=
    turn r 0 0 9 (paste r 3 (turn r 3 0 0 p19) (turn r 3 0 2 p30) rfl)
  have p32 : good f [C,B,C,C,b,D,A,d,C,C,a] :=
    turn r 4 0 10 (paste r 5 (turn r 0 0 7 p29) (turn r 3 0 8 p31) rfl)
  have p33 : good f [C,A,C,C,D,A,d,C,C,a,a] :=
    turn r 2 1 7 (paste r 5 (turn r 3 1 1 p24) (turn r 3 0 0 p32) rfl)
  have p34 : good f [C,D,A,d,C,d,c,D,c,a] :=
    turn r 2 1 0 (paste r 6 (turn r 3 0 8 p17) (turn r 3 0 8 p33) rfl)
  have p35 : good f [C,D,A,C,E,A,B,c,a] :=
    turn r 1 1 8 (paste r 1 (turn r 2 1 0 p0) (turn r 0 0 4 p1) rfl)
  have p36 : good f [C,B,D,E,A,c,B,C,b] :=
    turn r 4 1 8 (paste r 5 (turn r 0 0 8 p34) (turn r 0 0 7 p35) rfl)
  have p37 : good f [C,C,C,a,C,D,e,d,d,b] :=
    turn r 3 0 5 (paste r 3 (turn r 3 1 1 p18) (turn r 2 1 0 p8) rfl)
  have p38 : good f [C,B,C,b,a,D,c,E,A,A,B] :=
    turn r 4 1 3 (paste r 3 (turn r 0 1 0 p12) (turn r 4 0 4 p19) rfl)
  have p39 : good f [C,C,C,e,B,C,C,D,E,d,b] :=
    turn r 3 1 8 (paste r 5 (turn r 2 1 2 p37) (turn r 4 0 1 p38) rfl)
  have p40 : good f [C,C,D,D,c,E,A,C,d,c,B] :=
    turn r 4 1 3 (paste r 4 (turn r 3 0 0 p18) (turn r 1 0 4 p22) rfl)
  have p41 : good f [C,C,d,E,A,e,c,D,c,a] :=
    turn r 4 1 3 (paste r 6 (turn r 3 0 0 p40) (turn r 3 0 0 p29) rfl)
  have p42 : good f [C,C,C,b,b,E,B,C,C,e,B] :=
    turn r 3 0 4 (paste r 5 (turn r 2 0 7 p39) (turn r 1 0 3 p41) rfl)
  have p43 : good f [C,B,D,c,b,C,E,B,c,A,C] :=
    turn r 3 0 5 (paste r 1 (turn r 2 0 2 p19) (turn r 1 0 4 p0) rfl)
  have p44 : good f [C,C,D,E,A,e,c,a,E,A,B] :=
    turn r 3 1 3 (paste r 1 (turn r 2 1 0 p4) (turn r 0 0 3 p3) rfl)
  have p45 : good f [C,B,D,D,C,E,E,A,A,B] :=
    turn r 3 1 4 (paste r 6 (turn r 3 1 2 p43) (turn r 0 0 4 p44) rfl)
  have p46 : good f [C,C,C,b,b,a,a,e,e,d,d] :=
    turn r 2 1 0 (paste r 2 (turn r 0 0 6 p21) (turn r 3 0 0 p6) rfl)
  have p47 : good f [C,B,C,C,C,b,b,a,B,A,C] :=
    turn r 3 0 3 (paste r 5 (turn r 1 0 5 p45) (turn r 2 1 0 p46) rfl)
  have p48 : good f [C,B,D,D,A,d,d,c,a,b] :=
    turn r 2 0 6 (paste r 6 (turn r 4 1 6 p42) (turn r 4 1 4 p47) rfl)
  have p49 : good f [C,D,A,b,E,a,e,d,c,B] :=
    turn r 1 0 1 (paste r 1 (turn r 3 0 0 p19) (turn r 0 0 3 p3) rfl)
  have p50 : good f [C,C,E,E,B,B,D,D,A,A] :=
    orbitNorm r h [C,C] 2
  have p51 : good f [C,C,E,E,B,B,D,b,e,c,A] :=
    turn r 3 0 1 (paste r 2 (turn r 0 0 9 p50) (turn r 0 0 4 p1) rfl)
  have p52 : good f [C,A,C,e,c,c,a,a,d,c,b] :=
    turn r 3 1 2 (paste r 3 (turn r 3 0 9 p51) (turn r 1 1 1 p0) rfl)
  have p53 : good f [C,B,D,D,A,d,b,E,A,B,a] :=
    turn r 3 1 10 (paste r 5 (turn r 3 0 8 p49) (turn r 3 1 10 p52) rfl)
  have p54 : good f [C,B,D,E,c,A,B,C,b] :=
    turn r 2 1 5 (paste r 6 (turn r 4 0 0 p48) (turn r 4 0 0 p53) rfl)
  have p55 : good f [C,A,c,a] :=
    turn r 1 0 3 (paste r 7 (turn r 4 0 6 p36) (turn r 4 0 6 p54) rfl)
  exact p55

private def values (x y : G) : Letter → G
  | a => x
  | b => cj x y
  | c => cj x (y^2)
  | d => cj x (y^3)
  | e => cj x (y^4)
  | A => x⁻¹
  | B => (cj x y)⁻¹
  | C => (cj x (y^2))⁻¹
  | D => (cj x (y^3))⁻¹
  | E => (cj x (y^4))⁻¹

private theorem rules (h : Five G) (x y : G) : Rules y (values x y) := by
  have act (j : ℕ) : cj (cj x (y^j)) y = cj x (y^(j+1)) := by
    rw [pow_succ]
    unfold cj
    group
  have inv (z : G) : cj z⁻¹ y = (cj z y)⁻¹ := by unfold cj; group
  have l : cj (cj x y) y = cj x (y^2) := by simpa only [pow_one] using act 1
  have m : cj (cj x (y^4)) y = x := by rw [act,h]; simp [cj]
  constructor
  · intro s
    cases s <;> simp only [values,step,inv,l,act 2,act 3,m]
  · intro s
    cases s <;> simp only [values,flipSign,inv_inv]

/-- Equality of the actions of two successive translates on the preceding one. -/
theorem consecutive_edge (h : Five G) (x y : G)
    (H : Commute x ((cj x y)⁻¹ * cj x (y^2))) : Commute x (cj x (y^2)) := by
  have p := Triangle.cm_one_iff.mpr H.inv_right
  have q := Triangle.cm_one_iff.mpr (H.pow_left 2).inv_right
  have U : good (values x y) [A,B,c,a,C,b] := by
    simp only [good,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,values]
    simpa only [cm,cj,inv_inv,mul_inv_rev,mul_assoc] using p
  have V : good (values x y) [A,A,B,c,a,a,C,b] := by
    simp only [good,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,values]
    simpa only [cm,cj,pow_two,inv_inv,mul_inv_rev,mul_assoc] using q
  have W := diagonal (rules h x y) h U V
  simp only [good,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,values] at W
  apply Commute.symm
  apply Triangle.cm_one_iff.mp
  simpa only [cm,cj,mul_assoc] using W

end Orbit
end Burnside.Fibonacci
end Burnside5
