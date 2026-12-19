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
  have p0 : good f [C,D,e,c,E,d] := turn r 2 0 0 u
  have p1 : good f [C,E,B,D,A] := orbitNorm r h [C] 2
  have p2 : good f [C,A,C,E,D,c,B] := turn r 1 1 6 (paste r 2 (turn r 3 1 2 p0) (turn r 0 0 4 p1) rfl)
  have p3 : good f [C,D,E,A,B] := orbitNorm r h [C] 1
  have p4 : good f [C,D,E,A,e,c,a,d] := turn r 1 0 0 (paste r 1 (turn r 0 0 3 p3) (turn r 0 0 4 p1) rfl)
  have p5 : good f [C,B,C,E,B,c,b,D,A] := turn r 4 0 2 (paste r 3 (turn r 4 0 5 p2) (turn r 3 0 7 p4) rfl)
  have p6 : good f [C,C,C,C,C] := orbitNorm r h [C] 0
  have p7 : good f [C,C,C,C,b,a,e,d] := turn r 2 1 0 (paste r 1 (turn r 0 0 3 p3) (turn r 3 0 0 p6) rfl)
  have p8 : good f [C,C,C,a,C,b,e,d] := turn r 0 1 5 (paste r 3 (turn r 0 1 2 p7) (turn r 3 0 0 p0) rfl)
  have p9 : good f [C,A,A,A,d,A,B,c,b,D,A] := turn r 1 0 5 (paste r 3 (turn r 4 0 1 p5) (turn r 2 1 0 p8) rfl)
  have p10 : good f [C,D,A,B,C,D,c,E,d] := turn r 4 1 7 (paste r 1 (turn r 1 1 3 p0) (turn r 0 0 3 p3) rfl)
  have p11 : good f [C,b,D,c,E,d,A,e,B,a] := orbitNorm r h [C,b] 1
  have p12 : good f [C,D,c,b,E,d,A,e,B,a] := turn r 2 0 9 (paste r 3 (turn r 2 1 0 p0) (turn r 0 1 0 p11) rfl)
  have p13 : good f [C,B,c,E,A,b,a,C,D,A,B] := turn r 3 1 10 (paste r 4 (turn r 2 1 0 p10) (turn r 0 1 0 p12) rfl)
  have p14 : good f [C,A,A,A,c,d,c,b,e,A] := turn r 3 0 1 (paste r 6 (turn r 2 0 4 p9) (turn r 3 0 2 p13) rfl)
  have p15 : good f [C,A,C,A,C,A,C,A,C,A] := orbitNorm r h [C,A] 0
  have p16 : good f [C,A,C,A,C,A,C,d,b,e,A] := turn r 0 0 1 (paste r 2 (turn r 0 0 1 p15) (turn r 0 0 4 p1) rfl)
  have p17 : good f [C,A,C,A,C,d,C,D,C,a,a] := turn r 0 0 5 (paste r 5 (turn r 0 1 8 p14) (turn r 0 1 9 p16) rfl)
  have p18 : good f [C,C,D,c,a,d,c,A] := turn r 0 0 7 (paste r 3 (turn r 3 0 7 p4) (turn r 3 0 5 p0) rfl)
  have p19 : good f [C,C,D,E,B,c,A] := turn r 0 1 6 (paste r 2 (turn r 3 0 0 p0) (turn r 0 0 3 p3) rfl)
  have p20 : good f [C,B,D,D,E,d,c,A,C] := turn r 3 1 3 (paste r 3 (turn r 3 1 1 p18) (turn r 2 0 2 p19) rfl)
  have p21 : good f [C,C,D,D,E,E,A,A,B,B] := orbitNorm r h [C,C] 1
  have p22 : good f [C,C,D,D,E,E,A,e,d,c,B] := turn r 0 0 1 (paste r 2 (turn r 0 0 7 p21) (turn r 0 0 3 p3) rfl)
  have p23 : good f [C,B,C,C,D,D,E,d,c,c,A] := turn r 1 0 10 (paste r 3 (turn r 3 0 9 p22) (turn r 2 0 5 p0) rfl)
  have p24 : good f [C,A,C,C,B,c,c,b,c,a] := turn r 3 0 9 (paste r 5 (turn r 2 0 2 p20) (turn r 2 0 4 p23) rfl)
  have p25 : good f [C,C,D,e,c,c,E,d] := turn r 2 0 0 v
  have p26 : good f [C,C,D,E,a,B,c,A,A] := turn r 0 1 8 (paste r 2 (turn r 3 0 1 p25) (turn r 0 0 3 p3) rfl)
  have p27 : good f [C,b,A,e,D,c,B,a,E,d] := orbitNorm r h [C,b] 3
  have p28 : good f [C,E,a,d,B,c,D,e,A,b] := turn r 0 0 9 (paste r 3 (turn r 1 0 4 p0) (turn r 0 0 2 p27) rfl)
  have p29 : good f [C,C,D,D,c,E,B,a,d,A,A] := turn r 4 0 2 (paste r 4 (turn r 1 0 3 p26) (turn r 2 0 6 p28) rfl)
  have p30 : good f [C,C,C,C,D,e,C,E,d] := turn r 2 1 0 (paste r 1 (turn r 3 0 0 p0) (turn r 3 0 0 p6) rfl)
  have p31 : good f [C,C,E,a,D,a,a,B,c,a] := turn r 0 0 9 (paste r 3 (turn r 3 0 0 p19) (turn r 3 0 2 p30) rfl)
  have p32 : good f [C,B,C,C,b,D,A,d,C,C,a] := turn r 4 0 10 (paste r 5 (turn r 0 0 7 p29) (turn r 3 0 8 p31) rfl)
  have p33 : good f [C,A,C,C,D,A,d,C,C,a,a] := turn r 2 1 7 (paste r 5 (turn r 3 1 1 p24) (turn r 3 0 0 p32) rfl)
  have p34 : good f [C,D,A,d,C,d,c,D,c,a] := turn r 2 1 0 (paste r 6 (turn r 3 0 8 p17) (turn r 3 0 8 p33) rfl)
  have p35 : good f [C,D,A,C,E,A,B,c,a] := turn r 1 1 8 (paste r 1 (turn r 2 1 0 p0) (turn r 0 0 4 p1) rfl)
  have p36 : good f [C,B,D,E,A,c,B,C,b] := turn r 4 1 8 (paste r 5 (turn r 0 0 8 p34) (turn r 0 0 7 p35) rfl)
  have p37 : good f [C,C,C,a,C,D,e,d,d,b] := turn r 3 0 5 (paste r 3 (turn r 3 1 1 p18) (turn r 2 1 0 p8) rfl)
  have p38 : good f [C,B,C,b,a,D,c,E,A,A,B] := turn r 4 1 3 (paste r 3 (turn r 0 1 0 p12) (turn r 4 0 4 p19) rfl)
  have p39 : good f [C,C,C,e,B,C,C,D,E,d,b] := turn r 3 1 8 (paste r 5 (turn r 2 1 2 p37) (turn r 4 0 1 p38) rfl)
  have p40 : good f [C,C,D,D,c,E,A,C,d,c,B] := turn r 4 1 3 (paste r 4 (turn r 3 0 0 p18) (turn r 1 0 4 p22) rfl)
  have p41 : good f [C,C,d,E,A,e,c,D,c,a] := turn r 4 1 3 (paste r 6 (turn r 3 0 0 p40) (turn r 3 0 0 p29) rfl)
  have p42 : good f [C,C,C,b,b,E,B,C,C,e,B] := turn r 3 0 4 (paste r 5 (turn r 2 0 7 p39) (turn r 1 0 3 p41) rfl)
  have p43 : good f [C,B,D,c,b,C,E,B,c,A,C] := turn r 3 0 5 (paste r 1 (turn r 2 0 2 p19) (turn r 1 0 4 p0) rfl)
  have p44 : good f [C,C,D,E,A,e,c,a,E,A,B] := turn r 3 1 3 (paste r 1 (turn r 2 1 0 p4) (turn r 0 0 3 p3) rfl)
  have p45 : good f [C,B,D,D,C,E,E,A,A,B] := turn r 3 1 4 (paste r 6 (turn r 3 1 2 p43) (turn r 0 0 4 p44) rfl)
  have p46 : good f [C,C,C,b,b,a,a,e,e,d,d] := turn r 2 1 0 (paste r 2 (turn r 0 0 6 p21) (turn r 3 0 0 p6) rfl)
  have p47 : good f [C,B,C,C,C,b,b,a,B,A,C] := turn r 3 0 3 (paste r 5 (turn r 1 0 5 p45) (turn r 2 1 0 p46) rfl)
  have p48 : good f [C,B,D,D,A,d,d,c,a,b] := turn r 2 0 6 (paste r 6 (turn r 4 1 6 p42) (turn r 4 1 4 p47) rfl)
  have p49 : good f [C,D,A,b,E,a,e,d,c,B] := turn r 1 0 1 (paste r 1 (turn r 3 0 0 p19) (turn r 0 0 3 p3) rfl)
  have p50 : good f [C,C,E,E,B,B,D,D,A,A] := orbitNorm r h [C,C] 2
  have p51 : good f [C,C,E,E,B,B,D,b,e,c,A] := turn r 3 0 1 (paste r 2 (turn r 0 0 9 p50) (turn r 0 0 4 p1) rfl)
  have p52 : good f [C,A,C,e,c,c,a,a,d,c,b] := turn r 3 1 2 (paste r 3 (turn r 3 0 9 p51) (turn r 1 1 1 p0) rfl)
  have p53 : good f [C,B,D,D,A,d,b,E,A,B,a] := turn r 3 1 10 (paste r 5 (turn r 3 0 8 p49) (turn r 3 1 10 p52) rfl)
  have p54 : good f [C,B,D,E,c,A,B,C,b] := turn r 2 1 5 (paste r 6 (turn r 4 0 0 p48) (turn r 4 0 0 p53) rfl)
  have p55 : good f [C,A,c,a] := turn r 1 0 3 (paste r 7 (turn r 4 0 6 p36) (turn r 4 0 6 p54) rfl)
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


-- Check each output by definitional equality of words before evaluation.
private theorem asWord (v : Word) {u : Word} (h : good f u) (same : v = u) :
    good f v := same.symm ▸ h

-- The seven numbers are the overlap length and the two triples of
-- shift, inversion flag and rotation. No reflection of indices is used.
private theorem glue (r : Rules t f) (w : Word) (k m i j n l p : ℕ)
    {u v : Word} (x : good f u) (y : good f v)
    (same : (orient m i j u).take k = (orient n l p v).take k)
    (out : w = (orient m i j u).drop k ++ opp ((orient n l p v).drop k)) :
    good f w := asWord w (paste r k (turn r m i j x) (turn r n l p y) same) out

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem overlap_bbe (r : Rules t f) (h : Five G)
    (u : good f [A,b,b,e,a,E,B,B]) (v : good f [A,A,b,b,e,a,a,E,B,B]) :
    good f [A,b,a,B] := by
  have n0 := asWord [B,B,A,C,C,B,D,D,C,E,E,D,A,A,E] (orbitNorm r h [B,B,A] 1) rfl
  have n1 := glue r [c,c,a,b,b,b,e,a,a,d,e,e,c,d,d] 4 1 0 5 0 0 2 u n0 rfl rfl
  have n2 := glue r [e,a,a,d,e,e,c,d,d,c,c,a,B,B] 3 0 0 3 0 0 0 n1 (orbitNorm r h [b] 0) rfl rfl
  have n3 := asWord [a,b,c,d,e] (orbitNorm r h [a] 1) rfl
  have n4 := glue r [A,C,C,B,c,c,E,D,C] 2 1 0 3 0 0 0 u n3 rfl rfl
  have n5 := glue r [d,d,C,E,E,A,A,E,B,B,c,d,e,C,C] 4 2 1 10 0 0 0 n2 n4 rfl rfl
  have n6 := asWord [a,a,b,b,c,c,d,d,e,e] (orbitNorm r h [a,a] 1) rfl
  have n7 := glue r [e,A,A,E,B,B,E,E,D,D,C,C] 4 0 1 8 0 0 0 v n6 rfl rfl
  have n8 := glue r [c,d,e,C,C,d,d,C,E,E,E,c,c,d,d,e,e] 5 0 0 5 0 0 1 n5 n7 rfl rfl
  have n9 := glue r [c,c,d,d,e,e,c,d,e,C,C,d,d,C,e,e] 3 0 0 8 0 0 0 n8 (orbitNorm r h [E] 0) rfl rfl
  have n10 := asWord [A,B,C,D,E] (orbitNorm r h [A] 1) rfl
  have n11 := glue r [C,C,B,B,c,c,a,b,b,e,d,c,b] 1 1 0 7 0 0 0 v n10 rfl rfl
  have n12 := glue r [D,A,A,E,E,B,B,A,C,C,B,D,D,C,E] 4 4 0 1 0 1 1 u n0 rfl rfl
  have n13 := glue r [b,a,e,A,A,E,E,E,B,A,C,C,B,B,D,D] 6 3 0 4 2 1 2 n11 n12 rfl rfl
  have n14 := glue r [B,A,C,C,B,B,D,D,b,a,e,A,A,e,e] 3 0 0 5 0 0 0 n13 (orbitNorm r h [E] 0) rfl rfl
  have n15 := glue r [b,b,e,e,a,a,b,b,e,C,C,B,B,D,D,b,a] 7 2 0 7 0 1 13 n9 n14 rfl rfl
  have n16 := asWord [A,A,C,C,E,E,B,B,D,D] (orbitNorm r h [A,A] 2) rfl
  have n17 := glue r [C,C,E,E,B,B,D,D,b,b,c,c,d,d,e,e] 2 0 0 0 0 1 8 n16 n6 rfl rfl
  have n18 := asWord [a,a,c,c,e,e,b,b,d,d] (orbitNorm r h [a,a] 2) rfl
  have n19 := glue r [C,C,B,B,A,A,E,E,b,b,e,e,c,c,D,D,B,B,E,E,C,C] 2 3 1 14 0 0 0 n17 n18 rfl rfl
  have n20 := glue r [B,B,A,A,E,E,b,b,e,e,c,c,D,D,B,B,E,E,c] 4 0 0 20 0 0 0
    n19 (orbitNorm r h [C] 0) rfl rfl
  have n21 := glue r [E,E,D,D,C,C,e,e,c,c,a,a,d,d,d,e,D,A,A,E] 2 1 1 0 4 1 5 n17 u rfl rfl
  have n22 := glue r [e,D,A,A,E,E,E,D,D,C,C,e,e,c,c,a,a,D,D] 3 0 0 12 0 0 0
    n21 (orbitNorm r h [d] 0) rfl rfl
  have n23 := glue r [D,D,C,C,e,e,c,c,a,a,D,D,e,D,A,A,e,e] 3 0 0 4 0 0 0
    n22 (orbitNorm r h [E] 0) rfl rfl
  have n24 := glue r [D,D,B,B,E,E,c,B,B,B,B,c,c,a,B,a,a] 10 0 0 2 2 0 0 n20 n23 rfl rfl
  have n25 := glue r [c,c,a,B,a,a,D,D,B,B,E,E,c,b] 4 0 0 7 0 0 0 n24 (orbitNorm r h [B] 0) rfl rfl
  have n26 := glue r [b,c,c,d,d,b,E,E,D,D,c,c,e,e,B,B,c] 7 2 0 13 1 0 10 n15 n25 rfl rfl
  have n27 := glue r [D,A,A,E,E,E,B,B,A,C,C,B,D,D,C] 5 4 0 2 0 1 1 v n0 rfl rfl
  have n28 := glue r [B,B,A,C,C,B,D,D,C,D,A,A,e,e] 3 0 0 3 0 0 0 n27 (orbitNorm r h [E] 0) rfl rfl
  have n29 := glue r [a,a,d,e,D,b,b,c,c,d,d,e] 3 4 0 6 0 1 8 u n6 rfl rfl
  have n30 := glue r [B,D,D,c,c,E,E,D,A,E,c,c,d,d,e,e] 5 3 0 4 1 1 8 n28 n29 rfl rfl
  have n31 := glue r [e,e,b,b,D,D,e,d,e,e,e,e,B,B,A,C,B,e,e] 7 2 0 3 2 1 13 n26 n30 rfl rfl
  have n32 := glue r [B,B,A,C,B,e,e,e,e,b,b,D,D,e,d,E] 4 0 0 8 0 0 0
    n31 (orbitNorm r h [e] 0) rfl rfl
  have n33 := glue r [b,b,D,D,e,d,E,B,B,A,C,B,E] 4 0 0 5 0 0 0 n32 (orbitNorm r h [e] 0) rfl rfl
  have n34 := glue r [b,c,c,a,E,A,e,e,C,C,C,C,B,c,c,E] 3 1 1 0 0 1 8 n33 n4 rfl rfl
  have n35 := glue r [B,c,c,E,b,c,c,a,E,A,e,e,c] 4 0 0 8 0 0 0 n34 (orbitNorm r h [C] 0) rfl rfl
  have n36 := glue r [d,d,b,C,C,a,b,b,e,e,e,a,a,d] 5 1 0 4 4 0 2 n2 v rfl rfl
  have n37 := glue r [a,a,d,d,d,b,C,C,a,b,b,E,E] 3 0 0 8 0 0 0 n36 (orbitNorm r h [e] 0) rfl rfl
  have n38 := glue r [b,C,C,a,b,b,E,E,a,a,D,D] 3 0 0 2 0 0 0 n37 (orbitNorm r h [d] 0) rfl rfl
  have n39 := asWord [a,a,C,C,b,b,D,D,c,c,E,E,d,d,A,A,e,e,B,B] (orbitNorm r h [a,a,C,C] 1) rfl
  have n40 := glue r [C,e,e,D,b,b,E,E,a,a,D,D,e,e,C,C] 8 2 1 0 0 0 0 n38 n39 rfl rfl
  have n41 := glue r [e,e,D,b,b,E,E,a,a,D,D,e,e,c,c] 3 0 0 14 0 0 0
    n40 (orbitNorm r h [C] 0) rfl rfl
  have n42 := glue r [d,d,b,b,d,d,C,E,b,b,A] 8 4 0 3 4 0 4 n41 n38 rfl rfl
  have n43 := asWord [A,A,B,B,C,C,D,D,E,E] (orbitNorm r h [A,A] 1) rfl
  have n44 := glue r [E,B,B,a,a,b,b,e,e,e,d,d,c,c,b,b] 2 0 1 3 0 0 0 v n43 rfl rfl
  have n45 := glue r [d,d,c,c,b,b,E,B,B,a,a,b,b,E,E] 3 0 0 7 0 0 0 n44 (orbitNorm r h [e] 0) rfl rfl
  have n46 := glue r [d,d,c,c,b,b,E,B,B,E,E,D,D,a,a,d,d,b,b] 6 0 0 9 2 0 12 n45 n17 rfl rfl
  have n47 := glue r [E,B,d,d,C,C,C,a,a,b,b,d,d,b,D,D,E,E] 6 2 0 0 2 0 15 n42 n46 rfl rfl
  have n48 := glue r [a,a,b,b,d,d,b,D,D,E,E,E,B,d,d,c,c] 3 0 0 4 0 0 0
    n47 (orbitNorm r h [C] 0) rfl rfl
  have n49 := glue r [B,d,d,c,c,a,a,b,b,d,d,b,D,D,e,e] 3 0 0 9 0 0 0
    n48 (orbitNorm r h [E] 0) rfl rfl
  have n50 := glue r [e,a,a,d,E,D,e,e,d,d,c,c,b,b] 2 4 1 5 0 0 0 u n43 rfl rfl
  have n51 := glue r [c,D,C,d,d,c,c,b,b,e,e,a,a,d] 5 4 0 12 4 0 2 n50 v rfl rfl
  have n52 := glue r [a,a,d,A,A,b,b,D,B,B,a,b,A,B] 8 2 0 1 3 0 5 n49 n51 rfl rfl
  have n53 := glue r [B,c,c,E,b,c,c,E,a,a,c,A,A,e,e] 6 0 0 7 4 0 11 n35 n52 rfl rfl
  have n54 := glue r [a,a,d,e,e,d,d,b,C,C,b,b,e,a] 4 1 0 0 0 1 7 n2 u rfl rfl
  have n55 := glue r [d,e,e,d,d,b,C,C,b,b,e,A,A] 3 0 0 13 0 0 0 n54 (orbitNorm r h [a] 0) rfl rfl
  have n56 := asWord [b,b,A,c,c,B,d,d,C,e,e,D,a,a,E] (orbitNorm r h [b,b,A] 1) rfl
  have n57 := glue r [a,a,e,e,c,D,D,c,c,c,c,B,d,d,C,e,e,D,a,a] 4 1 0 10 1 1 0 n55 n56 rfl rfl
  have n58 := glue r [B,d,d,C,e,e,D,a,a,a,a,e,e,c,D,D,C] 4 0 0 7 0 0 0
    n57 (orbitNorm r h [c] 0) rfl rfl
  have n59 := glue r [e,e,c,D,D,C,B,d,d,C,e,e,D,A] 4 0 0 7 0 0 0 n58 (orbitNorm r h [a] 0) rfl rfl
  have n60 := glue r [B,D,c,c,a,B,B,a,D,D,e,e] 7 3 0 5 4 1 7 n59 n38 rfl rfl
  have n61 := glue r [D,D,a,B,B,A,C,C,d,E,E,D,A,A] 4 1 0 6 4 0 8 n7 v rfl rfl
  have n62 := glue r [D,D,c,A,A,b,b,D,B,B,A,C,C,A,A,c,D,D] 4 2 0 1 2 1 5 n60 n61 rfl rfl
  have n63 := glue r [c,A,A,b,b,D,B,B,A,C,C,A,A,c,d] 4 0 0 16 0 0 0
    n62 (orbitNorm r h [D] 0) rfl rfl
  have n64 := glue r [c,c,E,b,c,c,E,E,B,B,E,E,b,c] 8 0 0 8 4 1 7 n53 n63 rfl rfl
  have n65 := glue r [E,b,c,c,E,E,B,B,E,E,b,C,C] 3 0 0 13 0 0 0 n64 (orbitNorm r h [c] 0) rfl rfl
  have n66 := glue r [E,C,E,E,D,e,e,B,B,A,C,C,b,c,c] 1 2 0 7 1 0 5 n4 u rfl rfl
  have n67 := glue r [b,c,c,a,c,A,A,E,E,B,B,A,B,D,D] 7 3 1 3 3 1 9 n66 n28 rfl rfl
  have n68 := glue r [C,C,b,c,c,a,B,e,d,c,b] 1 1 1 4 0 0 0 u n10 rfl rfl
  have n69 := glue r [C,E,E,d,d,A,A,E,B,B,B,e,d,c,b,C,C] 4 4 0 5 0 1 5 n28 n68 rfl rfl
  have n70 := glue r [e,d,c,b,C,C,C,E,E,d,d,A,A,E,b,b] 3 0 0 8 0 0 0
    n69 (orbitNorm r h [B] 0) rfl rfl
  have n71 := glue r [E,E,d,d,A,A,E,b,b,e,d,c,b,c,c] 3 0 0 4 0 0 0 n70 (orbitNorm r h [C] 0) rfl rfl
  have n72 := glue r [a,c,A,A,E,E,B,B,e,d,e,e,B,B,a,a] 7 0 0 11 2 1 4 n67 n71 rfl rfl
  have n73 := glue r [c,A,A,E,E,B,B,e,d,e,e,B,B,A,A] 3 0 0 14 0 0 0
    n72 (orbitNorm r h [a] 0) rfl rfl
  have n74 := glue r [C,C,B,C,E,E,d,d,A,E,c,c,d,d,e,e] 5 4 0 1 1 1 8 n28 n29 rfl rfl
  have n75 := glue r [d,B,B,A,A,C,C,C,C,b,b,D,C,a,a] 8 1 0 7 3 1 12 n73 n74 rfl rfl
  have n76 := glue r [b,b,D,C,a,a,d,B,B,A,A,c] 4 0 0 5 0 0 0 n75 (orbitNorm r h [C] 0) rfl rfl
  have n77 := asWord [A,C,E,B,D] (orbitNorm r h [A] 2) rfl
  have n78 := glue r [C,b,c,c,a,B,d,b,e] 2 1 1 4 0 0 0 u n77 rfl rfl
  have n79 := glue r [C,E,E,d,d,A,A,E,B,B,B,d,b,e,C] 4 4 0 5 0 1 4 n28 n78 rfl rfl
  have n80 := glue r [d,b,e,C,C,E,E,d,d,A,A,E,b,b] 3 0 0 8 0 0 0 n79 (orbitNorm r h [B] 0) rfl rfl
  have n81 := glue r [e,e,D,b,b,E,E,E,b,b,d,b,e] 8 0 0 7 0 1 3 n41 n80 rfl rfl
  have n82 := glue r [b,b,d,b,e,e,e,D,b,b,e,e] 3 0 0 5 0 0 0 n81 (orbitNorm r h [E] 0) rfl rfl
  have n83 := glue r [D,b,b,e,e,b,b,d,b,E,E] 3 0 0 4 0 0 0 n82 (orbitNorm r h [e] 0) rfl rfl
  have n84 := glue r [A,c,b,b,D,C,a,D,D,B,B,D,D] 5 0 0 5 2 0 7 n76 n83 rfl rfl
  have n85 := glue r [A,A,e,e,B,B,B,B,e,A,A,d,E,E,c] 6 0 1 8 0 0 2 n38 n56 rfl rfl
  have n86 := glue r [e,A,A,d,E,E,c,A,A,e,e,b] 4 0 0 4 0 0 0 n85 (orbitNorm r h [B] 0) rfl rfl
  have n87 := glue r [C,C,E,E,B,B,D,D,c,c,e,e,b,b,d,d] 2 0 0 0 0 1 8 n16 n18 rfl rfl
  have n88 := glue r [b,b,d,d,a,a,c,c,B,B,D,D,A,B,B,A,C,C,b,b] 3 4 0 5 1 0 7 n87 v rfl rfl
  have n89 := glue r [d,d,a,a,c,c,B,B,D,D,A,B,B,A,C,C,B] 4 0 0 18 0 0 0
    n88 (orbitNorm r h [b] 0) rfl rfl
  have n90 := glue r [c,c,a,a,B,B,E,E,C,C,C,C,B,d,d,C,E] 7 4 1 0 2 0 3 n89 n2 rfl rfl
  have n91 := glue r [B,d,d,C,E,c,c,a,a,B,B,E,E,c] 4 0 0 8 0 0 0 n90 (orbitNorm r h [C] 0) rfl rfl
  have n92 := glue r [D,b,E,E,d,d,d,d,b,b,C,C,A,A] 6 4 0 11 1 1 9 n86 n91 rfl rfl
  have n93 := glue r [b,b,C,C,A,A,D,b,E,E,D] 4 0 0 4 0 0 0 n92 (orbitNorm r h [d] 0) rfl rfl
  have n94 := glue r [E,E,B,B,D,a,e,e,B,c,c,e,e,D,D,a] 4 3 0 5 2 0 6 n84 n93 rfl rfl
  have n95 := glue r [d,E,E,D,A,A,e,e,D,D,B,B,E,E,C,C] 2 4 1 0 0 0 0 v n18 rfl rfl
  have n96 := glue r [a,a,E,E,C,C,A,A,D,D,e,e,e,c,D,D,b,c,c,a] 5 1 0 1 2 1 5 n95 n2 rfl rfl
  have n97 := glue r [c,D,D,b,c,c,a,a,a,E,E,C,C,A,A,D,D,E,E] 3 0 0 10 0 0 0
    n96 (orbitNorm r h [e] 0) rfl rfl
  have n98 := glue r [E,E,C,C,A,A,D,D,E,E,c,D,D,b,c,c,A,A] 3 0 0 6 0 0 0
    n97 (orbitNorm r h [a] 0) rfl rfl
  have n99 := glue r [d,d,B,B,A,A,D,D,B,B,E,E,E,b,b,A,c,c,B,d,d] 6 1 0 8 0 1 1 n98 n56 rfl rfl
  have n100 := glue r [b,b,A,c,c,B,d,d,d,d,B,B,A,A,D,D,B,B,e,e] 3 0 0 10 0 0 0
    n99 (orbitNorm r h [E] 0) rfl rfl
  have n101 := glue r [B,B,A,A,D,D,B,B,e,e,b,b,A,c,c,B,D] 4 0 0 6 0 0 0
    n100 (orbitNorm r h [d] 0) rfl rfl
  have n102 := glue r [D,B,B,d,d,a,a,c,c,d,d,d,d,b,b,C,C,A,A] 6 2 1 0 1 1 9 n101 n91 rfl rfl
  have n103 := glue r [b,b,C,C,A,A,D,B,B,d,d,a,a,c,c,D] 4 0 0 9 0 0 0
    n102 (orbitNorm r h [d] 0) rfl rfl
  have n104 := glue r [C,E,E,d,d,A,A,E,B,B,c,d,e,C,C] 4 4 0 5 0 0 0 n28 n4 rfl rfl
  have n105 := glue r [E,E,d,d,A,A,E,B,B,c,d,e,c,c] 3 0 0 13 0 0 0
    n104 (orbitNorm r h [C] 0) rfl rfl
  have n106 := glue r [d,e,D,A,A,E,E,E,D,D,C,C,B,B] 2 4 0 1 0 0 0 u n6 rfl rfl
  have n107 := glue r [D,D,C,C,B,B,d,e,D,A,A,e,e] 3 0 0 5 0 0 0 n106 (orbitNorm r h [E] 0) rfl rfl
  have n108 := glue r [b,c,B,D,D,c,c,B,B,d,E,E,D,A,A] 4 3 0 2 4 0 8 n107 v rfl rfl
  have n109 := glue r [e,c,c,E,E,d,d,E,c,c,D,D,e,e,c] 7 0 0 4 1 0 10 n105 n108 rfl rfl
  have n110 := glue r [D,D,B,E,E,b,b,d,d,b,b,E,E,B,E,B,B] 7 3 0 13 2 0 5 n103 n109 rfl rfl
  have n111 := glue r [C,A,A,c,c,e,e,c,c,A,A,C,a,d,d,b,b] 5 1 0 14 0 0 1 n110 n16 rfl rfl
  have n112 := glue r [e,e,B,c,c,e,e,D,D,D,D,a,a,c,c,a,a,D,D] 7 0 0 15 3 1 16 n94 n111 rfl rfl
  have n113 := glue r [a,a,c,c,a,a,D,D,e,e,B,c,c,e,e,d] 4 0 0 7 0 0 0
    n112 (orbitNorm r h [D] 0) rfl rfl
  have n114 := glue r [A,A,b,b,E,E,a,a,d,d,E,B,B,E,E,D,D] 5 1 0 0 0 1 9 n41 n7 rfl rfl
  have n115 := glue r [a,d,B,B,D,D,c,c,E,E,D,D,D,B,B,E,E,C] 3 4 0 12 0 0 0 n80 n18 rfl rfl
  have n116 := glue r [B,B,E,E,C,a,d,B,B,D,D,c,c,E,E,d,d] 3 0 0 10 0 0 0
    n115 (orbitNorm r h [D] 0) rfl rfl
  have n117 := glue r [E,B,B,E,E,D,D,D,D,B,B,E,c,a] 10 0 0 0 2 1 0 n114 n116 rfl rfl
  have n118 := glue r [B,B,E,c,a,E,B,B,E,E,d] 4 0 0 5 0 0 0 n117 (orbitNorm r h [D] 0) rfl rfl
  have n119 := glue r [e,b,b,d,d,b,b,E,E,D,b,e,D] 7 1 0 8 4 1 9 n113 n118 rfl rfl
  exact asWord [A,b,a,B]
    (turn r 3 1 0 (paste r 11 (turn r 1 1 3 n65) (turn r 4 0 1 n119) rfl)) rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem overlap_bbc (r : Rules t f) (h : Five G)
    (u : good f [A,b,b,c,a,C,B,B]) (v : good f [A,A,b,b,c,a,a,C,B,B]) :
    good f [A,c,D,a,d,C] := by
  have n0 := asWord [a,c,e,b,d] (orbitNorm r h [a] 2) rfl
  have n1 := glue r [C,B,B,A,b,b,c,D,B,E,C] 1 0 0 4 0 0 0 u n0 rfl rfl
  have n2 := asWord [a,a,b,b,c,c,d,d,e,e] (orbitNorm r h [a,a] 1) rfl
  have n3 := glue r [e,b,d,C,B,B,A,E,E,D,D] 5 0 1 7 0 0 1 n1 n2 rfl rfl
  have n4 := asWord [A,A,C,C,E,E,B,B,D,D] (orbitNorm r h [A,A] 2) rfl
  have n5 := glue r [B,B,a,a,b,b,c,d,d,b,b,e,e,c] 3 0 1 3 0 0 0 v n4 rfl rfl
  have n6 := glue r [a,c,B,d,d,b,b,e,D] 8 4 0 4 2 1 5 n3 n5 rfl rfl
  have n7 := asWord [A,C,E,B,D] (orbitNorm r h [A] 2) rfl
  have n8 := glue r [B,B,a,b,b,c,d,b,e] 2 0 1 3 0 0 0 u n7 rfl rfl
  have n9 := glue r [c,E,E,d,e,e,A,e,a,a,b] 3 3 0 5 4 0 2 n8 u rfl rfl
  have n10 := asWord [a,b,c,d,e] (orbitNorm r h [a] 1) rfl
  have n11 := glue r [e,B,A,A,E,a,E,D,C] 2 4 0 2 0 0 0 u n10 rfl rfl
  have n12 := glue r [e,D,C,B,d,a,b,b,c,c,d] 4 4 0 1 0 1 9 n11 n2 rfl rfl
  have n13 := glue r [A,A,e,a,a,B,A,E,C,a,b,c] 5 1 0 7 4 0 7 n9 n12 rfl rfl
  have n14 := glue r [D,a,a,d,d,b,b,c,A,A,e,a,a,B,A] 3 2 0 8 0 1 2 n6 n13 rfl rfl
  have n15 := glue r [E,D,C,e,B,A,A,E,E,D,C,B] 1 0 0 5 0 0 0 n11 n10 rfl rfl
  have n16 := glue r [e,e,B,A,A,E,E,E,E,D,D,C,C,B] 3 4 0 2 0 0 0 v n2 rfl rfl
  have n17 := glue r [D,D,C,C,B,e,e,B,A,A,e] 4 0 0 5 0 0 0 n16 (orbitNorm r h [E] 0) rfl rfl
  have n18 := glue r [C,B,E,D,C,e,B,B,c,c,d,B,B] 5 0 0 5 2 0 0 n15 n17 rfl rfl
  have n19 := glue r [A,A,C,B,B,E,E,D,D,C] 5 0 1 8 0 0 0 v n2 rfl rfl
  have n20 := glue r [E,E,B,A,c,e,D,C,C] 6 4 0 4 1 0 9 n19 n1 rfl rfl
  have n21 := glue r [D,D,e,e,a,D,D,E,D,B,d,d,b,b,c,D] 3 2 0 3 4 0 2 n18 n20 rfl rfl
  have n22 := glue r [e,e,a,D,D,E,D,B,d,d,b,b,c,d,d] 3 0 0 15 0 0 0
    n21 (orbitNorm r h [D] 0) rfl rfl
  have n23 := glue r [a,a,b,E,E,d,e,e,e,e,B,A,A,E,E,D] 7 4 0 13 1 0 5 n14 n22 rfl rfl
  have n24 := glue r [B,A,A,E,E,D,a,a,b,E,E,d,E] 4 0 0 6 0 0 0 n23 (orbitNorm r h [e] 0) rfl rfl
  have n25 := glue r [d,d,e,e,a,b,A,E,D,D,B,E] 2 2 0 4 0 0 0 n12 n0 rfl rfl
  have n26 := glue r [e,B,A,A,E,E,E,D,D,C,C,B] 3 4 0 1 0 0 0 u n2 rfl rfl
  have n27 := glue r [D,D,C,C,B,e,B,A,A,e,e] 3 0 0 4 0 0 0 n26 (orbitNorm r h [E] 0) rfl rfl
  have n28 := glue r [D,B,B,D,C,C,A,D,a,b,b,c,c,D,D] 3 1 0 6 4 0 6 n19 n27 rfl rfl
  have n29 := glue r [B,B,D,C,C,A,D,a,b,b,c,c,d,d] 3 0 0 13 0 0 0 n28 (orbitNorm r h [D] 0) rfl rfl
  have n30 := glue r [e,e,a,a,b,c,B,d,d,A,A,E,E,D,D,C] 5 1 0 7 2 0 2 n25 n29 rfl rfl
  have n31 := glue r [e,e,a,d,a,b,b,c,c,d] 4 3 0 5 0 1 9 u n2 rfl rfl
  have n32 := asWord [a,b,b,c,d,d,e,a,a,b,c,c,d,e,e] (orbitNorm r h [a,b,b] 2) rfl
  have n33 := glue r [c,e,a,E,E,D,C,C,B,A,A] 7 4 0 6 0 0 0 n31 n32 rfl rfl
  have n34 := glue r [b,c,c,d,e,e,a,d,E,D,C] 2 0 0 4 0 0 0 n31 n10 rfl rfl
  have n35 := glue r [B,B,d,a,b,b,e,A,E,D] 6 1 0 3 1 1 5 n33 n34 rfl rfl
  have n36 := glue r [d,d,A,A,E,E,D,D,C,e,e,a,D,D,a,c,d,d] 4 0 0 3 2 1 0 n30 n35 rfl rfl
  have n37 := glue r [A,A,E,E,D,D,C,e,e,a,D,D,a,c,D] 4 0 0 16 0 0 0
    n36 (orbitNorm r h [d] 0) rfl rfl
  exact asWord [A,c,D,a,d,C]
    (turn r 0 0 5 (paste r 11 (turn r 4 0 0 n24) (turn r 0 0 1 n37) rfl)) rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem overlap_bcc (r : Rules t f) (h : Five G)
    (u : good f [A,b,c,c,a,C,C,B]) :
    good f [A,d,c,a,C,D] := by
  have n0 := asWord [a,b,c,d,e] (orbitNorm r h [a] 1) rfl
  have n1 := glue r [c,A,C,C,B,E,D] 3 0 1 7 0 0 0 u n0 rfl rfl
  have n2 := asWord [A,C,E,B,D] (orbitNorm r h [A] 2) rfl
  have n3 := glue r [C,E,B,D,b,c,d,e] 1 0 0 0 0 1 4 n2 n0 rfl rfl
  have n4 := glue r [A,E,C,B,E,D,C,e,c] 3 3 0 0 1 0 7 n1 n3 rfl rfl
  have n5 := asWord [B,A,D,C,A,E,C,B,E,D] (orbitNorm r h [B,A] 2) rfl
  have n6 := glue r [a,D,A,c,d,a,b,d,e] 4 3 0 3 0 0 4 n1 n5 rfl rfl
  exact asWord [A,d,c,a,C,D]
    (turn r 1 1 4 (paste r 6 n4 (turn r 1 1 0 n6) rfl)) rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem overlap_bc (r : Rules t f) (h : Five G)
    (u : good f [A,b,c,a,C,B]) :
    good f [A,c,a,C] := by
  have n0 := asWord [A,C,E,B,D] (orbitNorm r h [A] 2) rfl
  have n1 := asWord [a,b,c,d,e] (orbitNorm r h [a] 1) rfl
  have n2 := glue r [C,E,B,D,b,c,d,e] 1 0 0 0 0 1 4 n0 n1 rfl rfl
  exact asWord [A,c,a,C]
    (turn r 1 1 1 (paste r 5 (turn r 3 0 5 n2) (turn r 0 1 5 u) rfl)) rfl

theorem weighted_opposite (h : Five G) (x y : G)
    (H : Commute x ((cj x y)^2 * cj x (y^4))) : Commute x (cj x y) := by
  have U : good (values x y) [A,b,b,e,a,E,B,B] := by
    simpa only [good,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,values,
      cm,cj,pow_two,inv_inv,mul_inv_rev,mul_assoc] using Triangle.cm_one_iff.mpr H.inv_right
  have V : good (values x y) [A,A,b,b,e,a,a,E,B,B] := by
    simpa only [good,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,values,
      cm,cj,pow_two,inv_inv,mul_inv_rev,mul_assoc] using Triangle.cm_one_iff.mpr (H.pow_left 2).inv_right
  apply Commute.inv_right_iff.mp
  apply Triangle.cm_one_iff.mp
  simpa only [good,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,values,
    cm,cj,inv_inv,mul_inv_rev,mul_assoc] using overlap_bbe (rules h x y) h U V

theorem weighted_consecutive (h : Five G) (x y : G)
    (H : Commute x ((cj x y)^2 * cj x (y^2))) :
    Commute x (cj x (y^2) * (cj x (y^3))⁻¹) := by
  have U : good (values x y) [A,b,b,c,a,C,B,B] := by
    simpa only [good,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,values,
      cm,cj,pow_two,inv_inv,mul_inv_rev,mul_assoc] using Triangle.cm_one_iff.mpr H.inv_right
  have V : good (values x y) [A,A,b,b,c,a,a,C,B,B] := by
    simpa only [good,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,values,
      cm,cj,pow_two,inv_inv,mul_inv_rev,mul_assoc] using Triangle.cm_one_iff.mpr (H.pow_left 2).inv_right
  apply Commute.inv_right_iff.mp
  apply Triangle.cm_one_iff.mp
  simpa only [good,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,values,
    cm,cj,inv_inv,mul_inv_rev,mul_assoc] using overlap_bbc (rules h x y) h U V

theorem balanced_consecutive (h : Five G) (x y : G)
    (H : Commute x (cj x y * (cj x (y^2))^2)) :
    Commute x (cj x (y^3) * cj x (y^2)) := by
  have U : good (values x y) [A,b,c,c,a,C,C,B] := by
    simpa only [good,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,values,
      cm,cj,pow_two,inv_inv,mul_inv_rev,mul_assoc] using Triangle.cm_one_iff.mpr H.inv_right
  apply Commute.inv_right_iff.mp
  apply Triangle.cm_one_iff.mp
  simpa only [good,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,values,
    cm,cj,inv_inv,mul_inv_rev,mul_assoc] using overlap_bcc (rules h x y) h U

theorem consecutive_product (h : Five G) (x y : G)
    (H : Commute x (cj x y * cj x (y^2))) : Commute x (cj x (y^2)) := by
  have U : good (values x y) [A,b,c,a,C,B] := by
    simpa only [good,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,values,
      cm,cj,inv_inv,mul_inv_rev,mul_assoc] using Triangle.cm_one_iff.mpr H.inv_right
  apply Commute.inv_right_iff.mp
  apply Triangle.cm_one_iff.mp
  simpa only [good,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,values,
    cm,cj,inv_inv,mul_inv_rev,mul_assoc] using overlap_bc (rules h x y) h U
end Orbit
end Burnside.Fibonacci
end Burnside5
