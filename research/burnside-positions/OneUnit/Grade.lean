-- codex-2f29. Two independent coordinates on an adjacent pair of Engel words.
import CubeBase

namespace Burnside5.Burnside.Grade
open Free

abbrev K := ZMod 5

/-- Row vectors of length four acted on by a single unipotent Jordan block. -/
@[ext] structure G where
  a : K
  b : K
  c : K
  d : K
  t : K

private def bin2 (s : K) := 3 * s * (s - 1)
private def bin3 (s : K) := s * (s - 1) * (s - 2)

private def prod (v w : G) : G :=
  ⟨v.a + w.a, v.b + w.t * v.a + w.b,
    v.c + w.t * v.b + bin2 w.t * v.a + w.c,
    v.d + w.t * v.c + bin2 w.t * v.b + bin3 w.t * v.a + w.d, v.t + w.t⟩

private def unit : G := ⟨0,0,0,0,0⟩

instance : Group G where
  one := unit
  mul := prod
  inv v := prod ⟨-v.a,-v.b,-v.c,-v.d,0⟩ ⟨0,0,0,0,-v.t⟩
  mul_assoc v w z := by
    change prod (prod v w) z = prod v (prod w z)
    ext <;> simp only [prod,bin2,bin3] <;> grind
  mul_one v := by
    change prod v unit = v
    ext <;> simp [prod,bin2,bin3,unit]
  one_mul v := by
    change prod unit v = v
    ext <;> simp [prod,bin2,bin3,unit]
  inv_mul_cancel v := by
    change prod (prod ⟨-v.a,-v.b,-v.c,-v.d,0⟩ ⟨0,0,0,0,-v.t⟩) v = unit
    ext <;> simp [prod,bin2,bin3,unit] <;> grind

private theorem expFive : Five G := by
  intro v
  rw [show (5:ℕ) = 4+1 by rfl,pow_succ,pow_succ,pow_succ,pow_succ,pow_one]
  change prod (prod (prod (prod v v) v) v) v = unit
  ext <;> simp only [prod,bin2,bin3,unit] <;> grind

def U := Engel.seq x y 2
def T := cj U y
def phi : B →* G := lift expFive ⟨1,0,0,0,0⟩ ⟨0,0,0,0,1⟩

private theorem phiU : phi U = ⟨0,0,1,0,0⟩ := by
  simp only [U,Engel.seq,cm,cj,phi,map_mul,map_inv,lift_x,lift_y]
  rfl

private theorem phiT : phi T = ⟨0,0,1,1,0⟩ := by
  rw [T,cj,map_mul,map_mul,map_inv,phiU,phi,lift_y]
  rfl

theorem commute : Commute (phi U) (phi T) := by
  rw [phiU,phiT]
  rfl

private def row (a b : K) : G := ⟨0,0,a,b,0⟩

private theorem row_add (a b c d : K) : row a b * row c d = row (a+c) (b+d) := by
  change prod (row a b) (row c d) = _
  simp [prod,row]

private theorem normal (i j : ℕ) : (phi U)^i * (phi T)^j = row (i+j) j := by
  induction j with
  | zero =>
    simp only [pow_zero,mul_one,Nat.cast_zero,add_zero]
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ,ih,phiU,Nat.cast_succ]
      exact row_add _ _ _ _
  | succ j ih =>
    rw [pow_succ,← mul_assoc,ih,phiT,Nat.cast_succ,← add_assoc]
    exact row_add _ _ _ _

theorem split (i j k l : ℕ) (h : (phi U)^i * (phi T)^j = (phi U)^k * (phi T)^l) :
    i % 5 = k % 5 ∧ j % 5 = l % 5 := by
  rw [normal,normal] at h
  have hc : (i : K) + j = k + (l : K) := congrArg G.c h
  have hd : (j : K) = l := congrArg G.d h
  rw [hd] at hc
  exact ⟨(ZMod.natCast_eq_natCast_iff i k 5).mp (add_right_cancel hc),
    (ZMod.natCast_eq_natCast_iff j l 5).mp hd⟩

#print axioms commute
#print axioms split
end Burnside5.Burnside.Grade
