-- Burnside5/Core/EdgeFinite.lean
import Burnside5.Core.EngelCriterion

/-! A concrete equality between opposite subgroups in every finite group of exponent five. -/
namespace Burnside.Edge
open PC Engel
variable {G : Type} [Group G]

def tail (c d e : G) : G := cm (cm e d) c * cm (cm e c) d * (cm (cm (cm e c) c) c)^2
def other (x y : G) : G := tail (seq y x 1) (seq y x 2) (seq y x 3)

private def U : W := [23,23,29,29,29,29,32,32]
private def B0 : W := [29,29,32,32]
private def C0 : W := [23,23,29,29,32,32]
private def D0 : W := [29,29,34,34,34,34]
private def M : W := [19,19,23,23,24,25,29,30,32,32,34,34,34]
private def V : W := [23,23,29,29,29,32,32,32,32,34,34,34]
private def V1 : W := [23,23,29,32,32,34,34]

private def bracket (w : W) (i : ℕ) (v : W) :=
  pcMul w [i] = i :: pcMul w v
private def shiftByY (w v : W) := pcMul w [2] = 2 :: v

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 32768 in
private theorem table :
    entry 2 1 = [3] ∧ entry 3 1 = [4] ∧ entry 4 1 = [6] ∧
    bracket (entry 6 1) 1 U ∧ bracket (entry 6 4) 3 B0 ∧
    bracket (entry 6 3) 4 C0 ∧ bracket (entry 6 3) 3 M ∧ bracket M 3 D0 ∧
    pcMul (pcMul B0 C0) (pcMul D0 D0) = V ∧ shiftByY V V1 ∧ shiftByY V1 U := by
  unfold bracket shiftByY
  decide +kernel

private def V0 : W := [23,23,32,32,32,34,34,34,34]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem extra : shiftByY V0 V ∧ pcMul V [1] = 1 :: V ∧ pcMul V0 [1] = 1 :: V0 := by
  unfold shiftByY
  decide +kernel

theorem finite_data [Finite G] (h : Five G) (x y : G) :
    seq y x 5 = cj (other x y) (y^2) ∧
    Commute (seq y x 5) (cj (cj x y) y) ∧ Commute (seq y x 5) (cj (cj (cj x y) y) y) := by
  obtain ⟨g,rfl,rfl,_,_,m⟩ := Good.of_finite PC.step G h x y
  have one (i : ℕ) : value g [i] = g i := by simp [value]
  have br (a : W) (i : ℕ) (b : W) (e : bracket a i b) :
      cm (value g a) (g i) = value g b := by
    have d := congrArg (value g) e
    rw [vcons,pcMul_ok h m,pcMul_ok h m,one] at d
    unfold cm cj
    rw [mul_assoc (g i)⁻¹,d]
    group
  have sh (a b : W) (e : shiftByY a b) : cj (value g a) (g 2) = value g b := by
    have d := congrArg (value g) e
    rw [vcons,pcMul_ok h m,one] at d
    unfold cj
    rw [mul_assoc,d,inv_mul_cancel_left]
  obtain ⟨e1,e2,e3,u,b,c,m0,d,v,k,l⟩ := table
  have c1 := m 2 1 (by decide)
  have c2 := m 3 1 (by decide)
  have c3 := m 4 1 (by decide)
  rw [e1,one] at c1
  rw [e2,one] at c2
  rw [e3,one] at c3
  have p := congrArg (value g) v
  simp only [pcMul_ok h m] at p
  have eq (a : G) : cj a (g 2 ^ 2) = cj (cj a (g 2)) (g 2) := by rw [pow_two]; unfold cj; group
  simp only [other,tail,seq,c1,c2,c3,m 6 1 (by decide),m 6 3 (by decide),m 6 4 (by decide),
    br _ _ _ u,br _ _ _ b,br _ _ _ c,br _ _ _ m0,br _ _ _ d,pow_two]
  constructor
  · rw [p,← pow_two,eq,sh _ _ k,sh _ _ l]
  have keep (a : W) (e : pcMul a [1] = 1 :: a) : Commute (value g a) (g 1) := by
    have d := congrArg (value g) e
    rw [vcons,pcMul_ok h m,one] at d
    exact d
  obtain ⟨j,o,o'⟩ := extra
  have h1 := Triangle.cj_comm (Triangle.cj_comm (keep V o) (g 2)) (g 2)
  have h2 := Triangle.cj_comm (Triangle.cj_comm (Triangle.cj_comm (keep V0 o') (g 2)) (g 2)) (g 2)
  rw [sh _ _ k,sh _ _ l] at h1
  rw [sh _ _ j,sh _ _ k,sh _ _ l] at h2
  exact ⟨h1,h2⟩

theorem finite_equality [Finite G] (h : Five G) (x y : G) :
    seq y x 5 = cj (other x y) (y^2) := (finite_data h x y).1

end Burnside.Edge
#print axioms Burnside.Edge.finite_equality
