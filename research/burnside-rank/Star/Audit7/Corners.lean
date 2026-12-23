-- codex-2f29
import Audit7.TwoEdges

/-! A five-term norm calculation with three commuting corners. -/
namespace Wheel125.Corners
open BurnsideFrontier Wheel125.Ordinary Wheel125.One

variable {G : Type*} [Group G]

def shift (s : G) : G ≃* G := MulAut.conj s⁻¹
theorem sh (s a : G) : shift s a = s⁻¹ * a * s := by
  simp [shift]

theorem undo (s a : G) : shift s⁻¹ (shift s a) = a := by
  rw [sh,sh];group
theorem undo' (s a : G) : shift s (shift s⁻¹ a) = a := by
  rw [sh,sh];group

def test (s v u : G) : Prop :=
  Commute v (shift s v) ∧ Commute v (shift s u) ∧ Commute u (shift s v)

theorem switched {s v u : G} (c : test s v u) : test s⁻¹ v u := by
  obtain ⟨i,j,k⟩ := c
  have move (a b : G) (l : Commute a (shift s b)) : Commute b (shift s⁻¹ a) := by
    simpa only [undo] using (l.map (shift s⁻¹)).symm
  exact ⟨move _ _ i,move _ _ k,move _ _ j⟩

theorem inverted {s v u : G} (c : test s v u) : test s v u⁻¹ := by
  rw [test,map_inv]
  exact ⟨c.1,c.2.1.inv_right,c.2.2.inv_left⟩

def mid2 (s a : G) := shift (s^2) a * shift (s^3) a
theorem norm (h : IsExponentFive G) (s a : G) :
    mid2 s a = (shift s a)⁻¹ * a⁻¹ * (shift s⁻¹ a)⁻¹ := by
  have k : a * shift s a * mid2 s a * shift s⁻¹ a = 1 := by
    calc
      _ = (a * s⁻¹)^5 * s^5 := by
        have i : s⁻¹ = s^4 := by
          calc
            _ = s^5 * s⁻¹ := by rw [h,one_mul]
            _ = _ := by group
        rw [show shift s⁻¹ a = shift (s^4) a by rw [i]]
        unfold mid2
        simp only [sh,pow_succ,pow_zero,one_mul]
        group
      _ = 1 := by rw [h,h,one_mul]
  calc
    _ = (shift s a)⁻¹ * a⁻¹ * (a * shift s a * mid2 s a * shift s⁻¹ a) *
        (shift s⁻¹ a)⁻¹ := by group
    _ = _ := by rw [k,mul_one]

theorem mid_mul {s v u : G} (c : test s v u) :
    mid2 s (v*u) = mid2 s v * mid2 s u := by
  have e : Commute (shift (s^2) u) (shift (s^3) v) := by
    have d := c.2.2.map (shift (s^2))
    rwa [show shift (s^2) (shift s v) = shift (s^3) v by simp only [sh];group] at d
  simp only [mid2,map_mul,mul_assoc]
  rw [← mul_assoc (shift (s^2) u),e.eq,mul_assoc]

theorem act (h : IsExponentFive G) (s x v : G)
    (e : Commute v (shift s x)) :
    shift (mid2 s x) v = shift s⁻¹ x * (x*v*x⁻¹) * (shift s⁻¹ x)⁻¹ := by
  rw [sh,norm h]
  have i : shift s x * v * (shift s x)⁻¹ = v := by rw [← e.eq,mul_inv_cancel_right]
  calc
    _ = shift s⁻¹ x * (x*(shift s x * v * (shift s x)⁻¹)*x⁻¹) *
        (shift s⁻¹ x)⁻¹ := by group
    _ = _ := by rw [i]

theorem corner (h : IsExponentFive G) {s v u : G} (c : test s v u) :
    Commute (shift s⁻¹ (u⁻¹*v*u) * v) (u*v*u⁻¹) := by
  have ev : shift (mid2 s v) v = v := by
    rw [act h _ _ _ c.1,mul_inv_cancel_right,← (switched c).1.eq,mul_inv_cancel_right]
  have q : shift (mid2 s (v*u)) v = shift (mid2 s u) v := by
    rw [mid_mul c]
    calc
      _ = shift (mid2 s u) (shift (mid2 s v) v) := by simp only [sh];group
      _ = _ := by rw [ev]
  rw [act h s (v*u) v (by rw [map_mul];exact c.1.mul_right c.2.1),
      act h s u v c.2.1,map_mul] at q
  unfold Commute SemiconjBy
  simp only [map_mul,map_inv]
  calc
    _ = (shift s⁻¹ u)⁻¹ *
        (shift s⁻¹ v * shift s⁻¹ u * (v*u*v*(v*u)⁻¹) * (shift s⁻¹ v * shift s⁻¹ u)⁻¹) *
        (shift s⁻¹ v * shift s⁻¹ u) * v := by group
    _ = _ := by rw [q];group

#print axioms corner
end Wheel125.Corners
