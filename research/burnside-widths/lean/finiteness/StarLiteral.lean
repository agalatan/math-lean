-- StarLiteral.lean
import StarCover

/-! Literal 47-letter companion to the signed 42-letter test. -/
namespace Pentagon.StarCover
variable {G K : Type*} [Group G] [Group K] {π : G →* K} {a b s : G}
def q0 (a b : G) := a*b*a⁻¹*b⁻¹*a⁻¹*b⁻¹*b⁻¹*a*b*b
def q1 (a b : G) := a*b*a⁻¹*b*b*a⁻¹*b⁻¹*b⁻¹*a*b⁻¹
def q2 (a b : G) := a*b*a⁻¹*a⁻¹*b⁻¹*b⁻¹*a*b
def q3 (a b : G) := a*b*a⁻¹*b⁻¹*b⁻¹*a⁻¹*b⁻¹*b⁻¹*a*b⁻¹*b⁻¹
def q4 (a b : G) := a*b*a⁻¹*b*a⁻¹*b⁻¹*b⁻¹*a
def L47 (a b : G) := a*b*a⁻¹*a⁻¹*b⁻¹*b⁻¹*a*b*a*b*a⁻¹*b⁻¹*b⁻¹*a⁻¹*b⁻¹*b⁻¹*a*b⁻¹*b⁻¹*a*b*a⁻¹*b*a⁻¹*b⁻¹*b⁻¹*a*a*b*a⁻¹*b⁻¹*a⁻¹*b⁻¹*b⁻¹*a*b*b*a*b*a⁻¹*b*b*a⁻¹*b⁻¹*b⁻¹*a*b⁻¹
private theorem minusTwo (h : Cover π a b s) : b^(-2:ℤ)=b*b*b := by
  calc _ = b^(-2:ℤ)*b^5 := by rw [h.ker b h.proj_b,mul_one]
       _ = _ := by
         simp only [pow_succ,pow_zero,one_mul]
         group
         rw [show (3:ℤ)=↑(3:ℕ) by rfl,zpow_natCast,pow_succ,pow_two]

private theorem minusThree (h : Cover π a b s) : b^(-3:ℤ)=b*b := by
  calc _ = b^(-3:ℤ)*b^5 := by rw [h.ker b h.proj_b,mul_one]
       _ = _ := by
         simp only [pow_succ,pow_zero,one_mul]
         group
         rw [show (2:ℤ)=↑(2:ℕ) by rfl,zpow_natCast,pow_two]

theorem act0 (h : Cover π a b s) : MulAut.conj s (q0 a b) = q2 a b := by
  simp only [q0,q2,map_mul,map_inv,h.x,h.y]
  group
theorem act1 (h : Cover π a b s) : MulAut.conj s (q1 a b) = q3 a b := by
  simp only [q1,q3,map_mul,map_inv,h.x,h.y]
  group
  rw [minusTwo h]
  simp only [mul_assoc]
theorem act2 (h : Cover π a b s) : MulAut.conj s (q2 a b) = q4 a b := by
  simp only [q2,q4,map_mul,map_inv,h.x,h.y]
  group
theorem act3 (h : Cover π a b s) : MulAut.conj s (q3 a b) = q0 a b := by
  simp only [q3,q0,map_mul,map_inv,h.x,h.y]
  group
  rw [minusThree h]
  simp only [mul_assoc]
theorem act4 (h : Cover π a b s) : MulAut.conj s (q4 a b) = q1 a b := by
  simp only [q4,q1,map_mul,map_inv,h.x,h.y]
  group

theorem initial (h : Cover π a b s) :
    u a s 4 * (b⁻¹)^2 * (u a s 2)^2 = q0 a b * s^3 := by
  rw [pow_two (u a s 2), ← mul_assoc,Literal.start h,u_two h.toShear]
  calc
    _ = Literal.piece0 a b * MulAut.conj (s^2) (a⁻¹*b⁻¹*a*b⁻¹) * s^3 := by
      rw [MulAut.conj_apply]
      group
    _ = _ := by
      simp only [pow_two,map_mul,MulAut.mul_apply,map_inv,h.x,h.y,Literal.piece0,q0]
      group
      rw [minusThree h]
      simp only [mul_assoc]

def offset (a b : G) := q0 a b * q1 a b

theorem literal_rotate (h : Cover π a b s) :
    (u a s 4 * (b⁻¹)^2 * (u a s 2)^2)^5 = offset a b * L47 a b * (offset a b)⁻¹ := by
  rw [initial h, expand5 _ (q1 a b) (q2 a b) (q3 a b) (q4 a b)]
  · have eq : L47 a b = q2 a b * q3 a b * q4 a b * q0 a b * q1 a b := by
      simp only [L47,q2,q3,q4,q0,q1,mul_assoc]
    rw [eq,offset]; group
  · rw [pow_right_comm,h.torsion,one_pow]
  · simp only [pow_succ,pow_zero,one_mul,map_mul,MulAut.mul_apply,act0 h,act2 h,act4 h]
  · simp only [pow_succ,pow_zero,one_mul,map_mul,MulAut.mul_apply,act1 h,act3 h,act0 h]
  · simp only [pow_succ,pow_zero,one_mul,map_mul,MulAut.mul_apply,act2 h,act4 h,act1 h]
  · simp only [pow_succ,pow_zero,one_mul,map_mul,MulAut.mul_apply,act3 h,act0 h,act2 h]
end Pentagon.StarCover

namespace Pentagon.Realization
open StarCover
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem literal_both :
    (a⁻¹ * incl (Literal.J2 x y) * a) * (offset a b * incl (L47 x y) * (offset a b)⁻¹) =
    delta (u a s 4 * (b⁻¹)^2 * (u a s 2)⁻¹) (u a s 2) := by
  have eq := literal_pair
  rw [literal_rotate cover] at eq
  simpa only [L47,map_mul,map_inv] using eq

#print axioms literal_both
end Pentagon.Realization
