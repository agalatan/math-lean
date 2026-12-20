-- codex-2f29. A quotient grading separates three orders in one unit identity.
import CubeBase

namespace Burnside5.Burnside.TwoUnits
open CubeBase Free
noncomputable section

variable {G : Type} [Group G]

/-- Every term projects to a monomial of fixed first exponent. -/
def Degree (phi : B →* G) (u t : B) (i : ℕ) (a : A) : Prop :=
  ∀ x : B, a.coeff x ≠ 0 → ∃ j : ℕ, phi x = phi u ^ i * phi t ^ j

namespace Degree
variable {phi : B →* G} {u t : B} {i j : ℕ} {a b : A}

theorem of_f {x : B} (h : phi x = phi u ^ i * phi t ^ j) :
    Degree phi u t i (f x) := by
  classical
  intro y hy
  by_cases e : x = y
  · exact ⟨j, e ▸ h⟩
  simp [f, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, e] at hy

theorem add (ha : Degree phi u t i a) (hb : Degree phi u t i b) :
    Degree phi u t i (a+b) := by
  intro x hx
  by_cases h : a.coeff x = 0
  · exact hb x (by simpa only [MonoidAlgebra.coeff_add, Finsupp.add_apply, h, zero_add] using hx)
  exact ha x h

theorem sub (ha : Degree phi u t i a) (hb : Degree phi u t i b) :
    Degree phi u t i (a-b) := by
  intro x hx
  by_cases h : a.coeff x = 0
  · exact hb x (fun e ↦ hx (by rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, h, e, sub_self]))
  exact ha x h

theorem mul (ha : Degree phi u t i a) (hb : Degree phi u t j b)
    (com : Commute (phi u) (phi t)) : Degree phi u t (i+j) (a*b) := by
  intro x hx
  by_contra he
  apply hx
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro y hy
  have z : b.coeff (y⁻¹*x) = 0 := by
    by_contra h
    obtain ⟨m, hm⟩ := ha y (Finsupp.mem_support_iff.mp hy)
    obtain ⟨n, hn⟩ := hb _ h
    apply he
    refine ⟨m+n, ?_⟩
    calc
      _ = phi y * phi (y⁻¹*x) := by rw [← map_mul, mul_inv_cancel_left]
      _ = _ := by
        rw [hm, hn, pow_add, pow_add, mul_assoc, ← mul_assoc (phi t ^ m),
          (com.symm.pow_pow m j).eq, mul_assoc, mul_assoc]
  rw [z, mul_zero]

private theorem lower (ha : Degree phi u t (5+i) a) : Degree phi u t i a := by
  intro x hx
  obtain ⟨m, hm⟩ := ha x hx
  rw [pow_add, ← map_pow, five, map_one, one_mul] at hm
  exact ⟨m, hm⟩

private theorem isolate {l q c : A}
    (sep : ∀ i j k l : ℕ, phi u ^ i * phi t ^ j = phi u ^ k * phi t ^ l → i%5=k%5)
    (hl : Degree phi u t 4 l) (hq : Degree phi u t 5 q) (hc : Degree phi u t 6 c)
    (e : l+q+c=0) : l = 0 := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro x
  rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra h
  obtain ⟨j, hj⟩ := hl x h
  have z {a : A} {i : ℕ} (ha : Degree phi u t i a) (ne : 4%5 ≠ i%5) : a.coeff x = 0 := by
    by_contra hn
    obtain ⟨k, hk⟩ := ha x hn
    exact ne (sep _ _ _ _ (hj.symm.trans hk))
  apply h
  have ee := congrArg (fun a : A ↦ a.coeff x) e
  simpa only [MonoidAlgebra.coeff_zero, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    Finsupp.zero_apply, z hq (by decide), z hc (by decide), add_zero] using ee

end Degree

section Expansion
variable {R : Type*} [Ring R]

private theorem cube_square (r b : R) (h : r^5 = 1) (z : b^2 = 0)
    (w : ((1+b)*r)^5 = 1) : ((1+b)*r)^3 = (r^4*(1-b))^2 := by
  have e : r*r^4 = 1 := by rw [← pow_succ',h]
  have p : (1+b)*(1-b) = 1 := by rw [add_mul,one_mul,mul_sub,mul_one,← sq,z];abel
  have u : (1+b)*r*(r^4*(1-b)) = 1 := by
    rw [← mul_assoc,mul_assoc (1+b),e,mul_one,p]
  have v : ((1+b)*r)^2*(r^4*(1-b))^2 = 1 := by
    rw [sq,sq,mul_assoc,← mul_assoc ((1+b)*r) (r^4*(1-b)),u,one_mul,u]
  calc
    _ = ((1+b)*r)^3 * (((1+b)*r)^2*(r^4*(1-b))^2) := by rw [v,mul_one]
    _ = _ := by rw [← mul_assoc,← pow_add,w,one_mul]

private def quadratic (r b : R) :=
  b*r*b*r^2 + b*r^2*b*r + r*b*r*b*r - r^4*b*r^4*b

private theorem expand (r b : R) (h : r^5 = 1) (z : b^2 = 0)
    (w : ((1+b)*r)^5 = 1) : L r b + quadratic r b + b*r*b*r*b*r = 0 := by
  have q : ((1+b)*r)^3 - (r^4*(1-b))^2 =
      L r b + quadratic r b + b*r*b*r*b*r + (r^8 - r^3)*(b-1) := by
    unfold L quadratic
    noncomm_ring
  have k : r^8 = r^3 := by rw [show (8:ℕ) = 5+3 by decide, pow_add, h, one_mul]
  rw [cube_square r b h z w, sub_self, k, sub_self, zero_mul, add_zero] at q
  exact q.symm

private theorem square (r s : R) (h : s^5 = 1) :
    ((s-1)*r*(1+s+s^2+s^3+s^4))^2 = 0 := by
  have z : (1+s+s^2+s^3+s^4)*(s-1) = 0 := by
    calc
      _ = s^5 - 1 := by noncomm_ring
      _ = _ := by rw [h, sub_self]
  rw [sq, ← mul_assoc, ← mul_assoc, mul_assoc ((s-1)*r), z, mul_zero, zero_mul, zero_mul]

end Expansion

/-- A grading on a quotient separates the linear, quadratic and cubic terms in the
fifth-power test. Only the identity for the positive sign is needed. -/
theorem extract (phi : B →* G) (u t : B) (com : Commute (phi u) (phi t))
    (sep : ∀ i j k l : ℕ, phi u ^ i * phi t ^ j = phi u ^ k * phi t ^ l → i%5=k%5)
    (w : ((1 + ((f t-1)*f u*(1 + f t + f t^2 + f t^3 + f t^4)))*f u)^5 = 1) :
    L (f u) ((f t-1)*f u*(1 + f t + f t^2 + f t^3 + f t^4)) = 0 := by
  let b := (f t-1)*f u*(1 + f t + f t^2 + f t^3 + f t^4)
  have h (x : B) : f x ^ 5 = 1 := by rw [← map_pow, five, map_one]
  have z : b^2 = 0 := square (f u) (f t) (h t)
  have r (n : ℕ) : Degree phi u t n (f u ^ n) := by
    rw [← map_pow]
    exact Degree.of_f (j:=0) (by rw [map_pow, pow_zero, mul_one])
  have s (n : ℕ) : Degree phi u t 0 (f t ^ n) := by
    rw [← map_pow]
    exact Degree.of_f (j:=n) (by rw [map_pow, pow_zero, one_mul])
  have r1 := r 1
  have s0 := s 0
  have s1 := s 1
  rw [pow_one] at r1 s1
  rw [pow_zero] at s0
  have n := (((s0.add s1).add (s 2)).add (s 3)).add (s 4)
  have d : Degree phi u t 1 b := (((s1.sub s0).mul r1 com).mul n com)
  have dr := d.mul r1 com
  have rdr := ((r1.mul d com).mul r1 com)
  refine Degree.isolate sep ?_ ?_ ?_ (expand _ b (h u) z w)
  · have big : Degree phi u t (5+4) (f u^4*b*f u^4) := ((r 4).mul d com).mul (r 4) com
    exact ((((d.mul (r 3) com).add ((r1.mul d com).mul (r 2) com)).add
      (((r 2).mul d com).mul r1 com)).add (Degree.lower (i:=4) big)).add ((r 3).mul d com)
  · have big : Degree phi u t (5+5) (f u^4*b*f u^4*b) :=
      (((r 4).mul d com).mul (r 4) com).mul d com
    exact ((((dr.mul d com).mul (r 2) com).add (((d.mul (r 2) com).mul d com).mul r1 com)).add
      ((rdr.mul d com).mul r1 com)).sub (Degree.lower (i:=5) big)
  · exact ((((dr.mul d com).mul r1 com).mul d com).mul r1 com)

#print axioms Degree.of_f
#print axioms Degree.add
#print axioms Degree.sub
#print axioms Degree.mul
#print axioms extract

end
end Burnside5.Burnside.TwoUnits
