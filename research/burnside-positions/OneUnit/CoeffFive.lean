-- codex-2f29. Read the one-bump layer directly in the fifth power.
import Extract

namespace Burnside5.Burnside.TwoUnits
open CubeBase Free
noncomputable section

/-- In a product of n copies of (1+b)r, keep the terms with k occurrences of b. -/
private def layer (r b : A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 => layer r b n 0 * r
  | n+1, k+1 => layer r b n (k+1) * r + layer r b n k * b * r

private theorem pieces (r b : A) :
    ((1+b)*r)^5 = layer r b 5 0 + layer r b 5 1 + layer r b 5 2 +
      layer r b 5 3 + layer r b 5 4 + layer r b 5 5 := by
  simp only [layer,zero_mul,one_mul,zero_add,add_zero]
  noncomm_ring

private theorem linear (r b : A) (h : r^5 = 1) :
    layer r b 5 1 = L r b * r^2 := by
  have e : L r b * r^2 = layer r b 5 1 + r^4 * b * (r^5 - 1) * r := by
    simp only [L,layer,zero_mul,one_mul,zero_add]
    noncomm_ring
  rw [e,h,sub_self,mul_zero,zero_mul,add_zero]

variable {G : Type} [Group G]

private theorem layer_degree {φ : B →* G} {u t : B} {r b : A}
    (comm : Commute (φ u) (φ t))
    (hr : Degree φ u t 1 r) (hb : Degree φ u t 1 b) (n k : ℕ) :
    Degree φ u t (n+k) (layer r b n k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      rw [layer,← map_one f]
      exact Degree.of_f (j:=0) (by simp)
    | succ k =>
      rw [layer]
      intro x hx
      exact False.elim (hx (by rw [MonoidAlgebra.coeff_zero,Finsupp.zero_apply]))
  | succ n ih =>
    cases k with
    | zero =>
      rw [layer]
      exact (ih 0).mul hr comm
    | succ k =>
      rw [layer,show n + 1 + (k+1) = n + k + 1 + 1 by omega]
      exact ((ih (k+1)).mul hr comm).add (((ih k).mul hb comm).mul hr comm)

/-- The indicated coefficient of the fifth power is entirely linear in the bump. -/
theorem coeff_five (φ : B →* G) (u t : B) (comm : Commute (φ u) (φ t))
    (sep : ∀ i j k l : ℕ, φ u ^ i * φ t ^ j = φ u ^ k * φ t ^ l → i%5=k%5) :
    (((1 + ((f t-1)*f u*(1 + f t + f t^2 + f t^3 + f t^4)))*f u)^5).coeff (t*u*t⁻¹) =
      (L (f u) ((f t-1)*f u*(1 + f t + f t^2 + f t^3 + f t^4))).coeff (t*u*t⁻¹*u^3) := by
  let b := (f t-1)*f u*(1 + f t + f t^2 + f t^3 + f t^4)
  have hr : Degree φ u t 1 (f u) := Degree.of_f (j:=0) (by simp)
  have s (n : ℕ) : Degree φ u t 0 (f t ^ n) := by
    rw [← map_pow]
    exact Degree.of_f (j:=n) (by rw [map_pow,pow_zero,one_mul])
  have s0 := s 0
  have s1 := s 1
  rw [pow_one] at s1
  rw [pow_zero] at s0
  have norm := (((s0.add s1).add (s 2)).add (s 3)).add (s 4)
  have hb : Degree φ u t 1 b := (((s1.sub s0).mul hr comm).mul norm comm)
  have vanish (k : ℕ) (ne : (5+k)%5 ≠ 1) :
      (layer (f u) b 5 k).coeff (t*u*t⁻¹) = 0 := by
    by_contra hn
    obtain ⟨j,hj⟩ := layer_degree comm hr hb 5 k _ hn
    have e : φ (t*u*t⁻¹) = φ u ^ 1 * φ t ^ 0 := by
      rw [map_mul,map_mul,map_inv,comm.symm.eq,mul_inv_cancel_right,pow_one,pow_zero,mul_one]
    exact ne (sep _ _ _ _ (hj.symm.trans e))
  change (((1+b)*f u)^5).coeff _ = (L (f u) b).coeff _
  rw [pieces]
  simp only [MonoidAlgebra.coeff_add,Finsupp.add_apply,vanish 0 (by decide),vanish 2 (by decide),
    vanish 3 (by decide),vanish 4 (by decide),vanish 5 (by decide),zero_add,add_zero]
  have inv : (u^2)⁻¹ = u^3 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add,five]
  rw [linear _ _ (by rw [← map_pow,five,map_one]),← map_pow]
  simp only [f,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_mul_single_apply,mul_one,inv]

#print axioms coeff_five

end
end Burnside5.Burnside.TwoUnits
