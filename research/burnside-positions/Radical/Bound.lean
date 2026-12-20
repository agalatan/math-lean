-- codex-2f29. A finite list of norm words in the centered test.
import Centered
namespace Burnside5.Burnside.Corner
variable {R : Type*} [Ring R] {G : Type*} [Group G]
  {f : G →* R} {t : R} {g : G}

theorem Tests.right (h : Tests f t g) (nil : D f g ^ 5 = 0) (r : R) :
    F (D f g) (N f g) t (r * f g) = F (D f g) (N f g) t r := by
  have E : f g * (t * N f g) = t * N f g := by
    have e := h.1
    rwa [weight,mul_assoc,D,sub_mul,one_mul,sub_eq_zero] at e
  have L : f g * N f g = N f g := by
    have z : D f g * N f g = 0 := by rw [N,← pow_succ']; exact nil
    rwa [D,sub_mul,one_mul,sub_eq_zero] at z
  simp only [F,mul_sub,sub_mul,mul_assoc,E,L]

theorem Tests.mid [CharP R 5] (h : Tests f t g) (nil : D f g ^ 5 = 0)
    (sp : Spans f) : Mid f t g := by
  have Z (k : G) : F (D f g) (N f g) t (D f g * f k) = 0 := by
    have e := h.odd (g*k)
    rw [mul_inv_rev, map_mul f k⁻¹] at e
    have v := h.right nil (f k⁻¹ * f g⁻¹)
    rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one] at v
    rw [← v,← h.odd k] at e
    have u : D f g * f k = f (g*k) - f k := by rw [D,sub_mul,one_mul,map_mul]
    rw [u]
    have eq := sub_eq_zero.mpr e
    unfold F at *
    convert eq using 1
    noncomm_ring
  intro r
  have e : F (D f g) (N f g) t (D f g * r) = 0 := by
    apply sp (fun s => F (D f g) (N f g) t (D f g*s) = 0) _ _ Z
    · simp only [F,mul_zero,zero_mul,sub_zero]
    · intro a b ha hb
      have l : F (D f g) (N f g) t (D f g*(a+b)) =
          F (D f g) (N f g) t (D f g*a) + F (D f g) (N f g) t (D f g*b) := by
        unfold F
        noncomm_ring
      rw [l,ha,hb,add_zero]
  simpa only [F,mul_sub,sub_mul,sub_eq_zero,mul_assoc,sq] using e

theorem Tests.row [CharP R 5] {c : G} (p : PrimeTest R) (sp : Spans f)
    (five : ∀ a, f a ^ 5 = 1) (hg : Tests f t g)
    (hc : Tests f t c) (hu : Tests f t (g*c*g⁻¹))
    (nz : N f g ≠ 0) :
    (t * f g - f g * t) * N f c = 0 := by
  have h (a : G) : D f a ^ 5 = 0 := diff5 _ (five a)
  exact (hg.mid (h _) sp).row p (hc.mid (h _) sp) (hu.mid (h _) sp) nz (h g)


/-- The right ideals of the chosen norms separate this image.
For a module on which their images span this holds automatically. -/
def Cover (f : G →* R) (S : Set G) : Prop :=
  ∀ r : R, (∀ c ∈ S, r * N f c = 0) → r = 0

theorem Tests.cover [CharP R 5] (p : PrimeTest R) (sp : Spans f)
    (five : ∀ a, f a ^ 5 = 1) (hg : Tests f t g) (nz : N f g ≠ 0)
    (S : Set G) (cov : Cover f S)
    (rows : ∀ c ∈ S, Tests f t c ∧ Tests f t (g*c*g⁻¹)) :
    Commute t (f g) := by
  apply sub_eq_zero.mp
  apply cov
  intro c hc
  exact hg.row p sp five (rows c hc).1 (rows c hc).2 nz

theorem class_cover (p : PrimeTest R) (sp : Spans f) (nz : N f g ≠ 0) :
    Cover f {c | ∃ k, c = k*g*k⁻¹} := by
  intro r hr
  apply (p _ _ ?_).resolve_right nz
  apply sp (fun a => r*a*N f g = 0)
  · rw [mul_zero,zero_mul]
  · intro a b ha hb
    rw [mul_add,add_mul,ha,hb,add_zero]
  · intro k
    have e := congrArg (· * f k) (hr (k*g*k⁻¹) ⟨k,rfl⟩)
    rw [← ct_N,ct,mul_assoc,mul_assoc,mul_assoc,← map_mul,inv_mul_cancel,
        map_one,mul_one,zero_mul] at e
    simpa only [mul_assoc] using e

theorem fixed_class [CharP R 5] (p : PrimeTest R) (sp : Spans f)
    (five : ∀ a, f a ^ 5 = 1) (nz : N f g ≠ 0)
    (h : ∀ k, Tests f t (k*g*k⁻¹)) (k : G) : Commute t (f (k*g*k⁻¹)) := by
  have n : N f (k*g*k⁻¹) ≠ 0 := by
    intro z
    apply nz
    rw [← ct_N] at z
    rw [← ct_inv f k⁻¹ (N f g),inv_inv,z,ct,mul_zero,zero_mul]
  apply (h k).cover p sp five n _ (class_cover p sp nz)
  rintro c ⟨l,rfl⟩
  refine ⟨h l,?_⟩
  simpa only [mul_inv_rev,inv_inv,mul_assoc] using h (k*g*k⁻¹*l)

#print axioms Tests.right
#print axioms Tests.mid
#print axioms Tests.row
#print axioms Tests.cover
#print axioms class_cover
#print axioms fixed_class

end Burnside5.Burnside.Corner
