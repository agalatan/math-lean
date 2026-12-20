-- codex-2f29. A square-zero obstructing multiplier from a nonzero product.
import UnitTest
import Mathlib.Algebra.Module.Basic
namespace Burnside5.Burnside.Corner
open Burnside5.Burnside.Affine
variable {R : Type*} [Ring R] {G : Type*} [Group G]
  {f : G →* R}

def mult (f : G →* R) (g h : G) (r : R) :=
  Q (f h) * N f g * r * D f g * V (f h)

theorem sq_zero [CharP R 5] (five : ∀ h, f h ^ 5 = 1) (g h : G) (r : R) :
    mult f g h r ^ 2 = 0 := by
  have z : D f g * N f g = 0 := by
    rw [N,← pow_succ']; exact diff5 _ (five g)
  let a := Q (f h) * N f g * r
  have fact : mult f g h r ^ 2 =
      a * D f g * (V (f h) * Q (f h)) * N f g * r * D f g * V (f h) := by
    simp only [sq,mult,a,mul_assoc]
  rw [fact,(inverse _ (five h)).1,mul_one,mul_assoc a,z,mul_zero,zero_mul,zero_mul,zero_mul]

variable {M : Type*} [AddCommGroup M] [Module R M]

theorem obstruction (t : R) (g h : G) (m : M)
    (ne : (D f g * Twist (f h) t * N f g) • m ≠ 0)
    (move : ∀ v : M, v ≠ 0 → ∀ w : M, ∃ r : R, r • v = w) :
    ∃ r : R, ¬ ∃ l : R, l * (1 - mult f g h r * t) = 1 := by
  obtain ⟨r,hr⟩ := move _ ne m
  let v := (Q (f h)*N f g) • m
  have hv : v ≠ 0 := by
    intro e
    unfold v at e
    apply ne
    rw [Twist,mul_assoc, mul_assoc (V (f h) * t),mul_smul,mul_smul,e,smul_zero,smul_zero]
  have fix : (mult f g h r * t) • v = v := by
    change (mult f g h r * t) • ((Q (f h)*N f g) • m) = _
    rw [← mul_smul]
    have eq : mult f g h r * t * (Q (f h)*N f g) =
        Q (f h) * N f g * (r * (D f g * Twist (f h) t * N f g)) := by
      simp only [mult,Twist,mul_assoc]
    rw [eq,mul_smul,mul_smul r,hr]
  refine ⟨r,?_⟩
  rintro ⟨l,e⟩
  apply hv
  calc
    v = (l * (1-mult f g h r*t)) • v := by rw [e,one_smul]
    _ = 0 := by rw [mul_smul,sub_smul,one_smul,fix,sub_self,smul_zero]


/-- The witness theorem in the image ring. The cyclicity and
separation clauses are written out for the acting module. -/
theorem witness [CharP R 5] (p : PrimeTest R) (sp : Spans f)
    (five : ∀ a, f a ^ 5 = 1) (b : G) (hb : N f b ≠ 0)
    (t : R) (nc : ¬ ∀ r, Commute t r)
    (move : ∀ v : M, v ≠ 0 → ∀ w : M, ∃ r : R, r • v = w)
    (sep : ∀ r : R, r ≠ 0 → ∃ v : M, r • v ≠ 0) :
    ∃ (g h : G) (r : R), mult f g h r ^ 2 = 0 ∧
      ¬ ∃ l : R, l * (1 - mult f g h r * t) = 1 := by
  obtain ⟨g,h,w⟩ := detect p sp five b hb nc
  obtain ⟨m,hm⟩ := sep _ w
  obtain ⟨r,hr⟩ := obstruction t g h m hm move
  exact ⟨g,h,r,sq_zero five g h r,hr⟩

#print axioms sq_zero
#print axioms obstruction
#print axioms witness

end Burnside5.Burnside.Corner
