-- Burnside5/Pentagon/Heisenberg.lean
import Burnside5.Pentagon.Identity
import Burnside5.Pentagon.Plane

namespace Burnside5

/-! Two norm equations force the commutator of the two residual generators
to be central in every quotient which kills the three generators of K. -/
namespace Pentagon.Plane
variable {G L H : Type*} [Group G] [Group L] [Group H] {π : G →* L} {a b s : G}

def chunk (j : ℤ) (p q d : G) := p*q⁻¹*(q*d⁻¹)*(p*q⁻¹)^j

def rel (j : ℤ) (p q d z r : G) :=
  chunk j p q d * chunk j d z r * chunk j r p q * chunk j q d z * chunk j z r p

theorem chunk_map (j : ℤ) (f : G →* H) (p q d : G) :
    f (chunk j p q d) = chunk j (f p) (f q) (f d) := by
  simp only [chunk,map_mul,map_inv,map_zpow]

theorem rel_map (j : ℤ) (f : G →* H) (p q d z r : G) :
    f (rel j p q d z r) = rel j (f p) (f q) (f d) (f z) (f r) := by
  simp only [rel,map_mul,chunk_map]

theorem rel_valid (h : Cover π a b s) (j : ℤ) :
    rel j (u a s 0) (u a s 1) (u a s 2) (u a s 3) (u a s 4) = 1 := by
  let w := (a^(2:ℤ))⁻¹
  have E : w^5=1 := by
    apply h.ker
    simp [w,h.proj_a]
  have F : (chunk j (u a s 0) (u a s 1) (u a s 2) * w)^5 = 1 := by
    apply h.ker
    simp [chunk,w,map_zpow,proj_u h,h.proj_a]
  have e0 : MulAut.conj w (u a s 0) = u a s 2 := shift 0 2
  have e1 : MulAut.conj w (u a s 1) = u a s 3 := shift 1 2
  have e2 : MulAut.conj w (u a s 2) = u a s 4 := shift 2 2
  have e3 : MulAut.conj w (u a s 3) = u a s 0 := (shift 3 2).trans (u_period h 0)
  have e4 : MulAut.conj w (u a s 4) = u a s 1 := (shift 4 2).trans (u_period h 1)
  unfold rel
  rw [← expand5 _ _ _ _ _ w E]
  · exact F
  all_goals simp only [chunk,map_mul,map_inv,map_zpow,e0,e1,e2,e3,e4]

set_option maxHeartbeats 1200000 in
theorem commute_rel {x y : H} (h : ∀ j : ℤ, rel j x x 1 y 1 = 1) :
    Commute (Z x y) x ∧ Commute (Z x y) y := by
  constructor
  · have t : Z x y * x * (x * Z x y)⁻¹ = Z x y * rel (-1) x x 1 y 1 * (Z x y)⁻¹ := by
      simp only [rel,chunk,zpow_neg,zpow_one,Z,mul_one,one_mul,inv_one]
      group
    rw [h,mul_one,mul_inv_cancel] at t
    exact mul_inv_eq_one.mp t
  · let k := x*y*x⁻¹*y
    have t : Z x y * y * (y * Z x y)⁻¹ = k * rel 1 x x 1 y 1 * k⁻¹ := by
      simp only [rel,chunk,zpow_one,Z,k,mul_one,one_mul,inv_one]
      group
    rw [h,mul_one,mul_inv_cancel] at t
    exact mul_inv_eq_one.mp t

def P (a s : G) : U a s := ⟨u a s 0,Subgroup.subset_closure (by simp)⟩
def Q (a s : G) : U a s := ⟨u a s 1,Subgroup.subset_closure (by simp)⟩
def D (a s : G) : U a s := ⟨u a s 2,Subgroup.subset_closure (by simp)⟩
def T (a s : G) : U a s := ⟨u a s 3,Subgroup.subset_closure (by simp)⟩
def R (a s : G) : U a s := ⟨u a s 4,Subgroup.subset_closure (by simp)⟩

theorem class_two (h : Cover π a b s) (f : U a s →* H)
    (hf : (K a s).subgroupOf (U a s) ≤ f.ker) :
    Commute (Z (f (P a s)) (f (T a s))) (f (P a s)) ∧
    Commute (Z (f (P a s)) (f (T a s))) (f (T a s)) := by
  have tD : f (D a s) = 1 := hf (show u a s 2 ∈ K a s from Subgroup.subset_closure (by simp))
  have tR : f (R a s) = 1 := hf (show u a s 4 ∈ K a s from Subgroup.subset_closure (by simp))
  have tQ : f (P a s * (Q a s)⁻¹) = 1 := hf (show u a s 0 * (u a s 1)⁻¹ ∈ K a s
    from Subgroup.subset_closure (by simp))
  rw [map_mul,map_inv,mul_inv_eq_one] at tQ
  apply commute_rel
  intro j
  have E : rel j (P a s) (Q a s) (D a s) (T a s) (R a s) = 1 :=
    Subtype.ext (rel_valid h j)
  have W := congrArg f E
  rwa [rel_map,tD,tR,← tQ,map_one] at W

end Pentagon.Plane

end Burnside5
