-- codex-8e3d, #147. Local group identities in TWOCOPY.md.
import Mathlib.Tactic.Group

namespace BurnsideTwoCopy
variable {G : Type*} [Group G]

def cj (x y : G) := y⁻¹*x*y
def cm (x y : G) := x⁻¹ * cj x y
def A (m n : G) := cm m ((cj m n)^2)
def B (m n : G) := cm (cj m (n^2))⁻¹ ((cj m n)^2)⁻¹
def D (m n : G) := (B m n)⁻¹ * A m n
def h (m n : G) := n⁻¹*m^2*n⁻¹*m
def u (m n : G) := m⁻¹*n*m*n*m⁻¹*n⁻¹*m*m*n⁻¹*m⁻¹*m⁻¹*n⁻¹*m
def v (m n : G) := n*m⁻¹*m⁻¹*n⁻¹*m⁻¹*n*n*m⁻¹*n⁻¹*n⁻¹*m⁻¹*m⁻¹*n⁻¹*m

theorem relative (m n : G) :
    u m n * (v m n)⁻¹ * cj (D m n) (h m n) = m⁻¹*n*m^5*n⁻¹*m := by
  simp only [u,v,D,h,A,B,cm,cj,pow_succ,pow_zero]
  group

theorem correction (m n i : G) (five : m^5 = 1) :
    cj i (u m n) * (cj i (v m n))⁻¹ = cj (cm i⁻¹ (cj (D m n) (h m n))) (u m n) := by
  have eq : cj (D m n) (h m n) = v m n * (u m n)⁻¹ := by
    have e := relative m n
    rw [five] at e
    have he := congrArg (fun z ↦ v m n * (u m n)⁻¹ * z) e
    convert he using 1 <;> group
  rw [eq]
  unfold cm cj
  group

theorem rootSplit (p q : G) (j : ℕ) :
    p⁻¹ * ((p*q)^j*p) = (q*p)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_succ,← ih]
    group

theorem variation (i u v s : G) :
    let q := u*v⁻¹
    (cj i (cj q s * v) * (cj i v)⁻¹) * (cj i u * (cj i v)⁻¹)⁻¹ =
    cj (cj i u) (cj (cm q s) v) * (cj i u)⁻¹ := by
  dsimp only [cm,cj]
  group

theorem cocycle (x y z : G) :
    cj x (y*z) * x⁻¹ = cj (cj x y * x⁻¹) z * (cj x z * x⁻¹) := by
  unfold cj
  group

#print axioms relative
#print axioms correction
#print axioms rootSplit
#print axioms variation
#print axioms cocycle
end BurnsideTwoCopy
