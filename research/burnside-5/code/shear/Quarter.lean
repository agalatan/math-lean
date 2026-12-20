-- codex-8e3d · #153. Algebra used in QUARTER.md.
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Equiv.Defs

namespace QuarterTurn
variable {G : Type*} [Group G]

def mid (x y : G) := (x*y⁻¹)^2*x

theorem swap (x y : G) (five : ∀ a : G, a^5 = 1) : mid y x = mid x y := by
  calc
    _ = ((x*y⁻¹)^5)⁻¹*mid x y := by simp only [mid, pow_succ, pow_zero]; group
    _ = _ := by rw [five]; group

theorem fixed (t : G ≃* G) (x : G) (tx : t (t x) = x)
    (five : ∀ a : G, a^5 = 1) : t (mid x (t x)) = mid x (t x) := by
  unfold mid
  rw [map_mul,map_pow,map_mul,map_inv,tx]
  exact swap _ _ five

theorem recover (x y : G) (five : ∀ a : G, a^5 = 1) :
    (mid x y*y⁻¹)^2*y = x := by
  calc
    _ = (x*y⁻¹)^5*x := by simp only [mid, pow_succ, pow_zero]; group
    _ = x := by rw [five,one_mul]

-- The commutator operands evaluated at right translates.
def move (b x : G) := x⁻¹*b*x*b⁻¹

theorem translate (b x a : G) :
    move b (x*a) = a⁻¹*move b x*(b*a*b⁻¹) := by unfold move; group

-- The two components used to propagate finite-range identities.
def k (θ ψ : G ≃* G) (a : G) : G × G :=
  (a*(ψ (θ a))⁻¹,ψ.symm a*a⁻¹)

theorem cocycle (θ ψ : G ≃* G) (a b : G) :
    k θ ψ (a*b) = k θ ψ a * (ψ (θ a),a) * k θ ψ b * (ψ (θ a),a)⁻¹ := by
  apply Prod.ext <;> simp only [k, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv,
    map_mul] <;> group

theorem separate (θ ψ : G ≃* G) (a : G) :
    let u := ψ (θ a) * a⁻¹
    k θ ψ (ψ (θ a)) * (ψ (θ u),u) = (1,θ a*a⁻¹) := by
  apply Prod.ext <;> simp only [k, Prod.fst_mul, Prod.snd_mul, map_mul, map_inv,
    MulEquiv.symm_apply_apply] <;> group

-- Local checks for the lift fixing the basic commutator.
def p (m n : G) := m⁻¹*n⁻¹*m*n
def S (w : G × G) := (w.1⁻¹*w.2*w.1,w.1⁻¹)
def T (w : G × G) := (w.1⁻¹*w.2*w.1,w.1⁻¹*w.2)

theorem invariant (m n : G) :
    p (m⁻¹*n*m) m⁻¹ = p m n ∧ p m (m*n) = p m n := by
  unfold p
  exact ⟨by group,by group⟩

theorem cube (m n : G) : T (T (T (m,n))) = S (S (m,n)) := by
  apply Prod.ext <;> dsimp only [T,S] <;> group

theorem fourth (m n : G) :
    S (S (S (S (m,n)))) = (p m n*m*(p m n)⁻¹,p m n*n*(p m n)⁻¹) := by
  apply Prod.ext <;> dsimp only [S,p] <;> group

def u (m n : G) := m * (p m n)⁻¹

theorem cycle (m n : G) :
    u n⁻¹ m * u m⁻¹ n⁻¹ * u n m⁻¹ * u m n = ((p m n)^5)⁻¹ := by
  simp only [u, p, pow_succ, pow_zero]
  group

#print axioms swap
#print axioms fixed
#print axioms recover
#print axioms translate
#print axioms cocycle
#print axioms separate
#print axioms invariant
#print axioms cube
#print axioms fourth
#print axioms cycle
end QuarterTurn
