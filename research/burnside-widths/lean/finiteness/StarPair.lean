-- StarPair.lean
import StarLiteral

/-! Each star is a product of two commutators in its own orbit subgroup. -/
namespace OppositeStars
variable {G : Type*} [Group G]

def two (a b c d : G) := act (comm b a) (c*d) * comm d (a*c)

theorem compression (o a b c d : G) (hp : o*a*b*c*d=1) :
    o*b*d*a*c = two a b c d := by
  calc
    _ = (o*a*b*c*d) * two a b c d := by unfold two act comm; group
    _ = _ := by rw [hp,one_mul]

theorem two_iff (a b c d : G) :
    two a b c d = 1 ↔ act (comm b a) (c*d) = comm (a*c) d := by
  rw [two,mul_eq_one_iff_eq_inv,show (comm d (a*c))⁻¹ = comm (a*c) d by unfold comm; group]

def plus (v t : G) := two (row v t 1) (row v t 2) (row v t 3) (row v t 4)
def minus (v t : G) := two (row v t 4) (row v t 3) (row v t 2) (row v t 1)

theorem star_plus (v t : G) (ht : t^5 = 1) (hp : (v*t)^5 = 1) :
    (v*t^2)^5 = plus v t := by
  rw [posPow _ _ ht 2]
  rw [←pow_one t,posPow _ _ (by simpa using ht) 1] at hp
  exact compression _ _ _ _ _ hp

theorem star_minus (v t : G) (ht : t^5 = 1) (hm : (v*t^4)^5 = 1) :
    (v*t^3)^5 = minus v t := by
  rw [posPow _ _ ht 3]
  rw [posPow _ _ ht 4] at hm
  exact compression _ _ _ _ _ hm
end OppositeStars

namespace Pentagon.StarCover
open OppositeStars
variable {G K : Type*} [Group G] [Group K] {π : G →* K} {a b s : G}

def base (a b s : G) := u a s 4 * (b⁻¹)^2 * (u a s 2)⁻¹

theorem compress_both (h : Cover π a b s) :
    a⁻¹ * Literal.J2 a b * a = plus (base a b s) (u a s 2) ∧
    offset a b * L47 a b * (offset a b)⁻¹ = minus (base a b s) (u a s 2) := by
  have e1 : base a b s * u a s 2 = u a s 4 * (b⁻¹)^2 := by unfold base; group
  have e2 : base a b s * (u a s 2)^2 = u a s 4 * (b⁻¹)^2 * u a s 2 := by unfold base; group
  have e3 : base a b s * (u a s 2)^3 = u a s 4 * (b⁻¹)^2 * (u a s 2)^2 := by unfold base; group
  have e4 : base a b s * (u a s 2)^4 = u a s 4 * (b⁻¹)^2 * (u a s 2)^3 := by unfold base; group
  constructor
  · rw [rotated h,← e2]
    exact star_plus _ _ (u_torsion h.toShear 2) (by rw [e1,norm_one h])
  · rw [← literal_rotate h,← e3]
    exact star_minus _ _ (u_torsion h.toShear 2) (by rw [e4,norm_four h])
end Pentagon.StarCover

namespace Pentagon.Realization
open StarCover OppositeStars
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem literal_compression :
    a⁻¹ * incl (Literal.J2 x y) * a = plus (base a b s) (u a s 2) ∧
    offset a b * incl (L47 x y) * (offset a b)⁻¹ = minus (base a b s) (u a s 2) := by
  simpa only [Literal.J2,L47,map_mul,map_inv] using compress_both cover

theorem signed_iff :
    let p := row (base a b s) (u a s 2)
    Literal.J2 x y = 1 ↔ act (comm (p 2) (p 1)) (p 3 * p 4) = comm (p 1 * p 3) (p 4) := by
  dsimp only
  rw [← two_iff, ← plus, ← literal_compression.1]
  rw [show a⁻¹ * incl (Literal.J2 x y) * a = MulAut.conj a⁻¹ (incl (Literal.J2 x y)) by
    rw [MulAut.conj_apply, inv_inv],map_eq_one_iff _ (MulAut.conj a⁻¹).injective,
    map_eq_one_iff incl (show Function.Injective incl from SemidirectProduct.inl_injective)]

#print axioms literal_compression
#print axioms signed_iff
end Pentagon.Realization
