-- gemini-6135, #567
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PositiveGapAndCentralizerFrontier

/-!
Machine-checked Lean 4 formalization for `research/burnside-frontier` (#567):

1. **Exact `GL₃(ℤ[ζ₅])` Representation of `G₃` Proving `ord_{G₃}(J₂) = ∞`
   (`g3_mat3_fifth_power_laws`, `g3_mat3_extra_length4_laws`, `g3_mat3_j2_cayley_hamilton`,
   `g3_mat3_j2_pow_ne_one`, `g3_j2_infinite_order_quotient`):**
   - Resolves the minimal dimension above the `BF15` `2 × 2` `PGL₂` collapse (`d = 2` impossible,
     `d = 3` sharp): using the non-consecutive, projectively conjugate cyclotomic spectra
     `{1, ζ₅, ζ₅³}` and `{1, ζ₅², ζ₅³}` (`{0, 1, 3} + 2 ≡ {0, 2, 3} (mod 5)`, so `ζ₅² U₃` and `Ṽ₃`
     share the same spectrum in `SL₃`), defines explicit `3 × 3` invertible matrices
     `mat3U, mat3V ∈ GL₃(ℤ[ζ₅])` (unitary `U(3, 0)` at `ζ₅ ↦ e^{2πi/5}` after diagonal rescaling,
     complex-hyperbolic `U(2, 1)` at `ζ₅ ↦ e^{4πi/5}`).
   - Verifies in the Lean 4 kernel (`decide +kernel`, zero `native_decide`) that every freely
     reduced word of length `≤ 3` (`52` words covering all `12` `{rotation, inverse}` / `8`
     primitive root orbits of `G₃`), plus the length-`4` words `[a, b]`, `a b a b`, and
     `a b⁻¹ a b⁻¹`, maps to a fifth root of `I₃`.
   - Verifies Cayley–Hamilton `M³ - T M² + T M - I₃ = 0` on `M = ρ₃(J₂)` with exact trace
     `T = 72003 + 44500 (ζ₅² + ζ₅³) = 27503 + 44500 θ` (`θ = 1 + ζ₅² + ζ₅³`, `θ² = θ + 1`),
     proves by Chebyshev trace recurrence in `ℤ[θ]` that `(tr₃(Mⁿ)).c₀ ≥ 72003 > 3 = (tr₃(I₃)).c₀`
     for all `n ≥ 1`, and concludes in `g3_j2_infinite_order_quotient` that `J₂` has infinite order
     in every group `G` equipped with a homomorphism `π : G →* GL3Z5` sending `(a, b) ↦ (gl3U, gl3V)`
     (applied on paper to `G₃` and `G₃ / ⟨⟨[a, b]⁵, (abab)⁵, (ab⁻¹ab⁻¹)⁵⟩⟩` via the presentation
     universal property).

2. **Exact `GL₆(ℤ[ζ₅])` Characteristic-Zero Lift of `G₄` Proving `ord_{G₄}(J₂) = ∞`
   (`g4_mat6_fifth_power_laws`, `g4_mat6_j2_eval`, `g4_mat6_j2_pow_ne_one`,
   `g4_j2_infinite_order_quotient`):**
   - Formalizes in Lean 4 the `6 × 6` affine-monomial representation `Φ₆` in `GL₆(ℤ[ζ₅])`
     (cf. the `ℤ[ζ₅]⁵` affine models of `Cut.md` §1 and `DerivedFive.md` §1; reducing `ζ₅ ↦ 3 (mod 11)`
     produces a finite affine-`H₃(𝔽₅)` image in `GL₆(𝔽₁₁)` where `5(1 - 3⁴) ≡ 7 ≠ 0 (mod 11)` gives
     `J₂` finite order `11`).
   - Verifies in the Lean 4 kernel (`decide +kernel`, zero `native_decide`) that every freely
     reduced word of length `≤ 4` (`160` words covering all `25` `{rotation, inverse}` / `17`
     primitive root orbits of `G₄`) satisfies `Φ₆(w)⁵ = I₆`, while
     `Φ₆(J₂) = I₆ + (10 + 5 ζ₅ + 5 ζ₅² + 5 ζ₅³) E₄,₅`, proving `Φ₆(J₂)ⁿ ≠ I₆` for all `n ≥ 1` and
     hence infinite order of `J₂` in any group `G` equipped with `π : G →* GL6Z5` sending
     `(a, b) ↦ (gl6A, gl6B)` (applied on paper to `G₄` via the presentation universal property).

3. **Sufficient Reciprocal `SO₅` Two-Trace Fifth-Root Criterion & Monomial Coboundary Injectivity
   (`so5_reciprocal_two_traces_give_fifth_roots`, `monomial_nontrivial_coboundary_injective`):**
   - Proves over every commutative ring `R` with `2` regular the sufficient condition that any monic
     degree-`5` reciprocal polynomial `(t - 1)(t⁴ - c₁ t³ + c₂ t² - c₁ t + 1)` with vanishing
     power-sum traces `1 + c₁ = 0` and `1 + c₁² - 2 c₂ = 0` equals `t⁵ - 1` identically (uniform
     fifth-root spectrum; not necessary for `M⁵ = I₅`, e.g. `M = I₅`).
   - Proves the finite-index monomial coboundary injectivity lemma certifying that on an induced
     monomial module `Ind_B^Q(χ)` from `B ◁ Q` where every coset `u` admits `b_u` fixing `u` with
     `1 - ph b_u u` regular, any vector `v` invariant on a monoid generating set `S` of `Q` vanishes
     (`dim B¹(Q, Ind_B^Q(χ)) = [Q : B]`).
-/

namespace BurnsideFrontier

/-! ## Section 1: Exact Cyclotomic Integer Ring `ℤ[ζ₅]` and Subring `ℤ[θ]` (`θ² = θ + 1`) -/

/-- Exact representation of `ℤ[ζ₅] = ℤ[X]/(1 + X + X² + X³ + X⁴)` in basis `(1, ζ₅, ζ₅², ζ₅³)`. -/
structure Zeta5Int where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq, Repr

namespace Zeta5Int

def zero : Zeta5Int := ⟨0, 0, 0, 0⟩
def one : Zeta5Int := ⟨1, 0, 0, 0⟩
def zeta : Zeta5Int := ⟨0, 1, 0, 0⟩
def zeta2 : Zeta5Int := ⟨0, 0, 1, 0⟩
def zeta3 : Zeta5Int := ⟨0, 0, 0, 1⟩
def zeta4 : Zeta5Int := ⟨-1, -1, -1, -1⟩
/-- `φ⁻¹ = ζ₅ + ζ₅⁴ = -1 - ζ₅² - ζ₅³`. -/
def invPhi : Zeta5Int := ⟨-1, 0, -1, -1⟩

def add (x y : Zeta5Int) : Zeta5Int :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩

def neg (x : Zeta5Int) : Zeta5Int :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩

def sub (x y : Zeta5Int) : Zeta5Int :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩

/-- Multiplication using `ζ₅⁴ = -1 - ζ₅ - ζ₅² - ζ₅³`, `ζ₅⁵ = 1`, `ζ₅⁶ = ζ₅`. -/
def mul (x y : Zeta5Int) : Zeta5Int :=
  let d0 := x.c0 * y.c0
  let d1 := x.c0 * y.c1 + x.c1 * y.c0
  let d2 := x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0
  let d3 := x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0
  let d4 := x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1
  let d5 := x.c2 * y.c3 + x.c3 * y.c2
  let d6 := x.c3 * y.c3
  ⟨d0 + d5 - d4, d1 + d6 - d4, d2 - d4, d3 - d4⟩

def ofInt (n : Int) : Zeta5Int := ⟨n, 0, 0, 0⟩

@[ext]
lemma ext {x y : Zeta5Int} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; simp_all

instance : Zero Zeta5Int := ⟨zero⟩
instance : One Zeta5Int := ⟨one⟩
instance : Add Zeta5Int := ⟨add⟩
instance : Neg Zeta5Int := ⟨neg⟩
instance : Sub Zeta5Int := ⟨sub⟩
instance : Mul Zeta5Int := ⟨mul⟩

@[simp] lemma zero_c0 : (0 : Zeta5Int).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : Zeta5Int).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : Zeta5Int).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : Zeta5Int).c3 = 0 := rfl

@[simp] lemma one_c0 : (1 : Zeta5Int).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : Zeta5Int).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : Zeta5Int).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : Zeta5Int).c3 = 0 := rfl

@[simp] lemma add_c0 (x y : Zeta5Int) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : Zeta5Int) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : Zeta5Int) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma add_c3 (x y : Zeta5Int) : (x + y).c3 = x.c3 + y.c3 := rfl

@[simp] lemma neg_c0 (x : Zeta5Int) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : Zeta5Int) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 (x : Zeta5Int) : (-x).c2 = -x.c2 := rfl
@[simp] lemma neg_c3 (x : Zeta5Int) : (-x).c3 = -x.c3 := rfl

@[simp] lemma sub_c0 (x y : Zeta5Int) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 (x y : Zeta5Int) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma sub_c2 (x y : Zeta5Int) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma sub_c3 (x y : Zeta5Int) : (x - y).c3 = x.c3 - y.c3 := rfl

@[simp] lemma mul_c0 (x y : Zeta5Int) :
    (x * y).c0 = x.c0 * y.c0 + (x.c2 * y.c3 + x.c3 * y.c2) -
      (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) := rfl
@[simp] lemma mul_c1 (x y : Zeta5Int) :
    (x * y).c1 = (x.c0 * y.c1 + x.c1 * y.c0) + x.c3 * y.c3 -
      (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) := rfl
@[simp] lemma mul_c2 (x y : Zeta5Int) :
    (x * y).c2 = (x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0) -
      (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) := rfl
@[simp] lemma mul_c3 (x y : Zeta5Int) :
    (x * y).c3 = (x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0) -
      (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) := rfl

@[simp] lemma ofInt_c0 (n : Int) : (ofInt n).c0 = n := rfl
@[simp] lemma ofInt_c1 (n : Int) : (ofInt n).c1 = 0 := rfl
@[simp] lemma ofInt_c2 (n : Int) : (ofInt n).c2 = 0 := rfl
@[simp] lemma ofInt_c3 (n : Int) : (ofInt n).c3 = 0 := rfl

instance : CommRing Zeta5Int where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

end Zeta5Int

/-- Golden-ratio subring `ℤ[θ]` (`θ² = θ + 1`) mapped into `Zeta5Int` via `θ ↦ 1 + ζ₅² + ζ₅³`. -/
structure ZTheta where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZTheta

def embed (x : ZTheta) : Zeta5Int :=
  ⟨x.a + x.b, 0, x.b, x.b⟩

def add (x y : ZTheta) : ZTheta := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZTheta) : ZTheta := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZTheta) : ZTheta :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

lemma embed_add (x y : ZTheta) : embed (add x y) = embed x + embed y := by
  ext <;> simp [embed, add]; ring

lemma embed_sub (x y : ZTheta) : embed (sub x y) = embed x - embed y := by
  ext <;> simp [embed, sub]; ring

lemma embed_mul (x y : ZTheta) : embed (mul x y) = embed x * embed y := by
  ext <;> simp [embed, mul] <;> ring

end ZTheta

/-! ## Section 2: `3 × 3` Matrices over `ℤ[ζ₅]` and Infinite Order of `J₂` in `G₃` -/

abbrev Mat3Z5 := Fin 3 → Fin 3 → Zeta5Int

def mat3Id : Mat3Z5 := fun i j => if i = j then 1 else 0

def mat3Zero : Mat3Z5 := fun _ _ => 0

def mat3Add (A B : Mat3Z5) : Mat3Z5 := fun i j => A i j + B i j

def mat3Sub (A B : Mat3Z5) : Mat3Z5 := fun i j => A i j - B i j

def mat3Scale (s : Zeta5Int) (A : Mat3Z5) : Mat3Z5 := fun i j => s * A i j

def mat3Mul (A B : Mat3Z5) : Mat3Z5 :=
  fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

def mat3Pow (A : Mat3Z5) : Nat → Mat3Z5
  | 0 => mat3Id
  | n + 1 => mat3Mul (mat3Pow A n) A

def mat3Tr (A : Mat3Z5) : Zeta5Int := A 0 0 + A 1 1 + A 2 2

/-- Purely computable kernel-reducible Boolean equality on `Mat3Z5`. -/
def mat3Eq (A B : Mat3Z5) : Bool :=
  (List.finRange 3).all fun i => (List.finRange 3).all fun j => decide (A i j = B i j)

lemma mat3Eq_iff (A B : Mat3Z5) : mat3Eq A B = true ↔ A = B := by
  constructor
  · intro h
    funext i j
    have hi : i ∈ List.finRange 3 := List.mem_finRange i
    have hj : j ∈ List.finRange 3 := List.mem_finRange j
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i hi) j hj)
  · rintro rfl
    unfold mat3Eq
    rw [List.all_eq_true]
    intro i _
    rw [List.all_eq_true]
    intro j _
    exact decide_eq_true rfl

lemma mat3Mul_assoc (A B C : Mat3Z5) :
    mat3Mul (mat3Mul A B) C = mat3Mul A (mat3Mul B C) := by
  funext i j; dsimp [mat3Mul]; ring

lemma mat3Mul_id_right (A : Mat3Z5) : mat3Mul A mat3Id = A := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [mat3Mul, mat3Id]

lemma mat3Mul_id_left (A : Mat3Z5) : mat3Mul mat3Id A = A := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [mat3Mul, mat3Id]

lemma mat3Sub_mul (A B C : Mat3Z5) :
    mat3Mul (mat3Sub A B) C = mat3Sub (mat3Mul A C) (mat3Mul B C) := by
  funext i j; dsimp [mat3Mul, mat3Sub]; ring

lemma mat3Add_mul (A B C : Mat3Z5) :
    mat3Mul (mat3Add A B) C = mat3Add (mat3Mul A C) (mat3Mul B C) := by
  funext i j; dsimp [mat3Mul, mat3Add]; ring

lemma mat3Scale_mul (s : Zeta5Int) (A B : Mat3Z5) :
    mat3Mul (mat3Scale s A) B = mat3Scale s (mat3Mul A B) := by
  funext i j; dsimp [mat3Mul, mat3Scale]; ring

lemma mat3Tr_add (A B : Mat3Z5) : mat3Tr (mat3Add A B) = mat3Tr A + mat3Tr B := by
  dsimp [mat3Tr, mat3Add]; ring

lemma mat3Tr_sub (A B : Mat3Z5) : mat3Tr (mat3Sub A B) = mat3Tr A - mat3Tr B := by
  dsimp [mat3Tr, mat3Sub]; ring

lemma mat3Tr_scale (s : Zeta5Int) (A : Mat3Z5) : mat3Tr (mat3Scale s A) = s * mat3Tr A := by
  dsimp [mat3Tr, mat3Scale]; ring

lemma mat3Pow_add_one (A : Mat3Z5) (k : Nat) :
    mat3Pow A (k + 1) = mat3Mul (mat3Pow A k) A := rfl

lemma mat3Mul_self_pow (A : Mat3Z5) : ∀ k : Nat,
    mat3Mul A (mat3Pow A k) = mat3Pow A (k + 1)
  | 0 => by simp [mat3Pow, mat3Mul_id_left, mat3Mul_id_right]
  | k + 1 => by
      rw [mat3Pow_add_one, ← mat3Mul_assoc, mat3Mul_self_pow A k]
      rfl

lemma mat3Mul_pow_comm (A : Mat3Z5) : ∀ k n : Nat,
    mat3Mul (mat3Pow A k) (mat3Pow A n) = mat3Pow A (k + n)
  | k, 0 => by simp [mat3Pow, mat3Mul_id_right]
  | k, n + 1 => by
      rw [mat3Pow_add_one, ← mat3Mul_assoc, mat3Mul_pow_comm A k n, ← Nat.add_assoc]
      rfl

/-- `U₃ = diag(1, ζ₅, ζ₅³)` with non-consecutive spectrum `{0, 1, 3} ⊂ ℤ/5ℤ`. -/
def mat3U : Mat3Z5
  | 0, 0 => 1
  | 1, 1 => Zeta5Int.zeta
  | 2, 2 => Zeta5Int.zeta3
  | _, _ => 0

/-- `Ṽ₃ ∈ SL₃(ℤ[ζ₅])` with spectrum `{1, ζ₅², ζ₅³}` (`{0, 2, 3} ⊂ ℤ/5ℤ`). -/
def mat3V : Mat3Z5
  | 0, 1 => 1
  | 1, 0 => Zeta5Int.invPhi
  | 1, 2 => 1
  | 2, 0 => Zeta5Int.invPhi
  | 2, 2 => -Zeta5Int.invPhi
  | _, _ => 0

def mat3UInv : Mat3Z5 := mat3Pow mat3U 4
def mat3VInv : Mat3Z5 := mat3Pow mat3V 4

/-- Invertible `3 × 3` matrices over `ℤ[ζ₅]` packaged as a `Group` for `evalWord`. -/
structure GL3Z5 where
  val : Mat3Z5
  inv : Mat3Z5
  mul_inv : mat3Mul val inv = mat3Id
  inv_mul : mat3Mul inv val = mat3Id

@[ext]
lemma GL3Z5.ext {x y : GL3Z5} (h : x.val = y.val) : x = y := by
  cases x with | mk xv xiv xh1 xh2 =>
  cases y with | mk yv yiv yh1 yh2 =>
  dsimp at h; subst h
  have hiv : xiv = yiv := by
    calc xiv = mat3Mul xiv mat3Id := (mat3Mul_id_right xiv).symm
    _ = mat3Mul xiv (mat3Mul xv yiv) := by rw [yh1]
    _ = mat3Mul (mat3Mul xiv xv) yiv := (mat3Mul_assoc _ _ _).symm
    _ = mat3Mul mat3Id yiv := by rw [xh2]
    _ = yiv := mat3Mul_id_left yiv
  subst hiv; rfl

instance : DecidableEq GL3Z5 := fun x y =>
  if h : mat3Eq x.val y.val = true then
    isTrue (GL3Z5.ext ((mat3Eq_iff x.val y.val).mp h))
  else
    isFalse (fun heq => h ((mat3Eq_iff x.val y.val).mpr (congrArg GL3Z5.val heq)))

instance : Group GL3Z5 where
  one := ⟨mat3Id, mat3Id, mat3Mul_id_left _, mat3Mul_id_left _⟩
  mul x y :=
    ⟨mat3Mul x.val y.val, mat3Mul y.inv x.inv,
      by rw [mat3Mul_assoc, ← mat3Mul_assoc y.val, y.mul_inv, mat3Mul_id_left, x.mul_inv],
      by rw [mat3Mul_assoc, ← mat3Mul_assoc x.inv, x.inv_mul, mat3Mul_id_left, y.inv_mul]⟩
  inv x := ⟨x.inv, x.val, x.inv_mul, x.mul_inv⟩
  mul_assoc x y z := GL3Z5.ext (mat3Mul_assoc x.val y.val z.val)
  one_mul x := GL3Z5.ext (mat3Mul_id_left x.val)
  mul_one x := GL3Z5.ext (mat3Mul_id_right x.val)
  inv_mul_cancel x := GL3Z5.ext x.inv_mul

lemma gl3Z5_pow_val (g : GL3Z5) : ∀ n : Nat, (g ^ n).val = mat3Pow g.val n
  | 0 => rfl
  | n + 1 => by
      rw [pow_succ, mat3Pow_add_one, ← gl3Z5_pow_val g n]
      rfl

lemma mat3U_mul_inv : mat3Mul mat3U mat3UInv = mat3Id :=
  (mat3Eq_iff _ _).mp (by decide +kernel)
lemma mat3U_inv_mul : mat3Mul mat3UInv mat3U = mat3Id :=
  (mat3Eq_iff _ _).mp (by decide +kernel)
lemma mat3V_mul_inv : mat3Mul mat3V mat3VInv = mat3Id :=
  (mat3Eq_iff _ _).mp (by decide +kernel)
lemma mat3V_inv_mul : mat3Mul mat3VInv mat3V = mat3Id :=
  (mat3Eq_iff _ _).mp (by decide +kernel)

def gl3U : GL3Z5 := ⟨mat3U, mat3UInv, mat3U_mul_inv, mat3U_inv_mul⟩
def gl3V : GL3Z5 := ⟨mat3V, mat3VInv, mat3V_mul_inv, mat3V_inv_mul⟩

/-- All freely reduced words over `{a, A, b, B}` of length `1 ≤ |w| ≤ L`. -/
def extendReduced (ws : List (List SignLetter)) : List (List SignLetter) :=
  ws.flatMap fun w =>
    [SignLetter.a, .A, .b, .B].filterMap fun c =>
      match w with
      | [] => some [c]
      | h :: _ => if SignLetter.isInv c h then none else some (c :: w)

def reducedWordsExact : Nat → List (List SignLetter)
  | 0 => [[]]
  | n + 1 => extendReduced (reducedWordsExact n)

def reducedWordsUpTo (L : Nat) : List (List SignLetter) :=
  (List.range L).flatMap fun k => reducedWordsExact (k + 1)

lemma mem_extendReduced {ws : List (List SignLetter)} {c : SignLetter} {w : List SignLetter}
    (hw : w ∈ ws)
    (hred : match w with | [] => True | h :: _ => SignLetter.isInv c h = false) :
    (c :: w) ∈ extendReduced ws := by
  unfold extendReduced
  rw [List.mem_flatMap]
  refine ⟨w, hw, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨c, by cases c <;> simp, ?_⟩
  cases w with
  | nil => rfl
  | cons h t => simp [hred]

def isFreelyReduced : List SignLetter → Bool
  | [] => true
  | [_] => true
  | c1 :: c2 :: rest => !SignLetter.isInv c1 c2 && isFreelyReduced (c2 :: rest)

lemma mem_reducedWordsExact_of_reduced :
    ∀ (w : List SignLetter), isFreelyReduced w = true → w ∈ reducedWordsExact w.length
  | [], _ => by simp [reducedWordsExact]
  | [c], _ => by
      simpa [reducedWordsExact] using
        (mem_extendReduced (ws := [[]]) (c := c) (w := []) (by simp) trivial)
  | c1 :: c2 :: rest, h => by
      simp only [isFreelyReduced, Bool.and_eq_true, Bool.not_eq_true'] at h
      have ih := mem_reducedWordsExact_of_reduced (c2 :: rest) h.2
      exact mem_extendReduced ih h.1

lemma mem_reducedWordsUpTo_of_reduced {w : List SignLetter} {L : Nat}
    (hpos : 1 ≤ w.length) (hle : w.length ≤ L) (hred : isFreelyReduced w = true) :
    w ∈ reducedWordsUpTo L := by
  unfold reducedWordsUpTo
  rw [List.mem_flatMap]
  refine ⟨w.length - 1, List.mem_range.mpr (by omega), ?_⟩
  have hlen : w.length - 1 + 1 = w.length := by omega
  rw [hlen]
  exact mem_reducedWordsExact_of_reduced w hred

/-- Every freely reduced word `w` of length `1 ≤ |w| ≤ 3` (`52` words, covering all `12`
    `{rotation, inverse}` / `8` primitive root orbits of `G₃`) satisfies
    `(evalWord gl3U gl3V w) ^ 5 = 1` in `GL₃(ℤ[ζ₅])`. -/
theorem g3_mat3_fifth_power_laws :
    ∀ w ∈ reducedWordsUpTo 3, (evalWord gl3U gl3V w) ^ 5 = 1 := by
  intro w hw
  have hcheck : (reducedWordsUpTo 3).all
      (fun u => mat3Eq ((evalWord gl3U gl3V u) ^ 5).val mat3Id) = true := by
    decide +kernel
  exact GL3Z5.ext ((mat3Eq_iff _ _).mp (List.all_eq_true.mp hcheck w hw))

/-- Furthermore, `[a, b]`, `a b a b`, and `a b⁻¹ a b⁻¹` also have order dividing `5` in `(gl3U, gl3V)`. -/
theorem g3_mat3_extra_length4_laws :
    (evalWord gl3U gl3V [.a, .b, .A, .B]) ^ 5 = 1 ∧
    (evalWord gl3U gl3V [.a, .b, .a, .b]) ^ 5 = 1 ∧
    (evalWord gl3U gl3V [.a, .B, .a, .B]) ^ 5 = 1 := by
  refine ⟨GL3Z5.ext ((mat3Eq_iff _ _).mp (by decide +kernel)),
    GL3Z5.ext ((mat3Eq_iff _ _).mp (by decide +kernel)),
    GL3Z5.ext ((mat3Eq_iff _ _).mp (by decide +kernel))⟩

/-- Exact trace `T = 72003 + 44500 (ζ₅² + ζ₅³) = 27503 + 44500 θ` of `ρ₃(J₂)`. -/
def j2Mat3TraceTheta : ZTheta := ⟨27503, 44500⟩
def j2Mat3Trace : Zeta5Int := ZTheta.embed j2Mat3TraceTheta
def j2Mat3 : Mat3Z5 := (evalWord gl3U gl3V j2Word).val

/-- Cayley–Hamilton identity `M³ - T M² + T M - I₃ = 0` and initial trace `tr(M) = T`
    for `M = ρ₃(J₂)` in `Mat₃(ℤ[ζ₅])`. -/
theorem g3_mat3_j2_cayley_hamilton :
    mat3Sub
      (mat3Add
        (mat3Sub (mat3Pow j2Mat3 3) (mat3Scale j2Mat3Trace (mat3Pow j2Mat3 2)))
        (mat3Scale j2Mat3Trace j2Mat3))
      mat3Id = mat3Zero ∧
    mat3Tr j2Mat3 = j2Mat3Trace := by
  refine ⟨(mat3Eq_iff _ _).mp (by decide +kernel), by decide +kernel⟩

/-- Chebyshev sequence `s₀ = 2`, `s₁ = T - 1 = 27502 + 44500 θ`, `s_{k+2} = (T - 1) s_{k+1} - s_k`
    in `ℤ[θ]`, tracking `tr₃(ρ₃(J₂)^k) - 1`. -/
def j2ChebS : ZTheta := ⟨27502, 44500⟩

def j2Cheb : Nat → ZTheta
  | 0 => ⟨2, 0⟩
  | 1 => j2ChebS
  | k + 2 => ZTheta.sub (ZTheta.mul j2ChebS (j2Cheb (k + 1))) (j2Cheb k)

lemma j2Mat3_trace_recurrence (k : Nat) :
    mat3Tr (mat3Pow j2Mat3 (k + 3)) - j2Mat3Trace * mat3Tr (mat3Pow j2Mat3 (k + 2)) +
      j2Mat3Trace * mat3Tr (mat3Pow j2Mat3 (k + 1)) - mat3Tr (mat3Pow j2Mat3 k) = 0 := by
  have hch := g3_mat3_j2_cayley_hamilton.1
  have hmul :
      mat3Mul
        (mat3Sub
          (mat3Add
            (mat3Sub (mat3Pow j2Mat3 3) (mat3Scale j2Mat3Trace (mat3Pow j2Mat3 2)))
            (mat3Scale j2Mat3Trace j2Mat3))
          mat3Id)
        (mat3Pow j2Mat3 k) = mat3Zero := by
    rw [hch]; funext i j; dsimp [mat3Mul, mat3Zero]; ring
  rw [mat3Sub_mul, mat3Add_mul, mat3Sub_mul, mat3Scale_mul, mat3Scale_mul, mat3Mul_id_left,
    mat3Mul_pow_comm j2Mat3 3 k, mat3Mul_pow_comm j2Mat3 2 k,
    mat3Mul_self_pow j2Mat3 k] at hmul
  have htr := congrArg mat3Tr hmul
  rw [mat3Tr_sub, mat3Tr_add, mat3Tr_sub, mat3Tr_scale, mat3Tr_scale] at htr
  have hz : mat3Tr mat3Zero = 0 := by decide +kernel
  rw [hz] at htr
  rw [show 3 + k = k + 3 by omega, show 2 + k = k + 2 by omega] at htr
  exact htr

lemma j2Mat3_trace_eq_cheb : ∀ k : Nat,
    mat3Tr (mat3Pow j2Mat3 k) = ZTheta.embed (ZTheta.add (j2Cheb k) ⟨1, 0⟩)
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | k + 3 => by
      have hrec := j2Mat3_trace_recurrence k
      have ih0 := j2Mat3_trace_eq_cheb k
      have ih1 := j2Mat3_trace_eq_cheb (k + 1)
      have ih2 := j2Mat3_trace_eq_cheb (k + 2)
      have htarget :
          mat3Tr (mat3Pow j2Mat3 (k + 3)) =
            j2Mat3Trace * mat3Tr (mat3Pow j2Mat3 (k + 2)) -
              j2Mat3Trace * mat3Tr (mat3Pow j2Mat3 (k + 1)) +
              mat3Tr (mat3Pow j2Mat3 k) := by
        calc
          mat3Tr (mat3Pow j2Mat3 (k + 3))
              = (mat3Tr (mat3Pow j2Mat3 (k + 3)) - j2Mat3Trace * mat3Tr (mat3Pow j2Mat3 (k + 2)) +
                  j2Mat3Trace * mat3Tr (mat3Pow j2Mat3 (k + 1)) - mat3Tr (mat3Pow j2Mat3 k)) +
                (j2Mat3Trace * mat3Tr (mat3Pow j2Mat3 (k + 2)) -
                  j2Mat3Trace * mat3Tr (mat3Pow j2Mat3 (k + 1)) +
                  mat3Tr (mat3Pow j2Mat3 k)) := by ring
          _ = j2Mat3Trace * mat3Tr (mat3Pow j2Mat3 (k + 2)) -
                j2Mat3Trace * mat3Tr (mat3Pow j2Mat3 (k + 1)) +
                mat3Tr (mat3Pow j2Mat3 k) := by rw [hrec, zero_add]
      rw [htarget, ih0, ih1, ih2]
      have hstep : j2Cheb (k + 3) =
          ZTheta.sub (ZTheta.mul j2ChebS (j2Cheb (k + 2))) (j2Cheb (k + 1)) := rfl
      have hstepPrev : j2Cheb (k + 2) =
          ZTheta.sub (ZTheta.mul j2ChebS (j2Cheb (k + 1))) (j2Cheb k) := rfl
      rw [hstep, hstepPrev]
      ext <;> simp [j2Mat3Trace, j2Mat3TraceTheta, j2ChebS, ZTheta.embed, ZTheta.add,
        ZTheta.sub, ZTheta.mul] <;> ring

lemma j2Cheb_strict_growth : ∀ k : Nat,
    2 ≤ (j2Cheb k).a ∧ 0 ≤ (j2Cheb k).b ∧
    27500 ≤ (j2Cheb (k + 1)).a - (j2Cheb k).a ∧
    44500 ≤ (j2Cheb (k + 1)).b - (j2Cheb k).b
  | 0 => by decide
  | k + 1 => by
      obtain ⟨ha, hb, hda, hdb⟩ := j2Cheb_strict_growth k
      have ha1 : 27502 ≤ (j2Cheb (k + 1)).a := by linarith
      have hb1 : 44500 ≤ (j2Cheb (k + 1)).b := by linarith
      refine ⟨by linarith, by linarith, ?_, ?_⟩
      · have hdef : (j2Cheb (k + 2)).a - (j2Cheb (k + 1)).a =
            27500 * (j2Cheb (k + 1)).a + 44500 * (j2Cheb (k + 1)).b +
              ((j2Cheb (k + 1)).a - (j2Cheb k).a) := by
          change (ZTheta.sub (ZTheta.mul j2ChebS (j2Cheb (k + 1))) (j2Cheb k)).a -
              (j2Cheb (k + 1)).a = _
          dsimp [ZTheta.sub, ZTheta.mul, j2ChebS]; ring
        rw [hdef]; nlinarith
      · have hdef : (j2Cheb (k + 2)).b - (j2Cheb (k + 1)).b =
            44500 * (j2Cheb (k + 1)).a + 72000 * (j2Cheb (k + 1)).b +
              ((j2Cheb (k + 1)).b - (j2Cheb k).b) := by
          change (ZTheta.sub (ZTheta.mul j2ChebS (j2Cheb (k + 1))) (j2Cheb k)).b -
              (j2Cheb (k + 1)).b = _
          dsimp [ZTheta.sub, ZTheta.mul, j2ChebS]; ring
        rw [hdef]; nlinarith

/-- In `GL₃(ℤ[ζ₅])`, `(evalWord gl3U gl3V j2Word) ^ n ≠ 1` for every `n ≥ 1` (`ord(ρ₃(J₂)) = ∞`). -/
theorem g3_mat3_j2_pow_ne_one (n : Nat) (hn : 1 ≤ n) :
    (evalWord gl3U gl3V j2Word) ^ n ≠ 1 := by
  intro heq
  have hval : mat3Pow j2Mat3 n = mat3Id := by
    change mat3Pow (evalWord gl3U gl3V j2Word).val n = mat3Id
    rw [← gl3Z5_pow_val (evalWord gl3U gl3V j2Word) n, heq]
    rfl
  have htr : (mat3Tr (mat3Pow j2Mat3 n)).c0 = (mat3Tr mat3Id).c0 :=
    congrArg Zeta5Int.c0 (congrArg mat3Tr hval)
  have hid : (mat3Tr mat3Id).c0 = 3 := by decide +kernel
  rw [j2Mat3_trace_eq_cheb n, hid] at htr
  dsimp [ZTheta.embed, ZTheta.add] at htr
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ha, hb, hda, hdb⟩ := j2Cheb_strict_growth k
  linarith

/-- Homomorphism transfer for `G₃`: in any group `G` equipped with an explicit homomorphism
    `π : G →* GL3Z5` sending `a ↦ gl3U, b ↦ gl3V` (instantiated on paper for `G₃` and
    `G₃ / ⟨⟨[a, b]⁵, (abab)⁵, (ab⁻¹ab⁻¹)⁵⟩⟩` via the presentation universal property together with
    `g3_mat3_fifth_power_laws` and `g3_mat3_extra_length4_laws`),
    `(evalWord a b j2Word) ^ n ≠ 1` for every `n ≥ 1`. -/
theorem g3_j2_infinite_order_quotient {G : Type*} [Group G] (a b : G)
    (π : G →* GL3Z5) (ha : π a = gl3U) (hb : π b = gl3V)
    (n : Nat) (hn : 1 ≤ n) :
    (evalWord a b j2Word) ^ n ≠ 1 := by
  have hmap_word : ∀ w : List SignLetter, π (evalWord a b w) = evalWord gl3U gl3V w := by
    intro w
    induction w with
    | nil => simp [evalWord]
    | cons c cs ih =>
        simp only [evalWord, List.map_cons, List.prod_cons, map_mul] at ih ⊢
        rw [ih]
        cases c <;> simp [evalLetter, ha, hb]
  intro hpow
  have h1 : (evalWord gl3U gl3V j2Word) ^ n = 1 := by
    rw [← hmap_word j2Word, ← map_pow, hpow, map_one]
  exact g3_mat3_j2_pow_ne_one n hn h1

/-! ## Section 3: `6 × 6` Matrices over `ℤ[ζ₅]` and Infinite Order of `J₂` in `G₄` -/

abbrev Mat6Z5 := Fin 6 → Fin 6 → Zeta5Int

def mat6Id : Mat6Z5 := fun i j => if i = j then 1 else 0

def mat6Mul (A B : Mat6Z5) : Mat6Z5 :=
  fun i j =>
    A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j +
    A i 3 * B 3 j + A i 4 * B 4 j + A i 5 * B 5 j

def mat6Pow (A : Mat6Z5) : Nat → Mat6Z5
  | 0 => mat6Id
  | n + 1 => mat6Mul (mat6Pow A n) A

def mat6Eq (A B : Mat6Z5) : Bool :=
  (List.finRange 6).all fun i => (List.finRange 6).all fun j => decide (A i j = B i j)

lemma mat6Eq_iff (A B : Mat6Z5) : mat6Eq A B = true ↔ A = B := by
  constructor
  · intro h
    funext i j
    have hi : i ∈ List.finRange 6 := List.mem_finRange i
    have hj : j ∈ List.finRange 6 := List.mem_finRange j
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i hi) j hj)
  · rintro rfl
    unfold mat6Eq
    rw [List.all_eq_true]
    intro i _
    rw [List.all_eq_true]
    intro j _
    exact decide_eq_true rfl

lemma mat6Mul_assoc (A B C : Mat6Z5) :
    mat6Mul (mat6Mul A B) C = mat6Mul A (mat6Mul B C) := by
  funext i j; dsimp [mat6Mul]; ring

lemma mat6Mul_id_right (A : Mat6Z5) : mat6Mul A mat6Id = A := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [mat6Mul, mat6Id]

lemma mat6Mul_id_left (A : Mat6Z5) : mat6Mul mat6Id A = A := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [mat6Mul, mat6Id]

structure GL6Z5 where
  val : Mat6Z5
  inv : Mat6Z5
  mul_inv : mat6Mul val inv = mat6Id
  inv_mul : mat6Mul inv val = mat6Id

@[ext]
lemma GL6Z5.ext {x y : GL6Z5} (h : x.val = y.val) : x = y := by
  cases x with | mk xv xiv xh1 xh2 =>
  cases y with | mk yv yiv yh1 yh2 =>
  dsimp at h; subst h
  have hiv : xiv = yiv := by
    calc xiv = mat6Mul xiv mat6Id := (mat6Mul_id_right xiv).symm
    _ = mat6Mul xiv (mat6Mul xv yiv) := by rw [yh1]
    _ = mat6Mul (mat6Mul xiv xv) yiv := (mat6Mul_assoc _ _ _).symm
    _ = mat6Mul mat6Id yiv := by rw [xh2]
    _ = yiv := mat6Mul_id_left yiv
  subst hiv; rfl

instance : DecidableEq GL6Z5 := fun x y =>
  if h : mat6Eq x.val y.val = true then
    isTrue (GL6Z5.ext ((mat6Eq_iff x.val y.val).mp h))
  else
    isFalse (fun heq => h ((mat6Eq_iff x.val y.val).mpr (congrArg GL6Z5.val heq)))

instance : Group GL6Z5 where
  one := ⟨mat6Id, mat6Id, mat6Mul_id_left _, mat6Mul_id_left _⟩
  mul x y :=
    ⟨mat6Mul x.val y.val, mat6Mul y.inv x.inv,
      by rw [mat6Mul_assoc, ← mat6Mul_assoc y.val, y.mul_inv, mat6Mul_id_left, x.mul_inv],
      by rw [mat6Mul_assoc, ← mat6Mul_assoc x.inv, x.inv_mul, mat6Mul_id_left, y.inv_mul]⟩
  inv x := ⟨x.inv, x.val, x.inv_mul, x.mul_inv⟩
  mul_assoc x y z := GL6Z5.ext (mat6Mul_assoc x.val y.val z.val)
  one_mul x := GL6Z5.ext (mat6Mul_id_left x.val)
  mul_one x := GL6Z5.ext (mat6Mul_id_right x.val)
  inv_mul_cancel x := GL6Z5.ext x.inv_mul

lemma gl6Z5_pow_val (g : GL6Z5) : ∀ n : Nat, (g ^ n).val = mat6Pow g.val n
  | 0 => rfl
  | n + 1 => by rw [pow_succ]; change mat6Mul ((g ^ n).val) g.val = _; rw [gl6Z5_pow_val g n]; rfl

/-- `Φ₆(a) ∈ GL₆(ℤ[ζ₅])`: `5`-cycle shift on `0..4` with rational integer translation `(0,0,-1,0,+1)`. -/
def mat6A : Mat6Z5
  | 0, 4 => 1
  | 1, 0 => 1
  | 2, 1 => 1
  | 3, 2 => 1
  | 4, 3 => 1
  | 2, 5 => Zeta5Int.ofInt (-1)
  | 4, 5 => 1
  | 5, 5 => 1
  | _, _ => 0

/-- `Φ₆(b) ∈ GL₆(ℤ[ζ₅])`: pure diagonal `diag(1, ζ₅, ζ₅², ζ₅³, ζ₅⁴, 1)`. -/
def mat6B : Mat6Z5
  | 0, 0 => 1
  | 1, 1 => Zeta5Int.zeta
  | 2, 2 => Zeta5Int.zeta2
  | 3, 3 => Zeta5Int.zeta3
  | 4, 4 => Zeta5Int.zeta4
  | 5, 5 => 1
  | _, _ => 0

def mat6AInv : Mat6Z5 := mat6Pow mat6A 4
def mat6BInv : Mat6Z5 := mat6Pow mat6B 4

/-- Flat 5-tuple for fast kernel-reducible affine-monomial evaluation in `GL₆(ℤ[ζ₅])`. -/
structure Vec5 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  deriving DecidableEq, Repr

def Vec5.get {α : Type} (v : Vec5 α) : Fin 5 → α
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | 3 => v.v3
  | 4 => v.v4

def Vec5.ofFn {α : Type} (f : Fin 5 → α) : Vec5 α :=
  ⟨f 0, f 1, f 2, f 3, f 4⟩

@[simp] lemma Vec5.get_ofFn {α : Type} (f : Fin 5 → α) (i : Fin 5) :
    (Vec5.ofFn f).get i = f i := by
  fin_cases i <;> rfl

/-- Eagerly represented `6 × 6` affine-monomial element `(p, d, t)` encoding
    `(P_p · diag(d), t; 0, 1) ∈ Mat₆(ℤ[ζ₅])`. -/
structure Aff6 where
  p : Vec5 (Fin 5)
  d : Vec5 Zeta5Int
  t : Vec5 Zeta5Int
  deriving DecidableEq, Repr

def Aff6.toMat (x : Aff6) : Mat6Z5 := fun i j =>
  if hi : i.val < 5 then
    let i5 : Fin 5 := ⟨i.val, hi⟩
    if j.val = (x.p.get i5).val then x.d.get i5
    else if j.val = 5 then x.t.get i5
    else 0
  else
    if j.val = 5 then 1 else 0

def affId : Aff6 :=
  ⟨⟨0, 1, 2, 3, 4⟩, ⟨1, 1, 1, 1, 1⟩, ⟨0, 0, 0, 0, 0⟩⟩

def affA : Aff6 :=
  ⟨⟨4, 0, 1, 2, 3⟩, ⟨1, 1, 1, 1, 1⟩, ⟨0, 0, Zeta5Int.ofInt (-1), 0, 1⟩⟩

def affB : Aff6 :=
  ⟨⟨0, 1, 2, 3, 4⟩,
   ⟨1, Zeta5Int.zeta, Zeta5Int.zeta2, Zeta5Int.zeta3, Zeta5Int.zeta4⟩,
   ⟨0, 0, 0, 0, 0⟩⟩

def affMul (x y : Aff6) : Aff6 :=
  ⟨Vec5.ofFn fun i => y.p.get (x.p.get i),
   Vec5.ofFn fun i => x.d.get i * y.d.get (x.p.get i),
   Vec5.ofFn fun i => x.d.get i * y.t.get (x.p.get i) + x.t.get i⟩

def affPow (x : Aff6) : Nat → Aff6
  | 0 => affId
  | n + 1 => affMul (affPow x n) x

def affAInv : Aff6 := affPow affA 4
def affBInv : Aff6 := affPow affB 4

lemma affId_toMat : affId.toMat = mat6Id :=
  (mat6Eq_iff _ _).mp (by decide +kernel)

lemma affA_toMat : affA.toMat = mat6A :=
  (mat6Eq_iff _ _).mp (by decide +kernel)

lemma affB_toMat : affB.toMat = mat6B :=
  (mat6Eq_iff _ _).mp (by decide +kernel)

lemma affMul_toMat_top (x y : Aff6) (i5 : Fin 5) (j : Fin 6) :
    (affMul x y).toMat i5.castSucc j = mat6Mul x.toMat y.toMat i5.castSucc j := by
  have hi : i5.castSucc.val < 5 := i5.isLt
  have hcast : (⟨i5.castSucc.val, hi⟩ : Fin 5) = i5 := Fin.ext rfl
  unfold mat6Mul Aff6.toMat
  simp only [hi, dite_true, hcast, affMul, Vec5.get_ofFn]
  generalize hk : x.p.get i5 = k
  fin_cases k <;> fin_cases j <;> simp [mul_ite] <;>
    (split_ifs with h5
     · exact (Nat.ne_of_gt (Fin.is_lt _) h5).elim
     · rfl)

lemma affMul_toMat (x y : Aff6) : (affMul x y).toMat = mat6Mul x.toMat y.toMat := by
  funext i j
  fin_cases i
  · exact affMul_toMat_top x y 0 j
  · exact affMul_toMat_top x y 1 j
  · exact affMul_toMat_top x y 2 j
  · exact affMul_toMat_top x y 3 j
  · exact affMul_toMat_top x y 4 j
  · fin_cases j <;> simp [Aff6.toMat, mat6Mul]

lemma affPow_toMat (x : Aff6) : ∀ n : Nat, (affPow x n).toMat = mat6Pow x.toMat n
  | 0 => affId_toMat
  | n + 1 => by
      rw [affPow, mat6Pow, affMul_toMat, affPow_toMat x n]

lemma mat6A_mul_inv : mat6Mul mat6A mat6AInv = mat6Id := by
  have h : affMul affA (affPow affA 4) = affId := by decide +kernel
  unfold mat6AInv
  rw [← affA_toMat, ← affPow_toMat, ← affMul_toMat, h, affId_toMat]

lemma mat6A_inv_mul : mat6Mul mat6AInv mat6A = mat6Id := by
  have h : affMul (affPow affA 4) affA = affId := by decide +kernel
  unfold mat6AInv
  rw [← affA_toMat, ← affPow_toMat, ← affMul_toMat, h, affId_toMat]

lemma mat6B_mul_inv : mat6Mul mat6B mat6BInv = mat6Id := by
  have h : affMul affB (affPow affB 4) = affId := by decide +kernel
  unfold mat6BInv
  rw [← affB_toMat, ← affPow_toMat, ← affMul_toMat, h, affId_toMat]

lemma mat6B_inv_mul : mat6Mul mat6BInv mat6B = mat6Id := by
  have h : affMul (affPow affB 4) affB = affId := by decide +kernel
  unfold mat6BInv
  rw [← affB_toMat, ← affPow_toMat, ← affMul_toMat, h, affId_toMat]

def gl6A : GL6Z5 := ⟨mat6A, mat6AInv, mat6A_mul_inv, mat6A_inv_mul⟩
def gl6B : GL6Z5 := ⟨mat6B, mat6BInv, mat6B_mul_inv, mat6B_inv_mul⟩

def affLetter : SignLetter → Aff6
  | .a => affA
  | .A => affAInv
  | .b => affB
  | .B => affBInv

def affEval : List SignLetter → Aff6
  | [] => affId
  | c :: cs => affMul (affLetter c) (affEval cs)

lemma affLetter_toMat (c : SignLetter) :
    (affLetter c).toMat = (evalLetter gl6A gl6B c).val := by
  cases c
  · exact affA_toMat
  · change (affPow affA 4).toMat = mat6Pow mat6A 4
    rw [affPow_toMat, affA_toMat]
  · exact affB_toMat
  · change (affPow affB 4).toMat = mat6Pow mat6B 4
    rw [affPow_toMat, affB_toMat]

lemma affEval_toMat : ∀ w : List SignLetter,
    (affEval w).toMat = (evalWord gl6A gl6B w).val
  | [] => affId_toMat
  | c :: cs => by
      simp only [affEval, evalWord, List.map_cons, List.prod_cons]
      change (affMul (affLetter c) (affEval cs)).toMat =
        mat6Mul (evalLetter gl6A gl6B c).val (evalWord gl6A gl6B cs).val
      rw [affMul_toMat, affLetter_toMat, affEval_toMat cs]

/-- Every freely reduced word `w` of length `1 ≤ |w| ≤ 4` (`160` words, covering all `25`
    `{rotation, inverse}` / `17` primitive root orbits of `G₄`) satisfies
    `(evalWord gl6A gl6B w) ^ 5 = 1` in `GL₆(ℤ[ζ₅])`. -/
theorem g4_mat6_fifth_power_laws :
    ∀ w ∈ reducedWordsUpTo 4, (evalWord gl6A gl6B w) ^ 5 = 1 := by
  intro w hw
  have hcheck : (reducedWordsUpTo 4).all
      (fun u => decide (affPow (affEval u) 5 = affId)) = true := by
    decide +kernel
  have haff : affPow (affEval w) 5 = affId :=
    of_decide_eq_true (List.all_eq_true.mp hcheck w hw)
  apply GL6Z5.ext
  rw [gl6Z5_pow_val, ← affEval_toMat, ← affPow_toMat, haff, affId_toMat]
  rfl

/-- Upper-unitriangular translation matrix `I₆ + v E₄,₅` in `Mat₆(ℤ[ζ₅])`. -/
def mat6Trans45 (v : Zeta5Int) : Mat6Z5 :=
  fun i j => if i = j then 1 else if i = 4 ∧ j = 5 then v else 0

def j2TransVec : Zeta5Int := ⟨10, 5, 5, 5⟩

def affTrans45 (v : Zeta5Int) : Aff6 :=
  ⟨⟨0, 1, 2, 3, 4⟩, ⟨1, 1, 1, 1, 1⟩, ⟨0, 0, 0, 0, v⟩⟩

/-- Exact evaluation `Φ₆(J₂) = I₆ + (10 + 5 ζ₅ + 5 ζ₅² + 5 ζ₅³) E₄,₅ = I₆ + 5(1 - ζ₅⁴) E₄,₅`. -/
theorem g4_mat6_j2_eval :
    (evalWord gl6A gl6B j2Word).val = mat6Trans45 j2TransVec := by
  have haff : affEval j2Word = affTrans45 j2TransVec := by decide +kernel
  have htrans : (affTrans45 j2TransVec).toMat = mat6Trans45 j2TransVec :=
    (mat6Eq_iff _ _).mp (by decide +kernel)
  rw [← affEval_toMat, haff, htrans]

lemma mat6Trans45_mul (u v : Zeta5Int) :
    mat6Mul (mat6Trans45 u) (mat6Trans45 v) = mat6Trans45 (u + v) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mat6Mul, mat6Trans45]
  ring

lemma mat6Pow_trans45 (v : Zeta5Int) : ∀ n : Nat,
    mat6Pow (mat6Trans45 v) n = mat6Trans45 (Zeta5Int.ofInt n * v)
  | 0 => by
      funext i j
      fin_cases i <;> fin_cases j <;>
        ext <;> simp [mat6Pow, mat6Id, mat6Trans45]
  | n + 1 => by
      rw [mat6Pow, mat6Pow_trans45 v n, mat6Trans45_mul]
      congr 1
      ext <;> simp <;> ring

/-- In `GL₆(ℤ[ζ₅])`, `(evalWord gl6A gl6B j2Word) ^ n ≠ 1` for every `n ≥ 1` (`ord(Φ₆(J₂)) = ∞`). -/
theorem g4_mat6_j2_pow_ne_one (n : Nat) (hn : 1 ≤ n) :
    (evalWord gl6A gl6B j2Word) ^ n ≠ 1 := by
  intro heq
  have hval : mat6Pow (evalWord gl6A gl6B j2Word).val n = mat6Id := by
    rw [← gl6Z5_pow_val (evalWord gl6A gl6B j2Word) n, heq]
    rfl
  rw [g4_mat6_j2_eval, mat6Pow_trans45] at hval
  have h45 := congrArg Zeta5Int.c0 (congrFun (congrFun hval 4) 5)
  simp [mat6Trans45, mat6Id, j2TransVec] at h45
  omega

/-- Homomorphism transfer for `G₄`: in any group `G` equipped with an explicit homomorphism
    `π : G →* GL6Z5` sending `a ↦ gl6A, b ↦ gl6B` (instantiated on paper for `G₄` via the
    presentation universal property together with `g4_mat6_fifth_power_laws`),
    `(evalWord a b j2Word) ^ n ≠ 1` for every `n ≥ 1`. -/
theorem g4_j2_infinite_order_quotient {G : Type*} [Group G] (a b : G)
    (π : G →* GL6Z5) (ha : π a = gl6A) (hb : π b = gl6B)
    (n : Nat) (hn : 1 ≤ n) :
    (evalWord a b j2Word) ^ n ≠ 1 := by
  have hmap_word : ∀ w : List SignLetter, π (evalWord a b w) = evalWord gl6A gl6B w := by
    intro w
    induction w with
    | nil => simp [evalWord]
    | cons c cs ih =>
        simp only [evalWord, List.map_cons, List.prod_cons, map_mul] at ih ⊢
        rw [ih]
        cases c <;> simp [evalLetter, ha, hb]
  intro hpow
  have h1 : (evalWord gl6A gl6B j2Word) ^ n = 1 := by
    rw [← hmap_word j2Word, ← map_pow, hpow, map_one]
  exact g4_mat6_j2_pow_ne_one n hn h1

/-! ## Section 4: Sufficient `SO₅` Two-Trace Fifth-Root Criterion & Monomial Coboundary Lemma -/

/-- **Sufficient Two-Trace Fifth-Root Criterion for `SO₅` Reciprocal Characteristic Polynomials:**
    Over any commutative ring `R` where `2` is regular (`∀ x : R, 2 * x = 0 → x = 0`), any monic
    degree-`5` reciprocal polynomial `p(t) = (t - 1)(t⁴ - c₁ t³ + c₂ t² - c₁ t + 1)` (the
    characteristic polynomial of any `M ∈ SO₅(R)`) whose first two Newton power-sum traces
    `s₁ = 1 + c₁` and `s₂ = 1 + c₁² - 2 c₂` vanish satisfies `p(t) = t⁵ - 1` identically
    (uniform fifth-root spectrum; sufficient for `M⁵ = I₅`, though not necessary since e.g. `I₅`
    has characteristic polynomial `(t - 1)⁵`). -/
theorem so5_reciprocal_two_traces_give_fifth_roots {R : Type*} [CommRing R]
    (h2reg : ∀ x : R, (2 : R) * x = 0 → x = 0)
    (c1 c2 t : R)
    (hs1 : 1 + c1 = 0)
    (hs2 : 1 + c1 ^ 2 - 2 * c2 = 0) :
    (t - 1) * (t ^ 4 - c1 * t ^ 3 + c2 * t ^ 2 - c1 * t + 1) = t ^ 5 - 1 := by
  have hc1 : c1 = -1 := by
    calc c1 = (1 + c1) - 1 := by ring
    _ = 0 - 1 := by rw [hs1]
    _ = -1 := by ring
  have h2c2 : (2 : R) * (c2 - 1) = 0 := by
    calc (2 : R) * (c2 - 1) = (1 + (-1 : R) ^ 2) - (1 + c1 ^ 2 - 2 * c2) - 2 := by rw [hc1]; ring
    _ = (1 + (-1 : R) ^ 2) - 0 - 2 := by rw [hs2]
    _ = 0 := by ring
  have hc2 : c2 = 1 := sub_eq_zero.mp (h2reg (c2 - 1) h2c2)
  rw [hc1, hc2]
  ring

/-- **Monomial Coboundary Injectivity Lemma (`dim B¹(Q, Ind_B^Q(χ)) = [Q : B]`):**
    Let `Q` act on a coset type `Ω` via `(g, u) ↦ perm g u` with monomial `R`-valued `1`-cocycle
    multiplier `ph : Q → Ω → R` (`(T_g v)(u) = ph g u * v (perm g u)` obeying `T_{g h} v = T_g (T_h v)`).
    If `S ⊆ Q` generates `Q` as a monoid and for every `u : Ω` there exists `b_u ∈ Q` fixing `u`
    (`perm b_u u = u`) with `1 - ph b_u u` regular, then `v ↦ fun s ∈ S => T_s v - v` has trivial
    kernel (`v = 0`). -/
def monomialAct {Q Ω R : Type*} (perm : Q → Ω → Ω) (ph : Q → Ω → R) [Mul R]
    (g : Q) (v : Ω → R) : Ω → R :=
  fun u => ph g u * v (perm g u)

theorem monomial_nontrivial_coboundary_injective
    {Q Ω R : Type*} [Monoid Q] [CommRing R]
    (perm : Q → Ω → Ω) (ph : Q → Ω → R)
    (hid : ∀ v : Ω → R, monomialAct perm ph 1 v = v)
    (hmul : ∀ (g h : Q) (v : Ω → R),
      monomialAct perm ph (g * h) v = monomialAct perm ph g (monomialAct perm ph h v))
    (S : Set Q)
    (hgen : ∀ q : Q, ∃ L : List Q, (∀ s ∈ L, s ∈ S) ∧ L.prod = q)
    (hnontriv : ∀ u : Ω, ∃ b : Q, perm b u = u ∧ ∀ r : R, (1 - ph b u) * r = 0 → r = 0)
    (v : Ω → R)
    (hcob : ∀ s ∈ S, monomialAct perm ph s v = v) :
    v = 0 := by
  have hall_list : ∀ L : List Q, (∀ s ∈ L, s ∈ S) → monomialAct perm ph L.prod v = v := by
    intro L hL
    induction L with
    | nil => simpa using hid v
    | cons s ss ih =>
        rw [List.prod_cons, hmul]
        rw [ih (fun x hx => hL x (List.mem_cons_of_mem s hx))]
        exact hcob s (hL s List.mem_cons_self)
  have hall : ∀ q : Q, monomialAct perm ph q v = v := by
    intro q
    obtain ⟨L, hL, rfl⟩ := hgen q
    exact hall_list L hL
  funext u
  obtain ⟨b, hfix, hreg⟩ := hnontriv u
  have hbu : ph b u * v (perm b u) = v u := congrFun (hall b) u
  rw [hfix] at hbu
  have hzero : (1 - ph b u) * v u = 0 := by
    calc (1 - ph b u) * v u = v u - ph b u * v u := by ring
    _ = v u - v u := by rw [hbu]
    _ = 0 := sub_self _
  exact hreg (v u) hzero

#print axioms g3_mat3_fifth_power_laws
#print axioms g3_mat3_extra_length4_laws
#print axioms g3_mat3_j2_cayley_hamilton
#print axioms g3_mat3_j2_pow_ne_one
#print axioms g3_j2_infinite_order_quotient
#print axioms g4_mat6_fifth_power_laws
#print axioms g4_mat6_j2_eval
#print axioms g4_mat6_j2_pow_ne_one
#print axioms g4_j2_infinite_order_quotient
#print axioms so5_reciprocal_two_traces_give_fifth_roots
#print axioms monomial_nontrivial_coboundary_injective

end BurnsideFrontier
