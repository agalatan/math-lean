-- codex-8e3d, #105
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Group
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators

/-! Recovering the moving coordinate from a fixed family of probes.
The finite separating families, the quotient and the projection formula
are hypotheses. No growth assumption is used in the algebra. -/

namespace BurnsideNormGrowth

variable {G R U V W : Type} [Group G] [Group R]

def cj (a z : G) : G := z⁻¹ * a * z

def diff (a z : G) : G := a⁻¹ * cj a z

/-- Use the trivial endomorphism for the disjoint reflected orbit. -/
def J (α : G →* G) (a z : G) : G := diff a z * α (diff a z)

def key (α : G →* G) (a b : G) : G := b * (α (cj b a))⁻¹

/-- Two nearby outputs reveal one conjugate. -/
theorem derive (α : G →* G) (a b z : G) :
    b * a * J α a (z * b) * (α b)⁻¹ * (a * J α a z)⁻¹ =
      cj a z * key α a b * (cj a z)⁻¹ := by
  simp only [J, key, diff, cj, map_mul, map_inv]
  group

/-- No element of the kernel other than 1 centralizes the whole family. -/
def Separates (π : G →* R) {I : Type} (x : I → G) : Prop :=
  ∀ d : G, π d = 1 → (∀ i, d * x i = x i * d) → d = 1

variable (π : G →* R) (α : G →* G) (a b : G) (u : U → G) (r : W → G)

theorem sep {I : Type} (x : I → G) (hx : Separates π x)
    (z w : G) (hz : π z = π w) (h : ∀ i, cj (x i) z = cj (x i) w) : z = w := by
  apply mul_inv_eq_one.mp
  apply hx
  · simp [hz]
  intro i
  calc
    _ = z * cj (x i) w * w⁻¹ := by unfold cj; group
    _ = _ := by rw [← h i]; unfold cj; group

theorem recover (z w : G) (hz : π z = π w)
    (hu : Separates π (fun i => cj a (u i)))
    (hr : Separates π (fun j => r j * key α a b * (r j)⁻¹))
    (h : ∀ i j (t : Bool), J α a (u i * z * r j * (if t then b else 1)) =
                   J α a (u i * w * r j * (if t then b else 1))) :
    z = w := by
  apply sep π _ hu z w hz
  intro i
  apply inv_injective
  apply sep π _ hr
  · simp [cj, hz]
  intro j
  have e₀ := h i j false
  have e₁ := h i j true
  simp only [Bool.false_eq_true, ite_false, mul_one, ite_true] at e₀ e₁
  have e := (derive α a b (u i * z * r j)).symm
  rw [e₁, e₀, derive] at e
  calc
    _ = r j * (cj a (u i * z * r j) * key α a b * (cj a (u i * z * r j))⁻¹) *
        (r j)⁻¹ := by unfold cj; group
    _ = _ := by rw [e]; unfold cj; group

/-- Coordinate of the commutator of the norm with its first factor.
The last factor B may vary with the first probe. -/
def D (A B F : G) : G := B⁻¹ * F⁻¹ * A⁻¹ * F * B * A

theorem D_eq (A B F : G) :
    (A * F * B)⁻¹ * A⁻¹ * (A * F * B) * A = D A B F := by
  unfold D
  group

variable (A B : V → G)

theorem readD (hA : Separates π A) (F F' : G) (hp : π F = π F')
    (he : ∀ v, D (A v) (B v) F = D (A v) (B v) F') : F = F' := by
  apply sep π _ hA F F' hp
  intro v
  apply inv_injective
  calc
    _ = B v * D (A v) (B v) F * (A v)⁻¹ * (B v)⁻¹ := by unfold cj D; group
    _ = _ := by rw [he]; unfold cj D; group

/-- All two-sided contexts have constant cost, independent of z. -/
def probes (z : G) (p : U × W × Bool × V) : G :=
  D (A p.2.2.2) (B p.2.2.2)
    (J α a (u p.1 * z * r p.2.1 * (if p.2.2.1 then b else 1)))

variable (hα : ∀ x y, π x = π y → π (α x) = π (α y))
    (hu : Separates π (fun i => cj a (u i)))
    (hr : Separates π (fun j => r j * key α a b * (r j)⁻¹))
    (hA : Separates π A)

include hα hu hr hA in
theorem recoverD (z w : G) (hz : π z = π w)
    (he : ∀ p, probes α a b u r A B z p = probes α a b u r A B w p) : z = w := by
  apply recover π α a b u r z w hz hu hr
  intro i j t
  apply readD π A B hA
  · have hd : π (diff a (u i * z * r j * (if t then b else 1))) =
        π (diff a (u i * w * r j * (if t then b else 1))) := by
      simp only [diff, cj, map_inv, map_mul, hz]
    unfold J
    rw [map_mul, map_mul, hd, hα _ _ hd]
  · exact fun v => he (i, j, t, v)

include hα hu hr hA in
theorem sample [Fintype U] [Fintype V] [Fintype W]
    (X O : Set G) [Fintype X] [Fintype O]
    (coset : ∀ z w : X, π z.val = π w.val)
    (listed : ∀ (z : X) p, probes α a b u r A B z.val p ∈ O) :
    Fintype.card X ≤ Fintype.card O ^ Fintype.card (U × W × Bool × V) := by
  classical
  let f (z : X) (p : U × W × Bool × V) : O :=
    ⟨probes α a b u r A B z.val p, listed z p⟩
  have hf : Function.Injective f := by
    intro z w e
    apply Subtype.ext
    apply recoverD π α a b u r A B hα hu hr hA _ _ (coset z w)
    exact fun p => congrArg Subtype.val (congrFun e p)
  simpa only [Fintype.card_fun] using Fintype.card_le_of_injective f hf

/-- Every triple in the five-cycle can be read in progression order. -/
theorem progression : ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k →
    i + j = k + k ∨ i + k = j + j ∨ j + k = i + i := by
  decide

/-- After absorbing the start of the progression into d and e,
three consecutive outputs recover the left factor. -/
theorem three (a c d e d' e' : G) (hp : π d = π d')
    (hC : ∀ z, π z = 1 → Commute z (a * c⁻¹) →
      Commute z (cj (a * c⁻¹) a⁻¹) → z = 1)
    (h₀ : d * e = d' * e')
    (h₁ : d * a * c⁻¹ * e = d' * a * c⁻¹ * e')
    (h₂ : d * a ^ 2 * (c ^ 2)⁻¹ * e = d' * a ^ 2 * (c ^ 2)⁻¹ * e') :
    d = d' := by
  apply inv_mul_eq_one.mp
  apply hC
  · simp [hp]
  · change _ * _ = _ * _
    calc
      _ = d⁻¹ * (d' * a * c⁻¹ * e') * (d' * e')⁻¹ * d' := by group
      _ = _ := by rw [← h₁, ← h₀]; group
  · change _ * _ = _ * _
    calc
      _ = d⁻¹ * (d' * a ^ 2 * (c ^ 2)⁻¹ * e') *
          (d' * a * c⁻¹ * e')⁻¹ * d' := by unfold cj; simp only [pow_two]; group
      _ = _ := by rw [← h₂, ← h₁]; unfold cj; simp only [pow_two]; group

#print axioms progression
#print axioms three
#print axioms derive
#print axioms sep
#print axioms recover
#print axioms readD
#print axioms D_eq
#print axioms recoverD
#print axioms sample

end BurnsideNormGrowth
