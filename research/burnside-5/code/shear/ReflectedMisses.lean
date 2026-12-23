-- codex-8e3d · #681. Algebra and the five-position argument for S148.
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Subgroup.Basic

namespace ReflectedMisses

variable {G : Type*} [Group G]

/-- At the last occupied slot, reversing a three-factor product
lets us cancel the factor on that slot, even when it varies. -/
theorem cancelReverse (u a b a' b' : G)
    (h : b * u * a * (b' * u * a')⁻¹ = b * a * u * (b' * a' * u)⁻¹) :
    u * (a' * a⁻¹) = a' * a⁻¹ * u := by
  have e := congrArg (fun z => b'⁻¹ * z⁻¹ * b * u) h
  group at e ⊢
  exact e

/-- Substituting a power of h in the centre gives these successive differences. -/
theorem centerStep (x l k c : G) :
    (c⁻¹ * ((l * k)⁻¹ * x * (l * k)) * x⁻¹ * c) *
      (c⁻¹ * (k⁻¹ * x * k) * x⁻¹ * c)⁻¹ =
    (c⁻¹ * k * c)⁻¹ * (c⁻¹ * (l⁻¹ * x * l) * x⁻¹ * c) * (c⁻¹ * k * c) := by
  group

/-- The differences on a translated line in the two-coset argument. -/
theorem translatedStep (l k u v b : G) :
    (k * l * b * v⁻¹ * u⁻¹) * (k * b * u⁻¹)⁻¹ =
    k * ((l * b * v⁻¹) * b⁻¹) * k⁻¹ := by
  group

abbrev I := Fin 5

def twist (z : I → G) (i : I) (p : G) := (z i)⁻¹ * p * z i

/-- For a fixed nonzero step, membership at every step implies
membership of all right differences. -/
theorem along (H : Subgroup G) (v : I → G) (r : I) (hr : r ≠ 0)
    (all : ∀ i, v (i + r) * (v i)⁻¹ ∈ H) (m n : I) :
    v m * (v n)⁻¹ ∈ H := by
  have advance (i : I) (h : v i * (v n)⁻¹ ∈ H) : v (i + r) * (v n)⁻¹ ∈ H := by
    simpa only [mul_assoc, inv_mul_cancel_left] using H.mul_mem (all i) h
  have ha : v n * (v n)⁻¹ ∈ H := by simp
  have hb := advance n ha
  have hc := advance _ hb
  have hd := advance _ hc
  have he := advance _ hd
  have enum : ∀ i j t : I, t ≠ 0 →
      i = j ∨ i = j+t ∨ i = j+t+t ∨ i = j+t+t+t ∨ i = j+t+t+t+t := by decide
  rcases enum m n r hr with rfl | rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he

/-- Three observed values equal modulo H give all ten pairs. The
positions hypothesis is supplied by the single-coset theorem. -/
theorem three (H : Subgroup G) (v z : I → G)
    (step : ∀ i r, v (i+r) * (v i)⁻¹ = twist z i (v r * (v 0)⁻¹))
    (positions : ∀ p i j, i ≠ j → twist z i p ∈ H → twist z j p ∈ H →
      ∀ k, twist z k p ∈ H)
    (i j k : I) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : v j * (v i)⁻¹ ∈ H) (b : v k * (v j)⁻¹ ∈ H) :
    ∀ m n, v m * (v n)⁻¹ ∈ H := by
  have core (s t u : I) (ne : s ≠ t) (ht : t + (t-s) = u)
      (hs : v t * (v s)⁻¹ ∈ H) (hu : v u * (v t)⁻¹ ∈ H) :
      ∀ m n, v m * (v n)⁻¹ ∈ H := by
    have hst : s + (t-s) = t := (show ∀ x y : I, x + (y-x) = y by decide) s t
    have nz : t-s ≠ 0 := (show ∀ x y : I, x ≠ y → y-x ≠ 0 by decide) s t ne
    apply along H v (t-s) nz
    intro w
    rw [step]
    apply positions _ s t ne
    · rwa [← step, hst]
    · rwa [← step, ht]
  have c : v i * (v k)⁻¹ ∈ H := by
    simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_rev, inv_inv] using
      H.inv_mem (H.mul_mem b a)
  have ap : ∀ s t u : I, s ≠ t → t ≠ u → u ≠ s →
      t+(t-s) = u ∨ u+(u-t) = s ∨ s+(s-u) = t := by decide
  rcases ap i j k ij jk ki with h | h | h
  · exact core i j k ij h a b
  · exact core j k i jk h b c
  · exact core k i j ki h c a

#print axioms cancelReverse
#print axioms centerStep
#print axioms translatedStep
#print axioms along
#print axioms three

end ReflectedMisses
