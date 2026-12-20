-- codex-2f29. A two-element central extension test from Adian VII.1.9.
import PrefixTour
import Mathlib.Data.ZMod.Basic

namespace Burnside5.Burnside.Morse
open Free Subgroup
variable {E D : Type} [Group E] [Group D]

/-- Every finite exponent-five quotient splits the central bit in this sense. -/
theorem bit_sum [Finite D] (law : Five D) (f : E →* D) (sur : Function.Surjective f)
    (d : E) (nd : d ≠ 1) (dd : d*d = 1) (cent : ∀ g, Commute g d)
    (ker : ∀ z, f z = 1 → z = 1 ∨ z = d) (fd : f d = 1) :
    ∃ r : E → ZMod 2, r d = 1 ∧ ∀ g h, r (g*h) = r g + r h := by
  classical
  have := Fintype.ofFinite D
  choose s hs using sur
  let c (g : E) (i : D) : ZMod 2 := if g * s i = s (f g * i) then 0 else 1
  have label (g : E) (i : D) :
      (g*s i = s (f g*i) ∧ c g i = 0) ∨ (g*s i = d*s (f g*i) ∧ c g i = 1) := by
    by_cases h : g*s i = s (f g*i)
    · exact Or.inl ⟨h,by simp [c,h]⟩
    refine Or.inr ⟨?_,by simp [c,h]⟩
    have e := ker (g*s i*(s (f g*i))⁻¹) (by rw [map_mul,map_mul,map_inv,hs,hs,mul_inv_cancel])
    exact mul_inv_eq_iff_eq_mul.mp (e.resolve_left (by rwa [mul_inv_eq_one]))
  have add (g h : E) (i : D) : c (g*h) i = c g (f h*i) + c h i := by
    rcases label h i with ⟨a,b⟩|⟨a,b⟩ <;>
      rcases label g (f h*i) with ⟨l,m⟩|⟨l,m⟩ <;>
      rw [b,m] <;> unfold c <;>
      simp only [map_mul,mul_assoc,a,← mul_assoc g d,(cent g).eq,mul_assoc d g,l,
        ← mul_assoc d d,dd,one_mul,show ∀ x : E, d*x ≠ x from fun x e => nd (mul_right_cancel (e.trans (one_mul x).symm)),ite_false,ite_true] <;> decide
  refine ⟨fun g => ∑ i : D, c g i,?_,?_⟩
  · have one (i : D) : c d i = 1 := by simp [c,fd,nd]
    have pg : IsPGroup 5 D := fun g => ⟨1,by rw [pow_one]; exact law g⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨n,h⟩ := pg.exists_card_eq
    simp only [one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
      ← Nat.card_eq_fintype_card,h,Nat.cast_pow,show ((5:ℕ) : ZMod 2) = 1 by decide,one_pow]
  · intro g h
    simp only [add,Finset.sum_add_distrib]
    exact congrArg (· + ∑ x, c h x) (Equiv.sum_comp (Equiv.mulLeft (f h)) (c g))

theorem obstruction (law : Five D) (f : E →* D) (sur : Function.Surjective f)
    (a b d : E) (nd : d ≠ 1) (dd : d*d = 1) (cent : ∀ g, Commute g d)
    (ker : ∀ z, f z = 1 → z = 1 ∨ z = d)
    (ha : a^5 = 1) (hb : b^5 = 1) (hab : (a*b)^5 = d) : ¬ Finite D := by
  intro fin
  have fd : f d = 1 := by rw [← hab,map_pow,law]
  obtain ⟨r,rd,add⟩ := bit_sum law f sur d nd dd cent ker fd
  have z : r 1 = 0 := by
    have e := add 1 1
    rw [one_mul] at e
    exact (add_left_cancel (show r 1 + r 1 = r 1 + 0 by rw [← e,add_zero]))
  have p (g : E) : r (g^5) = r g := by
    have c : ∀ i : ZMod 2, i+i+i+i+i = i := by decide
    simp only [pow_succ,pow_zero,one_mul,add,c]
  have e := p (a*b)
  rw [hab,rd,add,← p a,← p b,ha,hb,z,add_zero] at e
  exact one_ne_zero e

/-- Only powers of the listed positive prefixes are tested in the quotient. -/
theorem prefix_obstruction (f : E →* D) (sur : Function.Surjective f)
    (a b d : E) (nd : d ≠ 1) (dd : d*d = 1) (cent : ∀ g, Commute g d)
    (ker : ∀ z, f z = 1 → z = 1 ∨ z = d)
    (ha : a^5 = 1) (hb : b^5 = 1) (hab : (a*b)^5 = d)
    (gen : closure ({f a,f b} : Set D) = ⊤)
    (u : ℕ → W) (hu : ListsAll u) (t : ℕ → Bool) (start : StartLaw (f a) (f b))
    (rest : ∀ n, ev (f a) (f b) (cut u t n)^5 = 1) : ¬ Finite B := by
  intro fin
  have law := (presentation gen hu t).mpr ⟨start,rest⟩
  have ontoD : Function.Surjective (lift law (f a) (f b)) :=
    MonoidHom.range_eq_top.mp ((range_lift law _ _).trans gen)
  exact obstruction law f sur a b d nd dd cent ker ha hb hab (Finite.of_surjective _ ontoD)

#print axioms bit_sum
#print axioms obstruction
#print axioms prefix_obstruction
end Burnside5.Burnside.Morse
