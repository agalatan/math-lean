-- group-betti/GroupBetti/Burnside/Consequences.lean
import GroupBetti.Burnside.FreeBurnside
import GroupBetti.Burnside.Golden
import GroupBetti.Burnside.Prime
import GroupBetti.Burnside.Transfer
import GroupBetti.Burnside.Vanishing

/-! # Cohomology and fixed points for groups of bounded exponent -/

noncomputable section

/-! ## Main theorems and specializations to the ordinary free Burnside group -/

namespace GroupBetti.Burnside
open scoped lp RealInnerProductSpace Pointwise
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {π : Rep G E} {b : G → E} {m : ℕ}

/-- The actual quotient of cocycles by the closure of coboundaries is zero. -/
theorem regular_reduced_zero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1) :
    Subsingleton (ReducedH1 (leftRegular G E)) :=
  reducedH1_zero fun _ hb => regular_almostInner hm hexp hb

/-- Scalar regular theorem with the approximation condition written out. -/
theorem regular_approximation (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1)
    (c : G → ℓ²(G,ℝ)) (hc : ∀ g h : G, c (g*h) = c g + regular G g (c h)) :
    ∀ K : Finset G, ∀ ε : ℝ, 0 < ε → ∃ v : ℓ²(G,ℝ), ∀ g ∈ K,
      ‖c g - (v - regular G g v)‖ < ε :=
  regular_almostInner (E := ℝ) hm hexp (b := c) hc

/-- The order-five constant is attained in golden_sharp_example. -/
theorem sharp_five (hexp : ∀ g : G, g ^ 5 = 1) (hmix : Mixing π) (hb : Cocycle π b)
    {C : ℝ} (hC : {g | ‖b g‖ ≤ C}.Infinite) :
    IsInner π b ∧ ∀ g, 4 * ‖b g‖ ^ 2 ≤ (5 + Real.sqrt 5) * C ^ 2 := by
  have hi := bounded_inner hb (bounded_of_infinite_ball hb hmix (by decide : 0 < 5) hexp hC)
  exact ⟨hi, fun g => golden_uniform hmix hi hC (hexp g)⟩

theorem regular_reduced_B25 :
    Subsingleton (ReducedH1 (regular (FreeBurnside 2 5))) :=
  regular_reduced_zero ℝ (by decide : 0 < 5) (FreeBurnside.pow_eq_one 2 5)

theorem mixing_B25 {π : Rep (FreeBurnside 2 5) E} {c : FreeBurnside 2 5 → E}
    (hmix : Mixing π) (hc : Cocycle π c) : IsInner π c ∨ Proper c :=
  bounded_or_proper (by decide : 0 < 5) (FreeBurnside.pow_eq_one 2 5) hmix hc

theorem prime_reduced_zero [DecidableEq G] {S : Finset G}
    (hm : m.Prime) (hexp : ∀ g : G, g ^ m = 1)
    (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (he : Expands S)
    (htotal : ∀ w : E, (∀ ξ, FiniteMoment π ξ → ⟪w, ξ⟫ = 0) → w = 0) :
    Subsingleton (ReducedH1 π) :=
  reducedH1_zero fun _ hb => prime_almostInner hm hexp h1 hsym hgen he htotal hb

omit [CompleteSpace E] in
theorem square_row_zero [DecidableEq G] {S : Finset G}
    (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1)
    (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle π b) (hh : ∑ s ∈ S, b s = 0) {ξ : E}
    (hξ : ∀ s ∈ S, Memℓp (fun x => ⟪π x ξ, b s⟫) 2) :
    ∀ g x : G, ⟪π x ξ, b g⟫ = 0 :=
  harmonic_coeff_zero S hgen (fun _ => harmonic_regular_zero hm hexp h1 hsym hgen) hb hh hξ

/-- No symmetry or generation hypothesis on the expanding finite set. -/
theorem regular_inner_of_finite_expansion [DecidableEq G] {S : Finset G}
    (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1) (he : Expands S)
    {c : G → ℓ²(G,E)} (hc : Cocycle (leftRegular G E) c) :
    IsInner (leftRegular G E) c :=
  expanding_inner he (regular_almostInner hm hexp hc)

/-- The complex-valued left regular representation, viewed as a real isometry.
The cocycle law and the topology of approximation do not change under realification. -/
theorem complex_regular_zero (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1) :
    Subsingleton (ReducedH1 (leftRegular G ℂ)) :=
  regular_reduced_zero ℂ hm hexp

/-- Either a given regular cocycle has a fixed point, or every finite test
admits nonempty finite sets with arbitrarily small relative growth. -/
theorem regular_fixed_or_folner [DecidableEq G]
    (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1) {c : G → ℓ²(G,E)}
    (hc : Cocycle (leftRegular G E) c) :
    IsInner (leftRegular G E) c ∨
      ∀ S : Finset G, ∀ ε : ℝ, 0 < ε → ∃ A : Finset G, A.Nonempty ∧
        ((S * A).card : ℝ) < (1 + ε) * (A.card : ℝ) := by
  by_cases hi : IsInner (leftRegular G E) c
  · exact Or.inl hi
  refine Or.inr fun S ε hε => ?_
  have hn : ¬Expands S := fun he => hi (regular_inner_of_finite_expansion hm hexp he hc)
  unfold Expands at hn
  push Not at hn
  obtain ⟨A,hA⟩ := hn ε hε
  refine ⟨A, ?_, hA⟩
  by_contra ha
  rw [Finset.not_nonempty_iff_eq_empty.mp ha, Finset.card_empty, Nat.cast_zero, mul_zero] at hA
  exact (Nat.cast_nonneg _).not_gt hA

end GroupBetti.Burnside

end
