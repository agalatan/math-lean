-- BurnsideCocycles/Prime.lean
import BurnsideCocycles.Rectangle
import BurnsideCocycles.Decay
import BurnsideCocycles.Walk
import BurnsideCocycles.Heat
import BurnsideCocycles.Powers
import BurnsideCocycles.Reduced

/-! No assumption that the representation is regular in this module. -/
noncomputable section
namespace Burnside
open Filter Finset
open scoped RealInnerProductSpace
variable {G E : Type*} [Group G] [DecidableEq G] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {π : Rep G E} {b : G → E} {S : Finset G} {m : ℕ}

theorem prime_test_zero (hm : m.Prime) (hexp : ∀ g : G, g ^ m = 1)
    (h1 : 1 ∈ S) (he : Expands S) (hb : Cocycle π b)
    (hh : ∑ s ∈ S, b s = 0) (a : G) {ξ : E} (hξ : FiniteMoment π ξ) :
    ⟪b a, ξ⟫ = 0 := by
  obtain ⟨ρ,hρ,hr,hd⟩ := heat_decay h1 he
  obtain ⟨L,hL,hw⟩ := diffuse_of_heat hb h1 hh hd
  obtain ⟨C,t,hC,ht,ht',hdec⟩ := moment_decay hξ hρ hr
  refine squeeze_geometric (B := ‖b a‖) (L := L) (C := C) m ht ht' ?_
  intro n
  obtain ⟨A,p,hp,hp1,hsmall,hz,hlen⟩ := hw n
  have hc := hdec n A p hp hp1 hsmall
  refine rectangle_bound hb hp hp1 hz a ξ hlen (by positivity)
    (by positivity) hm.pos (fun _ => m) (fun _ => hm.pos) (fun _ => le_rfl)
    (fun u w => split_sum hb u w (hexp _)) ?_ ?_
  · intro i hi hlt u _
    simp only [mask, ite_eq_left hlt]
    refine hc (fun z => ((a*u*z⁻¹)^i)⁻¹) ?_
    intro z y h
    exact inv_injective (mul_left_cancel (injective_pow_prime hm hexp hi hlt
      (inv_injective h)))
  · intro i hi hlt y _
    simp only [mask, ite_eq_left hlt]
    refine hc (fun u => ((a*u*y⁻¹)^i)⁻¹) ?_
    intro u v h
    exact mul_left_cancel (mul_right_cancel (injective_pow_prime hm hexp hi hlt
      (inv_injective h)))

/-- The diagonal tests can use different positive integer moments. -/
theorem prime_almostInner [CompleteSpace E] (hm : m.Prime)
    (hexp : ∀ g : G, g ^ m = 1) (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (he : Expands S)
    (htotal : ∀ w : E, (∀ ξ, FiniteMoment π ξ → ⟪w, ξ⟫ = 0) → w = 0)
    (hb : Cocycle π b) : AlmostInner π b :=
  almostInner_of_harmonic S hsym hgen
    (fun _ hc hh a => htotal _ fun _ => prime_test_zero hm hexp h1 he hc hh a) hb

end Burnside
