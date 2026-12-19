-- group-betti/GroupBetti/Burnside/Vanishing.lean
import GroupBetti.Burnside.BoundedProper
import GroupBetti.Burnside.ConjExpand
import GroupBetti.Burnside.FC
import GroupBetti.Burnside.FolnerRegular
import GroupBetti.Burnside.Gap
import GroupBetti.Burnside.OrbitHeat
import GroupBetti.Burnside.Rectangle
import GroupBetti.Burnside.Restriction

/-! # Vanishing for regular coefficients in bounded exponent -/

noncomputable section

/-! Vanishing of reduced first cohomology for regular Hilbert coefficients. -/

namespace GroupBetti.Burnside
open Finset
open scoped lp RealInnerProductSpace
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b : G → ℓ²(G,E)} {m : ℕ}

section Local
variable [DecidableEq G] {S : Finset G}

/-- Expansion and properness force each coordinate of a harmonic cocycle to vanish. -/
theorem coordinate_zero (hm : 0 < m) (hexp : ∀ g : G, g ^ m = 1)
    (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (he : Expands S) (hb : Cocycle (leftRegular G E) b)
    (hh : ∑ s ∈ S, b s = 0) (hproper : Proper b)
    (a x : G) (v : E) : ⟪b a, lp.single 2 x v⟫ = 0 := by
  have hc := proper_conj_expands h1 hsym hgen he hb hproper
  obtain ⟨ρ,hρ,hr,hd⟩ := conj_heat_decay h1 hc (fun s _ h => conj_class_infinite s h)
  obtain ⟨t, ht, ht', L, hL, hw⟩ := diffuse_of_conj_heat hb h1 hh hρ hr hd
  refine squeeze_geometric (B := ‖b a‖) (L := 2*L) (C := ‖v‖) m ht ht' ?_
  intro n
  obtain ⟨A,p,hp,hp1,hsmall,hz,hlen⟩ := hw (2*n)
  have bd : ∀ u ∈ A, ‖b u‖ ≤ (n:ℝ)*(2*L) := by
    intro u hu
    refine (hlen u hu).trans_eq ?_
    push_cast
    ring
  have hpw (h : G) (hi : (Set.range (fun z : G => z*h*z⁻¹)).Infinite) (y : G) :
      ∑ u ∈ A, (if u*h*u⁻¹=y then p u else 0) ≤ (t^n)^2 := by
    rw [← pow_mul, Nat.mul_comm]
    exact hsmall h hi y
  refine rectangle_bound hb hp hp1 hz a (lp.single 2 x v) bd (by positivity)
    (by positivity) hm r (fun w => r_positive hm (hexp w)) (fun w => r_le hm (hexp w))
    (fun u w => harmonic_split_sum S hsym hgen hb hh u w hm (hexp _)) ?_ ?_
  · intro i hi _ u _
    let D := fun z : G => i < r (a*u*z⁻¹*1)
    have hat := power_atom_inv A p hp (sq_nonneg (t^n)) hpw (a*u) 1 i D
      (fun z h => r_infinite hi h)
    have k := atom_bound (fun z => (((a*u)*z⁻¹*1)^i)⁻¹) D (show 0 ≤ t^n by positivity)
      hp hp1 hat x v
    simpa only [D, mul_one, mask, mul_comm (t^n)] using k
  · intro i hi _ y _
    let D := fun z : G => i < r (a*z*y⁻¹)
    have hat := power_atom A p hp (sq_nonneg (t^n)) hpw a y⁻¹ i D
      (fun z h => r_infinite hi h)
    have k := atom_bound (fun z => ((a*z*y⁻¹)^i)⁻¹) D (show 0 ≤ t^n by positivity)
      hp hp1 hat x v
    simpa only [D, mask, mul_comm (t^n)] using k

theorem harmonic_regular_zero [CompleteSpace E] (hm : 0 < m)
    (hexp : ∀ g : G, g ^ m = 1) (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hb : Cocycle (leftRegular G E) b) (hh : ∑ s ∈ S, b s = 0) :
    ∀ a : G, b a = 0 := by
  by_cases he : Expands S
  · rcases bounded_or_proper hm hexp (leftRegular_mixing G E) hb with ⟨v,hv⟩|hp
    · refine harmonic_almostInner_zero S hsym hgen hb hh ?_
      intro K ε hε
      exact ⟨v, fun g _ => by simpa [hv] using hε⟩
    · exact fun a => delta_separates (coordinate_zero hm hexp h1 hsym hgen he hb hh hp a)
  · exact folner_leftRegular S h1 hsym hgen he b hb hh

theorem regular_inner_of_expands [CompleteSpace E] (hm : 0 < m)
    (hexp : ∀ g : G, g ^ m = 1) (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (he : Expands S)
    (hb : Cocycle (leftRegular G E) b) : IsInner (leftRegular G E) b := by
  apply expanding_inner he
  exact almostInner_of_harmonic S hsym hgen
    (fun _ => harmonic_regular_zero hm hexp h1 hsym hgen) hb

end Local

/-- No cardinality, generation, amenability, or prime-exponent assumption. -/
theorem regular_almostInner [CompleteSpace E] (hm : 0 < m)
    (hexp : ∀ g : G, g ^ m = 1) (hb : Cocycle (leftRegular G E) b) :
    AlmostInner (leftRegular G E) b := by
  classical
  refine almostInner_of_exponent_fg ?_ hexp hb
  intro H _ _ hpow c hc
  obtain ⟨S,h1,hsym,hgen⟩ := exists_symmetric_generators H
  exact almostInner_of_harmonic S hsym hgen
    (fun _ => harmonic_regular_zero hm hpow h1 hsym hgen) hc

end GroupBetti.Burnside

end
