-- group-betti/GroupBetti/ConjGap.lean
import GroupBetti.ConjGapBase
import GroupBetti.Tail

/-! # Conjugation expansion from nonvanishing reduced regular cohomology

There is no properness hypothesis. The representation may be a regular
representation with arbitrary Hilbert multiplicity.
-/

namespace GroupBetti.Burnside
open Finset
open scoped lp

variable {G E : Type*} [Group G] [DecidableEq G] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Finset G}

/-- Strict growth of finite subsets of infinite orbits absorbs a fixed
finite exceptional set. -/
theorem conj_expands_of_off (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    {K : Finset G} (h : ConjExpands S (fun x => x ∉ K)) :
    ConjExpands S (fun g => (Set.range fun s : G => s*g*s⁻¹).Infinite) := by
  obtain ⟨δ, hd, hx⟩ := h
  refine ⟨δ / (1 + (1+δ) * K.card), by positivity, fun A hA => ?_⟩
  rcases A.eq_empty_or_nonempty with h|ha
  · rw [h, card_empty, Nat.cast_zero, mul_zero]; positivity
  have high : (A.card : ℝ) + 1 ≤ (conjSet S A).card := by
    exact_mod_cast conjSet_grows h1 hsym hgen A ha hA
  have hsub : conjSet S (A \ K) ⊆ conjSet S A := by
    intro x h
    obtain ⟨s, hs, hmem⟩ := mem_biUnion.mp h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hmem
    exact mem_biUnion.mpr ⟨s, hs, mem_image.mpr ⟨y, (mem_sdiff.mp hy).1, rfl⟩⟩
  have h1' : (1+δ) * ((A \ K).card : ℝ) ≤ (conjSet S A).card :=
    (hx _ fun g hg => (mem_sdiff.mp hg).2).trans (Nat.cast_le.mpr (card_le_card hsub))
  have hcard : (A.card : ℝ) ≤ (A \ K).card + (K.card : ℝ) := by
    exact_mod_cast (show A.card ≤ (A \ K).card + K.card from card_le_card_sdiff_add_card)
  rw [add_mul, one_mul, div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  have h' := mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ 1+δ)
  have h'' := mul_le_mul_of_nonneg_right high (by positivity : 0 ≤ (1+δ)*(K.card : ℝ))
  linarith

/-- The mixing argument only needs expansion on high cocycle values. -/
theorem mixing_conj_off {π : Rep G E} {b : G → E}
    (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hm : Mixing π) (hb : Cocycle π b) (hh : ∑ s ∈ S, b s = 0)
    (hne : ∃ g, b g ≠ 0) (he : ∃ C : ℝ, ConjExpands S (fun x => C < ‖b x‖)) :
    ∃ K : Finset G, ConjExpands S (fun x => x ∉ K) := by
  obtain ⟨D,hD,hf⟩ := conj_norm_control h1 hb
  obtain ⟨K,e,hp,hk⟩ := conj_pairing_positive hsym hgen hm hb hh hne
  refine ⟨K, conj_tail_expands (f:=fun x => ‖b x‖) h1 hD hf he
    (sum_nonneg fun s (_ : s ∈ S) => norm_nonneg (b s)) hp ?_⟩
  exact fun R _ B => conj_pairing_bound hf hh hk R B

/-- A nonzero harmonic regular cocycle forces conjugation expansion on
the complement of a finite set. -/
theorem harmonic_conj_off (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {b : G → ℓ²(G,E)}
    (hb : Cocycle (leftRegular G E) b) (hh : ∑ s ∈ S, b s = 0) (hne : ∃ g, b g ≠ 0) :
    ∃ K : Finset G, ConjExpands S (fun x => x ∉ K) := by
  have he : Expands S := by
    by_contra hn
    obtain ⟨g,hg⟩ := hne
    exact hg (folner_leftRegular S h1 hsym hgen hn b hb hh g)
  obtain ⟨C,_,hC⟩ := cocycle_conj_off h1 he hb
  exact mixing_conj_off h1 hsym hgen (leftRegular_mixing G E) hb hh hne ⟨C,hC⟩

theorem harmonic_conj_expands (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) {b : G → ℓ²(G,E)}
    (hb : Cocycle (leftRegular G E) b) (hh : ∑ s ∈ S, b s = 0) (hne : ∃ g, b g ≠ 0) :
    ConjExpands S (fun g => (Set.range fun s : G => s*g*s⁻¹).Infinite) := by
  obtain ⟨_,hk⟩ := harmonic_conj_off h1 hsym hgen hb hh hne
  exact conj_expands_of_off h1 hsym hgen hk

/-- Formulated directly in terms of the topological quotient by the
closure of the coboundaries. -/
theorem nonzero_reduced_conj_expands [CompleteSpace E]
    (h1 : 1 ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hne : Nontrivial (ReducedH1 (leftRegular G E))) :
    ConjExpands S (fun g => (Set.range fun s : G => s*g*s⁻¹).Infinite) := by
  by_contra hn
  have hz : Subsingleton (ReducedH1 (leftRegular G E)) := by
    apply reducedH1_zero
    intro b hb
    refine almostInner_of_harmonic S hsym hgen ?_ hb
    intro c hc hh g
    by_contra hg
    exact hn (harmonic_conj_expands h1 hsym hgen hc hh ⟨g,hg⟩)
  obtain ⟨u,v,huv⟩ := hne
  exact huv (hz.elim _ _)

end GroupBetti.Burnside
