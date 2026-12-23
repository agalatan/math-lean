import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Group

/-!
# Lifting a surjective test through a nilpotent kernel

codex-2f29.  The hypotheses allow a different subgroup U at each generator.
The application to syllable radii and the marked diameter is on paper.
-/

namespace Wheel125.KernelLift

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

private theorem conj_of_comm {x y : G} {H : Subgroup G}
    (hy : y ∈ H) (h : ⁅x, y⁆ ∈ H) : x * y * x⁻¹ ∈ H := by
  simpa [commutatorElement_def] using H.mul_mem h hy

private theorem conjStep (K V U : Subgroup G) [K.Normal] (y : G)
    (hu : U ≤ V) (span : U ⊔ K = ⊤) (step : ∀ u ∈ U, y * u * y⁻¹ ∈ V)
    (x : G) (hx : x ∈ V ⊔ ⁅K,K⁆) : y * x * y⁻¹ ∈ V ⊔ ⁅K,K⁆ := by
  let H := V ⊔ ⁅K,K⁆
  have vH : V ≤ H := le_sup_left
  have kH : ⁅K,K⁆ ≤ H := le_sup_right
  obtain ⟨v, hv, d, hd, rfl⟩ := mem_sup_of_normal_right.mp hx
  obtain ⟨u, hU, k, hk, rfl⟩ := mem_sup_of_normal_right.mp
    (show v ∈ U ⊔ K by rw [span]; trivial)
  have hkv : k ∈ V := by
    simpa using V.mul_mem (V.inv_mem (hu hU)) hv
  obtain ⟨w, hw, t, ht, rfl⟩ := mem_sup_of_normal_right.mp
    (show y ∈ U ⊔ K by rw [span]; trivial)
  have htk : t * k * t⁻¹ ∈ H :=
    conj_of_comm (vH hkv) (kH (commutator_mem_commutator ht hk))
  have hk' : w * t * k * (w * t)⁻¹ ∈ H := by
    rw [show w * t * k * (w * t)⁻¹ = w * (t * k * t⁻¹) * w⁻¹ by group]
    exact H.mul_mem (H.mul_mem (vH (hu hw)) htk) (H.inv_mem (vH (hu hw)))
  rw [show w * t * (u * k * d) * (w * t)⁻¹ =
    (w * t * u * (w * t)⁻¹) * (w * t * k * (w * t)⁻¹) * (w * t * d * (w * t)⁻¹) by group]
  exact H.mul_mem (H.mul_mem (vH (step u hU)) hk') (kH (Normal.conj_mem _ hd _))

private theorem commProduct (H : Subgroup G) {v w k l : G}
    (hv : v ∈ H) (hw : w ∈ H) (hkw : k * w * k⁻¹ ∈ H)
    (hlv : l * v⁻¹ * l⁻¹ ∈ H) (hkl : ⁅k,l⁆ ∈ H) : ⁅v*k,w*l⁆ ∈ H := by
  rw [show ⁅v*k,w*l⁆ = v * (k*w*k⁻¹) * ⁅k,l⁆ * (l*v⁻¹*l⁻¹) * w⁻¹ by
    simp only [commutatorElement_def]; group]
  exact H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hv hkw) hkl) hlv) (H.inv_mem hw)

/-- A subgroup that covers the abelianization of K covers every nilpotent
quotient of K. Here K is normal in an ambient group and V may extend outside K. -/
theorem allLayers (K V : Subgroup G) [K.Normal] (base : V ⊔ ⁅K,K⁆ = ⊤) (n : ℕ) :
    V ⊔ K.lowerCentralSeries n = ⊤ := by
  induction n with
  | zero =>
    rw [lowerCentralSeries_zero]
    exact top_unique (base.ge.trans (sup_le_sup_left (commutator_le_left K K) V))
  | succ n ih =>
    rw [lowerCentralSeries_succ]
    let C := K.lowerCentralSeries n
    let H := V ⊔ ⁅C,K⁆
    have vH : V ≤ H := le_sup_left
    have cH : ⁅C,K⁆ ≤ H := le_sup_right
    have cK : C ≤ K := by
      simpa only [lowerCentralSeries_zero] using K.lowerCentralSeries_antitone (Nat.zero_le n)
    have decomp (x : G) (hx : x ∈ K) : ∃ v ∈ V ⊓ K, ∃ k ∈ C, v * k = x := by
      obtain ⟨v, hv, k, hk, rfl⟩ := mem_sup_of_normal_right.mp
        (show x ∈ V ⊔ C by rw [show V ⊔ C = ⊤ from ih]; trivial)
      exact ⟨v, ⟨hv, by simpa using K.mul_mem hx (K.inv_mem (cK hk))⟩, k, hk, rfl⟩
    refine top_unique (base.ge.trans (sup_le vH (commutator_le.mpr ?_)))
    intro x hx y hy
    obtain ⟨v, hv, k, hk, rfl⟩ := decomp x hx
    obtain ⟨w, hw, l, hl, rfl⟩ := decomp y hy
    exact commProduct H (vH hv.1) (vH hw.1)
      (conj_of_comm (vH hw.1) (cH (commutator_mem_commutator hk hw.2)))
      (conj_of_comm (H.inv_mem (vH hv.1)) (cH (commutator_mem_commutator hl (K.inv_mem hv.2))))
      (cH (commutator_mem_commutator hk (cK hl)))

/-- Each generator y may use a different local test subgroup U. If U and its
conjugate are in V and U covers the quotient by K, no finite nilpotent
layer of K can separate V from G once V covers the abelianization of G. -/
theorem kernelLift (K V : Subgroup G) [K.Normal] (Y : Set G)
    (gen : closure Y = ⊤) (symm : ∀ y ∈ Y, y⁻¹ ∈ Y)
    (span : V ⊔ K = ⊤) (ab : V ⊔ commutator G = ⊤)
    (localTest : ∀ y ∈ Y, ∃ U : Subgroup G,
      U ≤ V ∧ U ⊔ K = ⊤ ∧ ∀ u ∈ U, y * u * y⁻¹ ∈ V) (n : ℕ) :
    V ⊔ K.lowerCentralSeries n = ⊤ := by
  apply allLayers
  let H := V ⊔ ⁅K,K⁆
  have vH : V ≤ H := le_sup_left
  have kH : ⁅K,K⁆ ≤ H := le_sup_right
  have step (y : G) (hy : y ∈ Y) (x : G) (hx : x ∈ H) : y * x * y⁻¹ ∈ H := by
    obtain ⟨U, hu, su, sy⟩ := localTest y hy
    exact conjStep K V U y hu su sy x hx
  have hn : H.Normal := by
    apply normalizer_eq_top_iff.mp
    apply top_unique
    rw [← gen, closure_le]
    intro y hy
    apply mem_normalizer_iff.mpr
    intro x
    exact ⟨step y hy x, fun h ↦ by simpa [mul_assoc] using step y⁻¹ (symm y hy) _ h⟩
  refine top_unique (ab.ge.trans (sup_le vH ?_))
  rw [_root_.commutator_def]
  apply commutator_le.mpr
  intro x hx y hy
  obtain ⟨v, hv, k, hk, rfl⟩ := mem_sup_of_normal_right.mp
    (show x ∈ V ⊔ K by rw [span]; trivial)
  obtain ⟨w, hw, l, hl, rfl⟩ := mem_sup_of_normal_right.mp
    (show y ∈ V ⊔ K by rw [span]; trivial)
  exact commProduct H (vH hv) (vH hw)
    (Normal.conj_mem _ (vH hw) k) (Normal.conj_mem _ (H.inv_mem (vH hv)) l)
    (kH (commutator_mem_commutator hk hl))

end Wheel125.KernelLift

#print axioms Wheel125.KernelLift.allLayers
#print axioms Wheel125.KernelLift.kernelLift
