-- codex-2f29
import Radius

/-! If B is finite, all positive-definite tests on the free group stabilize
simultaneously. Beating a finite bound at unbounded radii needs no uniform margin. -/
namespace StarPhase
open Star
open scoped ComplexOrder

private theorem schreier (t : B → F) (K : Subgroup F)
    (h : ∀ (j : B) (i : Bool), t j * FreeGroup.of i * (t (j * π (FreeGroup.of i)))⁻¹ ∈ K)
    (g : F) : ∀ j : B, t j * g * (t (j * π g))⁻¹ ∈ K := by
  induction g using FreeGroup.induction_on with
  | one => intro j; simp
  | of i => exact fun j => h j i
  | inv_of i ih =>
    intro j
    simpa [mul_assoc] using K.inv_mem (ih (j * (π (FreeGroup.of i))⁻¹))
  | mul g l ih il =>
    intro j
    simpa [mul_assoc] using K.mul_mem (ih j) (il (j * π g))

/-- Finiteness forces all based powers to be generated at one finite radius. -/
theorem finite_stage (fin : Finite B) (len : F → ℕ) :
    ∃ n, ∀ g, π g = 1 → g ∈ level ∅ len n := by
  classical
  let _ : Finite B := fin
  let _ := Fintype.ofFinite B
  have sur : Function.Surjective π := QuotientGroup.mk'_surjective _
  choose r hr using sur
  let t (j : B) := (r 1)⁻¹ * r j
  have ht (j : B) : π (t j) = j := by simp [t, hr]
  let w (a : B × Bool) := t a.1 * FreeGroup.of a.2 * (t (a.1 * π (FreeGroup.of a.2)))⁻¹
  have each (a : B × Bool) : ∃ n, w a ∈ level ∅ len n := by
    apply (mem_iff_level _ _ _).mp
    have e : π (w a) = 1 := by simp [w, ht]
    rw [e]
    exact Subgroup.one_mem _
  choose f hf using each
  let n := Finset.univ.sup f
  have hw (a : B × Bool) : w a ∈ level ∅ len n := by
    have le : f a ≤ n := Finset.le_sup (f := f) (Finset.mem_univ a)
    have sub : level ∅ len (f a) ≤ level ∅ len n := by
      apply Subgroup.closure_mono
      rintro u (hu | ⟨q,hq,rfl⟩)
      · exact Or.inl hu
      · exact Or.inr ⟨q, le_trans hq le, rfl⟩
    exact sub (hf a)
  refine ⟨n, fun g hg => ?_⟩
  have h := schreier t (level ∅ len n) (fun j i => hw (j,i)) g 1
  simpa [hg,t] using h

/-- All feasible functions descend simultaneously, including non-tracial states. -/
theorem finite_pd_stage (fin : Finite B) (len : F → ℕ) :
    ∃ n, ∀ ψ : F → ℂ, PD ψ → (∀ u, len u ≤ n → ψ (u^5) = 1) →
      ∃ φ : B → ℂ, PD φ ∧ (∀ g, φ (π g) = ψ g) := by
  obtain ⟨n,hn⟩ := finite_stage fin len
  refine ⟨n, fun ψ h hp => ?_⟩
  have kill (g : F) (e : π g = 1) : ψ g = 1 := by
    refine h.localPD.closure ?_ (hn g e)
    rintro u (hu | ⟨q,hq,rfl⟩)
    · contradiction
    · exact hp q hq
  have eq (a b : F) (e : π a = π b) : ψ a = ψ b := by
    have m := kill (a⁻¹*b) (by simp [e])
    have u : star (ψ (a⁻¹*b)) * ψ (a⁻¹*b) = 1 := by rw [m, star_one, one_mul]
    simpa [m] using (h.localPD.left u a).symm
  have sur : Function.Surjective π := QuotientGroup.mk'_surjective _
  choose r hr using sur
  refine ⟨ψ ∘ r, ⟨?_,?_⟩, fun g => eq _ g (hr _)⟩
  · exact kill _ (hr 1)
  · have e : gram (ψ ∘ r) = (gram ψ).submatrix r r := by
      ext i j
      exact eq _ _ (by simp [hr])
    rw [e]
    exact h.2.submatrix r

/-- 'better' can be a strict score inequality. No margin is assumed. -/
theorem infinite_of_strict_stages (len : F → ℕ) (better : (F → ℂ) → Prop)
    (upper : Finite B → ∀ φ : B → ℂ, PD φ → ¬better (φ ∘ π))
    (stages : ∀ n, ∃ ψ : F → ℂ, PD ψ ∧ (∀ u, len u ≤ n → ψ (u^5) = 1) ∧ better ψ) :
    Infinite B := by
  apply not_finite_iff_infinite.mp
  intro fin
  obtain ⟨n,h⟩ := finite_pd_stage fin len
  obtain ⟨ψ,hψ,hp,hb⟩ := stages n
  obtain ⟨φ,hφ,e⟩ := h ψ hψ hp
  exact upper fin φ hφ ((show φ ∘ π = ψ from funext e).symm ▸ hb)

#print axioms StarPhase.finite_pd_stage
#print axioms StarPhase.infinite_of_strict_stages
end StarPhase
