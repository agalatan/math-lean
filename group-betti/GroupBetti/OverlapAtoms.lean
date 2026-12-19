-- group-betti/GroupBetti/OverlapAtoms.lean
import GroupBetti.OverlapBlocks
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! # Finite-sample probability of a bad configuration in Lemma 8
No asymptotic notation: the explicit prefactor counts only the label and index choices. -/

namespace MW.Overlap
open Finset
open scoped Classical
noncomputable section

variable {G Ω ι : Type*} [Group G] [Fintype Ω]

/-- Any finite path law. -/
structure Law (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

def Law.pr (μ : Law Ω) (A : Ω → Prop) : ℝ := ∑ ω, if A ω then μ.w ω else 0

theorem Law.nonneg (μ : Law Ω) (A : Ω → Prop) : 0 ≤ μ.pr A :=
  sum_nonneg fun ω _ => by split <;> simp [μ.pos]

theorem Law.mono (μ : Law Ω) {A C : Ω → Prop} (hle : ∀ ω, A ω → C ω) :
    μ.pr A ≤ μ.pr C := by
  apply sum_le_sum
  intro ω _
  by_cases ha : A ω
  · simp [ha, hle ω ha]
  · simp only [ha, ite_false]
    split <;> simp [μ.pos]

theorem Law.cover (μ : Law Ω) {A : Ω → Prop} (I : Finset ι) (D : ι → Ω → Prop)
    (hcover : ∀ ω, A ω → ∃ i ∈ I, D i ω) (r : ℝ) (hd : ∀ i ∈ I, μ.pr (D i) ≤ r) :
    μ.pr A ≤ (I.card : ℝ) * r := by
  calc
    _ ≤ ∑ i ∈ I, μ.pr (D i) := by
      unfold Law.pr
      rw [sum_comm]
      apply sum_le_sum
      intro ω _
      have h : ∀ i ∈ I, 0 ≤ if D i ω then μ.w ω else 0 := by
        intro i _; split <;> simp [μ.pos]
      split
      · rename_i hω
        obtain ⟨i,hi,hi'⟩ := hcover ω hω
        exact (ite_eq_left hi' : (if D i ω then μ.w ω else 0) = _).symm.le.trans
          (single_le_sum h hi)
      · exact sum_nonneg h
    _ ≤ _ := by simpa only [nsmul_eq_mul] using sum_le_card_nsmul I (fun i => μ.pr (D i)) r hd

theorem Law.union (μ : Law Ω) (A C : Ω → Prop) :
    μ.pr (fun ω => A ω ∨ C ω) ≤ μ.pr A + μ.pr C := by
  unfold Law.pr
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro ω _
  by_cases ha : A ω <;> by_cases hc : C ω <;> simp [ha,hc,μ.pos]

/-- Disintegrate over the possible exterior increments. It suffices to check
the bound on fibres represented by a member of the event. -/
theorem Law.by_fibres (μ : Law Ω) {Y : Type*} (q : Ω → Y)
    (A : Ω → Prop) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, A x → μ.pr (fun ω => q ω = q x ∧ A ω) ≤ r * μ.pr (fun ω => q ω = q x)) :
    μ.pr A ≤ r := by
  let I := univ.image q
  have maps : ∀ ω ∈ (univ : Finset Ω), q ω ∈ I := fun ω hω => mem_image_of_mem q hω
  have key (z : Y) : μ.pr (fun ω => q ω = z ∧ A ω) ≤ r * μ.pr (fun ω => q ω = z) := by
    by_cases hz : ∃ x, q x = z ∧ A x
    · obtain ⟨x,hx,hA⟩ := hz
      rw [← hx]
      exact h x hA
    · have hnot (x : Ω) : ¬ (q x = z ∧ A x) := fun hx => hz ⟨x,hx⟩
      have hz0 : μ.pr (fun ω => q ω = z ∧ A ω) = 0 := by simp [Law.pr, hnot]
      rw [hz0]
      exact mul_nonneg hr (μ.nonneg _)
  have part (z : Y) : μ.pr (fun ω => q ω = z ∧ A ω) =
      ∑ ω ∈ univ with q ω = z, if A ω then μ.w ω else 0 := by
    rw [sum_filter]
    unfold Law.pr
    apply sum_congr rfl
    intro ω _
    by_cases e : q ω = z <;> simp [e]
  have base (z : Y) : μ.pr (fun ω => q ω = z) = ∑ ω ∈ univ with q ω = z, μ.w ω := by
    rw [sum_filter]; rfl
  calc
    _ = ∑ z ∈ I, μ.pr (fun ω => q ω = z ∧ A ω) := by
      simp_rw [part]
      exact (sum_fiberwise_of_maps_to maps _).symm
    _ ≤ ∑ z ∈ I, r * μ.pr (fun ω => q ω = z) := sum_le_sum fun z _ => key z
    _ = r := by
      rw [← mul_sum]
      simp_rw [base]
      rw [sum_fiberwise_of_maps_to maps, μ.total, mul_one]

def exterior (P : Ω → ℕ → G) (u v : ℕ) (ω : Ω) : (ℕ → G) → Prop :=
  Out u v (P ω)

omit [Fintype Ω] in
theorem exterior_eq (P : Ω → ℕ → G) (u v : ℕ) (ω x : Ω) :
    exterior P u v ω = exterior P u v x ↔ Out u v (P ω) (P x) := by
  constructor
  · intro h
    change Out u v (P ω) = Out u v (P x) at h
    rw [h]
    exact Out.refl _ _ _
  · intro h
    funext Q
    exact propext ⟨h.symm.trans, h.trans⟩

/-- Only atoms on blocks of at least t steps are needed. Uniform ordinary
and nontrivial conjugation atoms may use a common upper bound r. -/
structure AtomBounds (μ : Law Ω) (P : Ω → ℕ → G) (len : G → ℕ)
    (n t B : ℕ) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  short : ∀ ω, ∀ v ≤ n, ∀ x, len ((P ω v)⁻¹ * x * P ω v) ≤ len x + 2*n
  ordinary : ∀ u v, u+t ≤ v → v ≤ n → ∀ x z,
    μ.pr (fun ω => exterior P u v ω = exterior P u v x ∧ seg (P ω) u v = z) ≤
      r * μ.pr (fun ω => exterior P u v ω = exterior P u v x)
  conjugation : ∀ u v, u+t ≤ v → v ≤ n → ∀ x a b, a ≠ 1 → len a ≤ B + 2*n →
    μ.pr (fun ω => exterior P u v ω = exterior P u v x ∧
      seg (P ω) u v * a * (seg (P ω) u v)⁻¹ = b) ≤
      r * μ.pr (fun ω => exterior P u v ω = exterior P u v x)

variable {μ : Law Ω} {P : Ω → ℕ → G} {len : G → ℕ} {n t B : ℕ} {r : ℝ}

theorem AtomBounds.fixed (H : AtomBounds μ P len n t B r) (y : G)
    (j k : ℕ) (hk : k ≤ n) (a b : G) :
    μ.pr (fun ω => FixedPair (P ω) y t j k a b) ≤ r := by
  by_cases h : j+t ≤ k
  · apply μ.by_fibres (exterior P j k) _ H.nonneg
    intro x _
    exact (μ.mono (fun _ hw => ⟨hw.1,hw.2.2⟩)).trans
      (H.ordinary j k h hk x (y * a⁻¹ * b * y⁻¹))
  · simpa [Law.pr, FixedPair,h] using H.nonneg

theorem AtomBounds.pair (H : AtomBounds μ P len n t B r) (ht : 1 ≤ t) (y : G)
    (j k i l : ℕ) (hk : k ≤ n) (hi : i ≤ n) (hl : l ≤ n) (a b : G) :
    μ.pr (fun ω => BadPair (P ω) y t B len j k i l a b) ≤ r := by
  by_cases hex : ∃ ω, BadPair (P ω) y t B len j k i l a b
  · obtain ⟨w, hw⟩ := hex
    obtain ⟨u,v,huv,hv,hor⟩ := classify ht hw.1 hw.2.2.2.2 hk hi hl
    apply μ.by_fibres (exterior P u v) _ H.nonneg
    intro x hx
    rcases hor with lone | ⟨hj,hi',hk',hl'⟩
    · refine le_trans ?_ (H.ordinary u v huv hv x (seg (P x) u v))
      apply μ.mono
      rintro ω ⟨he,hω⟩
      exact ⟨he,hω.block hx ((exterior_eq P u v ω x).mp he) lone⟩
    · refine le_trans ?_ (H.conjugation u v huv hv x _ (shoulder (P x) u j i y a) (hx.ne_one v)
        (hx.short v n (H.short x v hv)))
      apply μ.mono
      rintro ω ⟨he,hω⟩
      refine ⟨he,?_⟩
      obtain ⟨el,er⟩ := ((exterior_eq P u v ω x).mp he).shoulders y a b hj hi' hk' hl'
      rw [← el,← er]
      exact hω.aligned u v
  · push Not at hex
    simpa [Law.pr,hex] using H.nonneg

theorem AtomBounds.badFixed (H : AtomBounds μ P len n t B r) (y : G) (E : Finset G) :
    μ.pr (fun ω => ¬ GoodFixed (P ω) y n t E) ≤
      ((n : ℝ)+1)^2 * E.card^2 * r := by
  let I := range (n+1)
  let A := I ×ˢ I ×ˢ E ×ˢ E
  let F : (ℕ × ℕ × G × G) → Ω → Prop :=
    fun ⟨j,k,a,b⟩ ω => FixedPair (P ω) y t j k a b
  have hc : (A.card : ℝ) = ((n : ℝ)+1)^2 * (E.card : ℝ)^2 := by
    simp [A,I,card_product]
    ring
  rw [← hc]
  apply Law.cover _ A F
  · intro ω hw
    unfold GoodFixed at hw
    push Not at hw
    obtain ⟨j,hj,k,hk,a,ha,b,hb,hp⟩ := hw
    exact ⟨(j,k,a,b),by simp [A,I,hj,hk,ha,hb,Nat.lt_succ_iff],hp⟩
  · rintro ⟨j,k,a,b⟩ h
    simp [A,I,Nat.lt_succ_iff] at h
    exact H.fixed y j k h.2.1 a b

theorem AtomBounds.badSelf (H : AtomBounds μ P len n t B r) (ht : 1 ≤ t) (y : G) (D : Finset G) :
    μ.pr (fun ω => ¬ GoodSelf (P ω) y n t B D len) ≤
      ((n : ℝ)+1)^4 * D.card^2 * r := by
  let I := range (n+1)
  let A := I ×ˢ I ×ˢ I ×ˢ I ×ˢ D ×ˢ D
  let F : (ℕ × ℕ × ℕ × ℕ × G × G) → Ω → Prop :=
    fun ⟨j,k,i,l,a,b⟩ ω => BadPair (P ω) y t B len j k i l a b
  have hc : (A.card : ℝ) = ((n : ℝ)+1)^4 * (D.card : ℝ)^2 := by
    simp [A,I,card_product]
    ring
  rw [← hc]
  apply Law.cover _ A F
  · intro ω hw
    unfold GoodSelf at hw
    push Not at hw
    obtain ⟨j,hj,k,hk,i,hi,l,hl,a,ha,b,hb,hp⟩ := hw
    exact ⟨(j,k,i,l,a,b),by simp [A,I,hj,hk,hi,hl,ha,hb,Nat.lt_succ_iff],hp⟩
  · rintro ⟨j,k,i,l,a,b⟩ h
    simp [A,I,Nat.lt_succ_iff] at h
    exact H.pair ht y j k i l h.2.1 h.2.2.1 h.2.2.2.1 a b

/-- Lemma 8 with an explicit prefactor. The witness labels need no length bound. -/
theorem AtomBounds.failure (H : AtomBounds μ P len n t B r) (ht : 1 ≤ t)
    (y : G) (E D : Finset G) :
    μ.pr (fun ω =>
      (∃ g : G, t < ((range (n+1)).filter fun j =>
        ∃ a ∈ E, P ω j * y = g * a).card) ∨
      (∃ g : G, g ≠ 1 ∧ len g ≤ B ∧ 2 * (4 * t + 1) <
        ((range (n+1)).filter fun j => ∃ i ≤ n, ∃ a ∈ D, P ω j * y = g * P ω i * a).card)) ≤
      (((n : ℝ)+1)^2 * E.card^2 + ((n : ℝ)+1)^4 * D.card^2) * r := by
  rw [add_mul]
  refine le_trans ?_ ((μ.union (fun ω => ¬ GoodFixed (P ω) y n t E)
    (fun ω => ¬ GoodSelf (P ω) y n t B D len)).trans
    (add_le_add (H.badFixed y E) (H.badSelf ht y D)))
  apply μ.mono
  rintro ω (⟨g,hg⟩|⟨g,hg,hB,h⟩)
  · exact Or.inl fun good => not_lt_of_ge (fixed_hits (P ω) y n t E ht good g) hg
  · exact Or.inr fun good => not_lt_of_ge (self_hits (P ω) y n t B D len ht good g hg hB) h

end
end MW.Overlap
