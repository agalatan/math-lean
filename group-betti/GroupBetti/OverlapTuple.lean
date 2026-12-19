-- group-betti/GroupBetti/OverlapTuple.lean
import GroupBetti.OverlapIID
import GroupBetti.Shortcut

/-! # One overlap estimate for a whole tuple of independent walks
This bound is uniform over all words. Only the number of copies, steps and
available labels is counted. Includes exclusion of coincidences of endpoints
with coefficients in either orientation.
-/
namespace GroupBetti.MW.Overlap
open Finset
open scoped Classical
noncomputable section

variable {G Ω I : Type*} [Group G] [Fintype Ω] [Fintype I] [DecidableEq I]
  {μ : Law Ω} {P : Ω → ℕ → G} {len : G → ℕ} {n t B : ℕ} {r : ℝ}

theorem AtomBounds.endpoint (H : AtomBounds μ P len n t B r)
    (htn : t ≤ n) (hp : ∀ ω, P ω 0 = 1) (z : G) :
    μ.pr (fun ω => P ω n = z) ≤ r := by
  apply μ.by_fibres (exterior P 0 n) _ H.nonneg
  intro x _
  refine le_trans ?_ (H.ordinary 0 n (by omega) le_rfl x z)
  apply μ.mono
  rintro ω ⟨eq,h⟩
  exact ⟨eq,by simp [seg,hp,h]⟩

theorem AtomBounds.badEndpoint (H : AtomBounds μ P len n t B r)
    (htn : t ≤ n) (hp : ∀ ω, P ω 0 = 1) (A : Finset G) :
    μ.pr (fun ω => ¬(P ω n ∉ A ∧ (P ω n)⁻¹ ∉ A)) ≤
      (A.card : ℝ) * (r+r) := by
  apply μ.cover A (fun a ω => P ω n = a ∨ P ω n = a⁻¹)
  · intro ω he
    by_cases h : P ω n ∈ A
    · exact ⟨P ω n,h,.inl rfl⟩
    · have h' : (P ω n)⁻¹ ∈ A := by by_contra h'; exact he ⟨h,h'⟩
      exact ⟨_,h',.inr (inv_inv _).symm⟩
  · intro a _
    exact (μ.union (fun ω => P ω n = a) (fun ω => P ω n = a⁻¹)).trans
      (add_le_add (H.endpoint htn hp a) (H.endpoint htn hp a⁻¹))

omit [Fintype I] [DecidableEq I] in
theorem card_along (Q : I → ℕ → G) (n : ℕ) (E : Finset G) (v : I) :
    (MW.along Q n E v).card ≤ (n+1)*E.card := by
  unfold MW.along
  simpa only [card_range] using
    card_biUnion_le_card_mul (range (n+1)) (fun j => E.image (fun a => Q v j * a))
      E.card (fun _ _ => card_image_le)

theorem AtomBounds.badOff (H : AtomBounds μ P len n t B r)
    (y : G) (E : Finset G) {u v : I} (hne : u ≠ v) :
    (μ.iid I).pr (fun ω => ¬GoodFixed (P (ω u)) y n t (MW.along (fun i => P (ω i)) n E v))
      ≤ ((n : ℝ)+1)^4 * E.card^2 * r := by
  apply μ.pair hne (fun ξ η => ¬GoodFixed (P ξ) y n t (MW.along P n E η))
  intro η
  refine (H.badFixed y (MW.along P n E η)).trans ?_
  have h : ((MW.along P n E η).card : ℝ) ≤ ((n:ℝ)+1)*E.card := by
    exact_mod_cast card_along P n E η
  calc
    _ ≤ ((n:ℝ)+1)^2 * (((n:ℝ)+1)*E.card)^2 * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) h _) (sq_nonneg _)) H.nonneg
    _ = _ := by ring

/-- All four families of conditions needed by the deterministic argument. -/
structure GoodTuple (Q : I → ℕ → G) (A : Finset G) (y : G)
    (n t B : ℕ) (E : Finset G) (len : G → ℕ) : Prop where
  endpts : ∀ u, Q u n ∉ A ∧ (Q u n)⁻¹ ∉ A
  fixed : ∀ u, GoodFixed (Q u) y n t E
  off : ∀ u v, u ≠ v → GoodFixed (Q u) y n t (MW.along Q n E v)
  self : ∀ u, GoodSelf (Q u) y n t B E len

/-- Explicit polynomial prefactor in the tuple estimate. -/
def cost (k n a e : ℕ) : ℝ :=
  (k:ℝ)*(2*a + ((n:ℝ)+1)^2 * (e:ℝ)^2 + ((n:ℝ)+1)^4 * (e:ℝ)^2) +
      (k:ℝ)^2 * ((n:ℝ)+1)^4 * (e:ℝ)^2

/-- Uniform over all copies and all ordered pairs of distinct copies. -/
theorem AtomBounds.tuple (H : AtomBounds μ P len n t B r) (ht : 1 ≤ t)
    (htn : t ≤ n) (hp : ∀ ω, P ω 0 = 1) (I : Type*) [Fintype I] [DecidableEq I]
    (y : G) (A E : Finset G) :
    (μ.iid I).pr (fun ω => ¬GoodTuple (fun i => P (ω i)) A y n t B E len)
      ≤ cost (Fintype.card I) n A.card E.card * r := by
  let V (x : Ω) : Prop := ¬(P x n ∉ A ∧ (P x n)⁻¹ ∉ A) ∨
    ¬GoodFixed (P x) y n t E ∨ ¬GoodSelf (P x) y n t B E len
  let W (p : I × I) (ω : I → Ω) : Prop := p.1 ≠ p.2 ∧
    ¬GoodFixed (P (ω p.1)) y n t (MW.along (fun i => P (ω i)) n E p.2)
  let α : ℝ := A.card * (r+r) + (((n:ℝ)+1)^2 * E.card^2 * r + ((n:ℝ)+1)^4 * E.card^2 * r)
  let β : ℝ := ((n:ℝ)+1)^4 * E.card^2 * r
  have hv : μ.pr V ≤ α := by
    unfold V α
    refine le_trans (μ.union _ _) (add_le_add (H.badEndpoint htn hp A) ?_)
    exact (μ.union _ _).trans (add_le_add (H.badFixed y E) (H.badSelf ht y E))
  have hw (p : I × I) : (μ.iid I).pr (W p) ≤ β := by
    rcases p with ⟨u,v⟩
    by_cases he : u = v
    · have hb : 0 ≤ β := mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) H.nonneg
      simpa [Law.pr,W,he] using hb
    · exact ((μ.iid I).mono (fun _ h => h.2)).trans (H.badOff y E he)
  let V' (ω : I → Ω) : Prop := ∃ i, V (ω i)
  let W' (ω : I → Ω) : Prop := ∃ p, W p ω
  have hv' : (μ.iid I).pr V' ≤ ((univ : Finset I).card : ℝ) * α := by
    apply Law.cover _ _ (fun i ω => V (ω i))
    · rintro ω ⟨i,hi⟩
      exact ⟨i,mem_univ _,hi⟩
    · intro i _
      rw [μ.marginal i V]; exact hv
  have hw' : (μ.iid I).pr W' ≤ ((univ : Finset (I × I)).card : ℝ) * β := by
    apply Law.cover _ _ W
    · rintro ω ⟨p,hp⟩
      exact ⟨p,mem_univ _,hp⟩
    · exact fun p _ => hw p
  refine le_trans ?_ (((μ.iid I).union V' W').trans ((add_le_add hv' hw').trans ?_))
  · apply Law.mono
    intro ω h
    by_contra h'
    exact h ⟨fun i => by by_contra hn; exact h' (.inl ⟨i,.inl hn⟩),
      fun i => by by_contra hn; exact h' (.inl ⟨i,.inr (.inl hn)⟩),
      fun i j hij => by by_contra hn; exact h' (.inr ⟨(i,j),hij,hn⟩),
      fun i => by by_contra hn; exact h' (.inl ⟨i,.inr (.inr hn)⟩)⟩
  · apply le_of_eq
    simp only [α,β,cost,card_univ,Fintype.card_prod,Nat.cast_mul]
    ring

end
end GroupBetti.MW.Overlap
