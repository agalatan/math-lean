-- group-betti/GroupBetti/HeatTransferLength.lean
import GroupBetti.BoundedExponent
import GroupBetti.Avoidance

/-! The word length from a finite symmetric set containing the identity. -/
namespace GroupBetti.MW.HeatTransfer
open Finset
open scoped Pointwise lp

variable {G : Type*} [Group G] {S : Finset G}

private theorem reverse_word [DecidableEq G] (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (n : ℕ) (g : G) (hg : g ∈ S^n) : g⁻¹ ∈ S^n := by
  induction n generalizing g with
  | zero =>
    simp at hg
    simp [hg]
  | succ n ih =>
    rw [pow_succ] at hg
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp hg
    rw [mul_inv_rev,pow_succ']
    exact Finset.mem_mul.mpr ⟨_,hsym y hy,_,ih x hx,rfl⟩

private theorem finite_word [DecidableEq G] (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (g : G) : ∃ n : ℕ, g ∈ S^n := by
  have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hgen]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g h => exact ⟨1,by rw [pow_one]; exact h⟩
  | one => exact ⟨0,by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    refine ⟨n+m,?_⟩
    rw [pow_add]
    exact Finset.mem_mul.mpr ⟨_,hn,_,hm,rfl⟩
  | inv x _ hx =>
    obtain ⟨n,hn⟩ := hx
    exact ⟨n,reverse_word hsym n x hn⟩

/-- Word length including the realizing word, expressed by a finite power. -/
theorem word_length_power [DecidableEq G] (h1 : (1:G) ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) :
    ∃ len : G → ℕ, MW.Length len ∧ (∀ s ∈ S, len s ≤ 1) ∧
      (∀ T : ℕ, ∃ A : Finset G, (∀ g, g ∈ A ↔ len g ≤ T) ∧ A.card ≤ S.card ^ (T+1)) ∧
      ∀ g, g ∈ S ^ len g := by
  let len (g : G) := Nat.find (finite_word hsym hgen g)
  have spec (g : G) : g ∈ S ^ len g := Nat.find_spec (finite_word hsym hgen g)
  have least {n : ℕ} (g : G) (h : g ∈ S^n) : len g ≤ n :=
    Nat.find_min' (finite_word hsym hgen g) h
  have inv (g : G) : len g⁻¹ ≤ len g := least _ (reverse_word hsym _ g (spec g))
  refine ⟨len,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · exact Nat.eq_zero_of_le_zero (least 1 (by simp))
  · intro g
    exact le_antisymm (inv g) (by simpa using inv g⁻¹)
  · intro a b
    apply least
    rw [pow_add]
    exact Finset.mem_mul.mpr ⟨_,spec a,_,spec b,rfl⟩
  · intro s hs
    exact least s (by simpa using hs)
  · intro T
    refine ⟨S^T,fun g => ⟨least g,fun h => Finset.pow_subset_pow_right h1 h (spec g)⟩,?_⟩
    exact Finset.card_pow_le.trans (pow_le_pow_right₀ (Finset.card_pos.mpr ⟨1,h1⟩) (Nat.le_succ T))
  · exact spec

/-- Word length, finite balls with explicit cardinality bounds, and a
uniform Lipschitz bound for every regular cocycle. -/
theorem word_length (h1 : (1:G) ∈ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set G) = ⊤) :
    ∃ len : G → ℕ, MW.Length len ∧ (∀ s ∈ S, len s ≤ 1) ∧
      (∀ T : ℕ, ∃ A : Finset G, (∀ g, g ∈ A ↔ len g ≤ T) ∧ A.card ≤ S.card ^ (T+1)) ∧
      ∀ (g : G) (b : G → ℓ²(G,ℝ)), Burnside.Cocycle (Burnside.leftRegular G ℝ) b →
        ∀ L : ℝ, 0 ≤ L → (∀ s ∈ S, ‖b s‖ ≤ L) → ‖b g‖ ≤ L * (len g : ℝ) := by
  classical
  obtain ⟨len,hl,hs,hb,spec⟩ := word_length_power h1 hsym hgen
  refine ⟨len,hl,hs,hb,?_⟩
  · intro g b hb L _ hL
    rw [mul_comm]
    exact Burnside.norm_le_length hb hL _ g (spec g)

end GroupBetti.MW.HeatTransfer
