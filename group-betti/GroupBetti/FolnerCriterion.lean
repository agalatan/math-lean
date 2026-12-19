-- group-betti/GroupBetti/FolnerCriterion.lean
import GroupBetti.Volume

/-! # The finite-set Følner criterion and generating alphabets
If a finite set witnesses nonamenability, every symmetric generating
alphabet containing the identity witnesses it with a quantitative loss.
An exiting path has a first step through the one-step boundary.
-/
namespace MW
open Finset HeatTransfer
open scoped Pointwise

/-- Nonamenability in the finite-set Følner formulation. -/
def Nonamenable (G : Type*) [Group G] [DecidableEq G] : Prop :=
  ∃ S : Finset G, Burnside.Expands S

variable {G Ω : Type*} [Group G] [DecidableEq G] {S T : Finset G}

private theorem first_exit (h : (1:G) ∈ S) (A : Finset G) (n : ℕ) :
    (S^n * A) \ A ⊆ S^n * ((S * A) \ A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,mul_assoc]
    intro x hx
    obtain ⟨hm,hx⟩ := mem_sdiff.mp hx
    obtain ⟨s,hs,y,hy,rfl⟩ := mem_mul.mp hm
    by_cases hA : y ∈ A
    · have h1 : (1:G) ∈ S^n := by simpa using (pow_mem_pow (n:=n) h)
      have hh := mem_sdiff.mpr ⟨mul_mem_mul hs hA,hx⟩
      exact mem_mul.mpr ⟨1,h,_,mem_mul.mpr ⟨1,h1,_,hh,one_mul _⟩,one_mul _⟩
    · exact mul_mem_mul hs (ih (mem_sdiff.mpr ⟨hy,hA⟩))

theorem expansion_transfer (h1 : (1:G) ∈ S) (ht : Burnside.Expands T)
    {n : ℕ} (hts : T ⊆ S^n) : Burnside.Expands S := by
  obtain ⟨ε,hε,he⟩ := ht
  have hn : (1:G) ∈ S^n := by simpa using (pow_mem_pow (n:=n) h1)
  have hc : (0:ℝ) < (S^n).card := Nat.cast_pos.mpr (card_pos.mpr ⟨1,hn⟩)
  refine ⟨ε / (S^n).card,by positivity,fun A => ?_⟩
  have hA : A ⊆ S^n * A := fun x hx => mem_mul.mpr ⟨1,hn,x,hx,one_mul x⟩
  have hB : A ⊆ S * A := fun x hx => mem_mul.mpr ⟨1,h1,x,hx,one_mul x⟩
  have hTA : T * A ⊆ S^n * A := by
    intro x hx
    obtain ⟨t,tT,y,hy,rfl⟩ := mem_mul.mp hx
    exact mul_mem_mul (hts tT) hy
  have hlow := (he A).trans (Nat.cast_le.mpr (card_le_card hTA))
  have hu : ((((S^n * A) \ A).card) : ℝ) ≤
      ((S^n).card : ℝ) * (((S * A) \ A).card : ℝ) := by
    exact_mod_cast (card_le_card (first_exit h1 A n)).trans card_mul_le
  rw [card_sdiff_of_subset hA,card_sdiff_of_subset hB,Nat.cast_sub (card_le_card hA),
    Nat.cast_sub (card_le_card hB)] at hu
  rw [add_mul,one_mul,div_mul_eq_mul_div,← le_sub_iff_add_le',div_le_iff₀ hc]
  linarith

theorem Nonamenable.expansion [Fintype Ω] {μ : Overlap.Law Ω} {step : Ω → G}
    (h : Nonamenable G) (hg : Generates μ step) :
    Burnside.Expands (HeatTransfer.symmetric (HeatTransfer.push μ step)) := by
  obtain ⟨T,ht⟩ := h
  obtain ⟨h1,hs,hgen⟩ := hg.hull
  obtain ⟨len,_,_,_,hl⟩ := word_length_power h1 hs hgen
  apply expansion_transfer h1 ht (n:=T.sup len)
  intro x hx
  exact pow_subset_pow_right h1 (le_sup (f:=len) hx) (hl x)

end MW
