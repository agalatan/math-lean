-- group-betti/GroupBetti/WordAtomsBeta.lean
import GroupBetti.WordAtomsScales
import GroupBetti.Directed
import GroupBetti.HeatTransferLength

/-! # Positive harmonic trace and actual generating tuples
We discharge the quotient and separation assumptions. For a generating
pair the two given generators themselves serve as the markers.
-/
noncomputable section
namespace GroupBetti.MW.Positive
open Finset Filter Real Overlap FC Marking
open scoped Classical Pointwise
variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {step : Ω → G}

private theorem quotient_nontrivial (h : Conclusion μ step) : ∃ a : Q G, a ≠ 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := h
  obtain ⟨X,hX⟩ := hh.exists_avoid {1} 1 1
  refine ⟨X 0,?_⟩
  simpa [Girth.eval] using (hX.ordinary (by simp))
    [(0,true)] (by simp) (by simp) (by simp)

private theorem central (h : Conclusion μ step) {a b : Q G}
    (hg : Subgroup.closure ({a,b} : Set (Q G)) = ⊤)
    (he : a*b = b*a) : a = 1 := by
  by_contra hn
  have hc : Subgroup.closure ({a,b} : Set (Q G)) ≤ Subgroup.centralizer {a} := by
    rw [Subgroup.closure_le]
    intro x hx
    apply Subgroup.mem_centralizer_iff.mpr
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl|rfl <;> simp [he]
  rw [hg] at hc
  apply h.2.1 a hn
  apply (Set.finite_singleton a).subset
  rintro _ ⟨g,rfl⟩
  have hm := Subgroup.mem_centralizer_iff.mp (hc (Subgroup.mem_top g)) a rfl
  change g*a*g⁻¹ = a
  rw [← hm,mul_inv_cancel_right]

theorem pair_separated (h : Conclusion μ step) (a b : G)
    (hg : Subgroup.closure ({a,b} : Set G) = ⊤) :
    proj G a ≠ 1 ∧ proj G b ≠ 1 ∧ proj G a ≠ proj G b := by
  have hp := closure_image_top (φ:=proj G) onto hg
  rw [Set.image_insert_eq,Set.image_singleton] at hp
  have hn : proj G a * proj G b ≠ proj G b * proj G a := by
    intro he
    have ha := central h hp he
    have hb := central h (by rwa [Set.pair_comm]) he.symm
    rw [ha,hb,Set.pair_eq_singleton,Subgroup.closure_singleton_one] at hp
    obtain ⟨z,hz⟩ := quotient_nontrivial h
    exact hz (Subgroup.mem_bot.mp (show z ∈ (⊥ : Subgroup (Q G)) by
      rw [hp]; exact Subgroup.mem_top z))
  exact ⟨fun ha => hn (by simp [ha]),fun hb => hn (by simp [hb]),fun he => hn (by rw [he])⟩

variable [DecidableEq G] [Group.FG G]

/-- Word length for the symmetric hull of the original walk support.
The last conjunct certifies a realizing product at the stated length. -/
def WordMetric (μ : Law Ω) (step : Ω → G) (L : G → ℕ) :=
  Length L ∧ (∀ x, L (step x) ≤ 1) ∧
  ∀ g, g ∈ (HeatTransfer.symmetric (HeatTransfer.push μ step)) ^ L g

omit [Group.FG G] in
theorem metric (hg : Generates μ step) (hp : ∀ x, 0 < μ.w x) :
    ∃ L, WordMetric μ step L := by
  obtain ⟨h1,hs,hgen⟩ := hg.hull
  obtain ⟨L,hL,hst,_,hr⟩ := HeatTransfer.word_length_power h1 hs hgen
  refine ⟨L,hL,fun a => hst _ ?_,hr⟩
  exact mem_insert_of_mem (mem_union_left _
      (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hp a⟩)))

/-- For *any* original generating pair a, b in a torsion 5-group
of positive harmonic trace, the triple (Y³, aY, bY²) generates
and has exponential girth with exponentially small failure probability. -/
theorem torsion5 (h : 0 < Hilbert.chosenTrace G) (hg : Generates μ step)
    (hp : ∀ x, 0 < μ.w x) (a b : G) (hab : Subgroup.closure ({a,b} : Set G) = ⊤)
    (ht : ∀ Y : G, ∃ m : ℕ, Y ^ (5 ^ m : ℕ) = 1) :
    ∃ (L : G → ℕ) (B : ℕ) (d c : ℝ), WordMetric μ step L ∧ 0 < d ∧ 0 < c ∧
      ∀ᶠ n : ℕ in atTop,
      (μ.iid (Fin n)).pr (fun ω => ¬Good L (B*n) (exp (d*n))
        (Girth.triple a b (walk step ω n))) ≤ exp (-(c*n)) := by
  obtain ⟨L,hL⟩ := metric hg hp
  have hc := exponential_of_trace h hg hp
  obtain ⟨ha,hb,hne⟩ := pair_separated hc a b hab
  obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := hc
  obtain ⟨B,d,hd,c,hc,h⟩ :=
    Marking.torsion5 (proj G) hh hL.1 hL.2.1 a b hab ha hb hne ht
  exact ⟨L,B,d,c,hL,hd,hc,h⟩

end GroupBetti.MW.Positive
