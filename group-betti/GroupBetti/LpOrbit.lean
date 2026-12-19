-- group-betti/GroupBetti/LpOrbit.lean
import GroupBetti.LpLocal
import GroupBetti.Global
import GroupBetti.LpAverage

/-! # Finite orbits of conjugation and their stabilization

One finite test set admitting only bounded finite invariant subsets
suffices to stabilize the FC-centre in all larger subgroups.
-/

namespace GroupBetti.MW
open HeatTransfer Filter Finset FC
open scoped ENNReal Classical
variable {G : Type*} [Group G] {p : ℝ≥0∞}

/-- Stability under conjugation by a finite test set. -/
def StableUnder (S A : Finset G) : Prop :=
  ∀ s ∈ S, ∀ x ∈ A, s*x*s⁻¹ ∈ A

theorem StableUnder.average_identity [Fact (1 ≤ p)]
    {S A : Finset G} (h : StableUnder S A) {s : G} (hs : s ∈ S)
    (b : lpCocycles G p) :
    (A.card:ℝ) • b.val s - ((∑ x ∈ A, b.val x) - lpRegular G p s (∑ x ∈ A, b.val x)) =
      ∑ x ∈ A, lpRegular G p x (b.val s) := by
  let f := fun x => s*x*s⁻¹
  have hi : Function.Injective f := fun _ _ he => mul_left_cancel (mul_right_cancel he)
  have he : A.image f = A := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injective A hi).ge
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact h s hs y hy
  have hb : ∀ a z, b.val (a*z) = b.val a + lpRegular G p a (b.val z) := b.property
  have ht (x : G) : b.val s + lpRegular G p s (b.val x) =
      b.val (f x) + lpRegular G p (f x) (b.val s) := by
    rw [← hb,← hb,show f x*s = s*x by simp [f]]
  have ha := sum_congr (s₁:=A) rfl (fun x _ => ht x)
  rw [sum_add_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℝ,← map_sum,
    sum_add_distrib,← sum_image (f:=b.val) hi.injOn,he,
    ← sum_image (f:=fun g => lpRegular G p g (b.val s)) hi.injOn,he] at ha
  rw [show (A.card:ℝ) • b.val s - ((∑ x ∈ A, b.val x) -
    lpRegular G p s (∑ x ∈ A, b.val x)) =
      (A.card:ℝ) • b.val s + lpRegular G p s (∑ x ∈ A, b.val x) -
      ∑ x ∈ A, b.val x by abel,ha,add_sub_cancel_left]

theorem stable_max {S : Finset G} {N : ℕ}
    (h : ∀ A : Finset G, StableUnder S A → A.card ≤ N) :
    ∃ B : Finset G, ∀ A : Finset G, StableUnder S A → A ⊆ B := by
  let P (n : ℕ) := ∃ A : Finset G, StableUnder S A ∧ A.card = n
  have h0 : P 0 := ⟨∅,by simp [StableUnder],rfl⟩
  obtain ⟨B,hB,hcard⟩ := Nat.findGreatest_spec (Nat.zero_le N) h0
  refine ⟨B,fun A hA => ?_⟩
  have hu : StableUnder S (B ∪ A) := by
    intro s hs x hx
    rcases mem_union.mp hx with hx|hx
    · exact mem_union_left _ (hB _ hs x hx)
    · exact mem_union_right _ (hA _ hs x hx)
  have hc : (B ∪ A).card ≤ B.card :=
    (Nat.le_findGreatest (P:=P) (h _ hu) ⟨_,hu,rfl⟩).trans_eq hcard.symm
  exact subset_union_right.trans (eq_of_subset_of_card_le subset_union_left hc).symm.subset

theorem stable_fc {S B : Finset G}
    (h : ∀ A : Finset G, StableUnder S A → A ⊆ B) :
    (centre G : Set G).Finite ∧ ∃ T : Finset G, ∀ H : Subgroup G, (∀ t ∈ T, t ∈ H) →
      ∀ x : H, x ∈ centre H ↔ (x:G) ∈ centre G := by
  constructor
  · apply (finite_toSet B).subset
    intro x hx
    have hf : (orbit x).Finite := hx
    apply h hf.toFinset
    · intro s _ y hy
      exact hf.mem_toFinset.mpr (conj_orbit (hf.mem_toFinset.mp hy) s)
    · exact hf.mem_toFinset.mpr (mem_orbit x)
  · have he (x : G) : ∃ t : G, x ∉ centre G → t*x*t⁻¹ ∉ B := by
      by_cases hx : x ∈ centre G
      · exact ⟨1,fun hn => (hn hx).elim⟩
      obtain ⟨_,⟨t,rfl⟩,ht⟩ := (show (orbit x).Infinite from hx).exists_notMem_finset B
      exact ⟨t,fun _ => ht⟩
    choose t ht using he
    refine ⟨S ∪ B.image t,fun H hH x => ⟨?_,?_⟩⟩
    · intro hx
      by_contra hn
      have hf : (H.subtype '' orbit x).Finite := Set.Finite.image _ hx
      have ha : StableUnder S hf.toFinset := by
        intro s hs z hz
        obtain ⟨w,hw,rfl⟩ := hf.mem_toFinset.mp hz
        exact hf.mem_toFinset.mpr ⟨_,conj_orbit hw ⟨s,hH _ (mem_union_left _ hs)⟩,rfl⟩
      have hb := h _ ha
      have hx' : (x:G) ∈ B := hb (hf.mem_toFinset.mpr ⟨x,mem_orbit x,rfl⟩)
      have ht' : t x ∈ H := hH _ (mem_union_right _ (mem_image_of_mem t hx'))
      exact ht x hn (hb (hf.mem_toFinset.mpr ⟨_,conj_orbit (mem_orbit x) ⟨t x,ht'⟩,rfl⟩))
    · intro hx
      apply Set.Finite.of_finite_image (f:=H.subtype) _ H.subtype_injective.injOn
      apply (show (orbit (x:G)).Finite from hx).subset
      rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
      exact ⟨g,rfl⟩

/-- The arithmetic mean of the cocycle values on a finite invariant
set is an approximate implementing vector when that set is large. -/
theorem StableUnder.approx [Fact (1 ≤ p)]
    {S A : Finset G} (h : StableUnder S A) {s : G} (hs : s ∈ S)
    (b : lpCocycles G p) {ε : ℝ} (ha : 0 < (A.card:ℝ))
    (hu : ‖∑ g ∈ A, lpRegular G p g (b.val s)‖ ≤ ε*A.card) :
    let v := (A.card:ℝ)⁻¹ • ∑ g ∈ A, b.val g
    ‖b.val s - (v - lpRegular G p s v)‖ ≤ ε := by
  dsimp only
  apply le_of_mul_le_mul_left _ ha
  have ht (x : Seq G p) : (A.card:ℝ) * ‖x‖ = ‖(A.card:ℝ) • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg ha.le]
  rw [map_smul,← smul_sub,ht,smul_sub,
    smul_inv_smul₀ ha.ne',h.average_identity hs b,mul_comm]
  exact hu

theorem HasLpClass.bounded_stable (h : HasLpClass G p) (hp : 1 < p.toReal) :
    ∃ S : Finset G, ∃ N : ℕ, ∀ A : Finset G, StableUnder S A → A.card ≤ N := by
  have hn' : p ≠ ⊤ := by rintro rfl; norm_num at hp
  have : Fact (1 ≤ p) :=
    ⟨(ENNReal.toReal_le_toReal (by simp) hn').mp (by simpa using hp.le)⟩
  obtain ⟨b,hb,hm,hn⟩ := h
  let c : lpCocycles G p := ⟨fun g => ⟨b g,hm g⟩,(mem_lpCocycles _).mpr hb⟩
  by_contra! h
  apply hn
  intro S ε hε
  have hlim : ∀ᶠ n : ℕ in atTop, ∀ s ∈ S, ∀ A : Finset G, n = A.card →
      ‖∑ g ∈ A, lpRegular G p g (c.val s)‖ ≤ ε/2*n :=
    (Finset.eventually_all S).mpr fun s _ => lp_average hp _ _ (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hlim
  obtain ⟨A,hA,hc⟩ := h S N
  have ha : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (by omega)
  let v := (A.card:ℝ)⁻¹ • ∑ g ∈ A, c.val g
  refine ⟨v,v.property,fun s hs => ?_⟩
  have hu : ‖c.val s - (v - lpRegular G p s v)‖ < ε :=
    (hA.approx hs c ha (hN _ hc.le s hs A rfl)).trans_lt (half_lt_self hε)
  have hr := Real.rpow_lt_rpow (norm_nonneg _) hu (by linarith : 0 < p.toReal)
  rw [lp.norm_rpow_eq_tsum (by linarith : 0 < p.toReal)] at hr
  exact hr

theorem HasLpClass.fc_stable (h : HasLpClass G p) (hp : 1 < p.toReal) :
    (centre G : Set G).Finite ∧ ∃ T : Finset G, ∀ H : Subgroup G, (∀ t ∈ T, t ∈ H) →
      ∀ x : H, x ∈ centre H ↔ (x:G) ∈ centre G := by
  obtain ⟨_,_,hs⟩ := h.bounded_stable hp
  obtain ⟨_,ht⟩ := stable_max hs
  exact stable_fc ht

end GroupBetti.MW
