-- group-betti/GroupBetti/Sublinear.lean
import GroupBetti.HeatTransferGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Sublinear growth of regular cocycles in finite exponent p > 1

A shortest word can use each prefix at most once. Truncate a common
envelope for the generators, then use a finite convolution estimate.
-/
noncomputable section
namespace GroupBetti.MW.HeatTransfer
open Finset Filter Real
open scoped ENNReal Pointwise Topology

variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G}

theorem distinct_prefixes {b : G → G → ℝ} (hb : RegularCocycle b)
    {f : G → ℝ} (hf : ∀ s ∈ S, ∀ x, ‖b s x‖ ≤ f x)
    (n : ℕ) (g : G) (hg : g ∈ S^n) (hs : ∀ i < n, g ∉ S^i) :
    ∃ P : Finset G, P.card ≤ n ∧ (∀ u ∈ P, ∃ i < n, u ∈ S^i) ∧
        ∀ x, ‖b g x‖ ≤ ∑ u ∈ P, f (u⁻¹*x) := by
  induction n generalizing g with
  | zero =>
    simp at hg
    subst g
    have h0 (x) : b 1 x = 0 := by simpa using hb 1 1 x
    exact ⟨∅,by simp [h0]⟩
  | succ n ih =>
    rw [pow_succ] at hg
    obtain ⟨z,hz,s,hs',rfl⟩ := mem_mul.mp hg
    have hmin (i) (hi : i < n) (h : z ∈ S^i) : False :=
      hs (i+1) (by omega) (by rw [pow_succ]; exact mem_mul.mpr ⟨_,h,_,hs',rfl⟩)
    obtain ⟨P,hP,hp,ht⟩ := ih z hz hmin
    have hn : z ∉ P := by
      intro hh
      obtain ⟨i,hi,h⟩ := hp z hh
      exact hmin i hi h
    refine ⟨insert z P,(card_insert_le _ _).trans (by omega),?_,?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨_,Nat.lt_succ_self _,hz⟩
      obtain ⟨i,hi,h⟩ := hp u hu
      exact ⟨i,by omega,h⟩
    · intro x
      rw [hb, sum_insert hn,add_comm (f _)]
      exact (norm_add_le _ _).trans (add_le_add (ht x) (hf s hs' _))


omit [Group G] in
theorem finite_tail {f : G → ℝ} {p η : ℝ} (hf : ∀ x, 0 ≤ f x)
    (hs : Summable (fun x => f x ^ p)) (he : 0 < η) :
    ∃ K : Finset G, ∀ P : Finset G, (∑ x ∈ P with x ∉ K, f x ^ p) ≤ η := by
  let a := ∑' x, f x ^ p
  obtain ⟨K,hK⟩ := (hs.hasSum.eventually (lt_mem_nhds (show a-η < a by linarith))).exists
  refine ⟨K,fun P => ?_⟩
  have hd : Disjoint K (P.filter (· ∉ K)) := disjoint_left.mpr
    (fun x hx hy => (mem_filter.mp hy).2 hx)
  have hc := hs.sum_le_tsum (K ∪ P.filter (· ∉ K)) (fun x _ => rpow_nonneg (hf _) p)
  rw [sum_union hd] at hc
  change a-η < ∑ x ∈ K, f x ^ p at hK
  change _ ≤ a at hc
  linarith

theorem convolution_bound {f : G → ℝ} {p η : ℝ} (hp : 1 < p)
    (hf : ∀ x, 0 ≤ f x) {K : Finset G}
    (ht : ∀ P : Finset G, (∑ x ∈ P with x ∉ K, f x ^ p) ≤ η)
    (hη : 0 < η) (P F : Finset G) {n : ℕ} (hn : 0 < n) (hP : P.card ≤ n) :
    (∑ x ∈ F, (∑ u ∈ P, f (u⁻¹*x)) ^ p) ≤
      n * ((K.card:ℝ)*(2*(∑ y ∈ K, f y))^p) + (n:ℝ)^p * (2^p * η) := by
  let D := ∑ y ∈ K, f y
  let U := P * K
  let H (x : G) := P.filter (fun u => u⁻¹*x ∈ K)
  let t (x : G) := if x ∉ K then f x ^ p else 0
  have hp0 : 0 < p := by linarith
  have hd : 0 ≤ D := sum_nonneg (fun _ _ => hf _)
  have hnn : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have ht0 (x) : 0 ≤ t x := by unfold t; split; exact rpow_nonneg (hf _) _; exact le_rfl
  have head_le (x : G) : ∑ u ∈ H x, f (u⁻¹*x) ≤ if x ∈ U then D else 0 := by
    have hi : Function.Injective (fun u : G => u⁻¹*x) :=
      fun _ _ he => inv_injective (mul_right_cancel he)
    split
    · rw [← sum_image hi.injOn]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => hf _)
      intro u hu
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
      exact (mem_filter.mp hw).2
    · rename_i h
      have hh : H x = ∅ := by
        apply eq_empty_of_forall_notMem
        intro u hu
        obtain ⟨hu,hk⟩ := mem_filter.mp hu
        exact h (mem_mul.mpr ⟨u,hu,_,hk,mul_inv_cancel_left _ _⟩)
      simp [hh]

  have pt (x : G) : (∑ u ∈ P, f (u⁻¹*x)) ^ p ≤
      (if x ∈ U then (2*D)^p else 0) +
      (2^p * (n:ℝ)^(p-1)) * ∑ u ∈ P, t (u⁻¹*x) := by
    let T := P.filter (fun u => u⁻¹*x ∉ K)
    have hsum : (∑ u ∈ H x, f (u⁻¹*x)) + (∑ u ∈ T, f (u⁻¹*x)) =
        ∑ u ∈ P, f (u⁻¹*x) := sum_filter_add_sum_filter_not _ _ _
    have ht' : 0 ≤ ∑ u ∈ P, t (u⁻¹*x) := sum_nonneg fun u _ => ht0 _
    have ht'' : 0 ≤ ∑ u ∈ T, f (u⁻¹*x) := sum_nonneg fun u _ => hf _
    have hz : 0 ≤ ∑ u ∈ P, f (u⁻¹*x) := sum_nonneg fun u _ => hf _
    by_cases h : (∑ u ∈ T, f (u⁻¹*x)) ≤ ∑ u ∈ H x, f (u⁻¹*x)
    · apply le_add_of_le_of_nonneg _ (by positivity)
      have := head_le x
      split_ifs at * with hIn
      · exact rpow_le_rpow hz (by linarith) hp0.le
      · have he : (∑ u ∈ P, f (u⁻¹*x)) = 0 := by linarith
        rw [he, Real.zero_rpow hp0.ne']
    · apply le_add_of_nonneg_of_le (by split <;> positivity)
      have hj := Real.rpow_sum_le_const_mul_sum_rpow T (fun u => f (u⁻¹*x)) hp.le
      simp only [abs_of_nonneg (hf _)] at hj
      have htc : (T.card : ℝ) ≤ n := Nat.cast_le.mpr ((card_filter_le _ _).trans hP)

      have hs : (∑ u ∈ T, f (u⁻¹*x)^p) = ∑ u ∈ P, t (u⁻¹*x) := by
        simp only [T,sum_filter,t]
      rw [hs] at hj
      refine (rpow_le_rpow hz (by linarith :
          (∑ u ∈ P, f (u⁻¹*x)) ≤ 2*(∑ u ∈ T, f (u⁻¹*x))) hp0.le).trans ?_
      rw [mul_rpow (by norm_num) ht'',mul_assoc]
      exact mul_le_mul_of_nonneg_left (hj.trans (mul_le_mul_of_nonneg_right
        (rpow_le_rpow (by positivity) htc (by linarith)) ht')) (by positivity)
  refine (sum_le_sum (fun x _ => pt x)).trans ?_
  rw [sum_add_distrib,← sum_filter, sum_const,nsmul_eq_mul,← mul_sum]
  apply add_le_add
  · rw [← mul_assoc]
    have hc : (F.filter (· ∈ U)).card ≤ n*K.card :=
      (card_le_card (show F.filter (· ∈ U) ⊆ U from fun x hx => (mem_filter.mp hx).2)).trans
        (card_mul_le.trans (Nat.mul_le_mul_right _ hP))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  · rw [sum_comm]
    have ha (u : G) : ∑ x ∈ F, t (u⁻¹*x) ≤ η := by
      have hh := ht (F.image (fun x => u⁻¹*x))
      rw [sum_filter] at hh
      rw [sum_image (fun _ _ _ _ he => mul_left_cancel he)] at hh
      exact hh
    have hu := sum_le_card_nsmul P (fun u => ∑ x ∈ F, t (u⁻¹*x)) η (fun u _ => ha u)
    rw [nsmul_eq_mul] at hu
    refine (mul_le_mul_of_nonneg_left (hu.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hP) hη.le)) (by positivity)).trans ?_
    rw [rpow_sub_one hnn.ne']
    exact le_of_eq (by field_simp)


/-- In fact the estimate only needs a finite step alphabet. -/
theorem sublinear_any (S : Finset G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) {b : G → G → ℝ} (hb : RegularCocycle b) (hm : ∀ g, Memℓp (b g) p) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ g ∈ S^n,
      ‖(⟨b g,hm g⟩ : lp (fun _ : G => ℝ) p)‖ ≤ ε*n := by
  intro ε he
  let f (x : G) := ∑ s ∈ S, ‖b s x‖
  have hf (x) : 0 ≤ f x := sum_nonneg fun _ _ => norm_nonneg _
  have hm' : Memℓp f p := Memℓp.finsetSum S (f := fun s x => ‖b s x‖)
    (fun s _ => (hm s).norm)
  have he' (s) (hs : s ∈ S) (x) : ‖b s x‖ ≤ f x :=
    single_le_sum (f := fun s => ‖b s x‖) (fun _ _ => norm_nonneg _) hs
  have hp0 : 0 < p.toReal := by linarith
  have hs : Summable (fun x => f x ^ p.toReal) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hf _)] using hm'.summable hp0
  let η := (ε ^ p.toReal / 2) / 2^p.toReal
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,hK⟩ := finite_tail hf hs hη
  let C := (K.card:ℝ)*(2*(∑ y ∈ K, f y))^p.toReal
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)^(p.toReal-1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_ge_atTop (C / (ε^p.toReal / 2))),
    eventually_ge_atTop 1] with n hn hn' g hg
  have hext : ∃ m : ℕ, g ∈ S^m := ⟨n,hg⟩
  let m := Nat.find hext
  obtain ⟨P,hP,_,hgf⟩ := distinct_prefixes hb he' m g (Nat.find_spec hext)
    (fun _ h => Nat.find_min hext h)

  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  refine lp.norm_le_of_forall_sum_le hp0 (by positivity) ?_
  intro F
  refine le_trans (sum_le_sum (fun x _ => rpow_le_rpow (norm_nonneg _) (hgf x) hp0.le))
    ((convolution_bound hp hf hK hη P F hn' (hP.trans (Nat.find_min' hext hg))).trans ?_)
  have hu := (div_le_iff₀ (by positivity : 0 < ε^p.toReal / 2)).mp hn
  rw [Real.rpow_sub_one hn0.ne'] at hu
  have hnC : (n:ℝ)*C ≤ (n:ℝ)^p.toReal * (ε^p.toReal/2) := by
    refine (mul_le_mul_of_nonneg_left hu hn0.le).trans (le_of_eq ?_)
    field_simp
  have heq : 2^p.toReal * η = ε^p.toReal/2 := by
    unfold η; rw [mul_div_cancel₀ _ (by positivity)]
  rw [Real.mul_rpow he.le hn0.le,heq]
  change (n:ℝ)*C + _ ≤ _
  linarith

theorem sublinear (S : Finset G) (_h1 : (1:G) ∈ S) (_hsym : ∀ s ∈ S,s⁻¹∈S)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p.toReal) {b : G → G → ℝ}
    (hb : RegularCocycle b) (hm : ∀ g, Memℓp (b g) p) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ g ∈ S^n,
      ‖(⟨b g,hm g⟩ : lp (fun _ : G => ℝ) p)‖ ≤ ε*n :=
  sublinear_any S hp hb hm

end GroupBetti.MW.HeatTransfer
