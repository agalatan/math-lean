-- group-betti/GroupBetti/OrderNorm.lean
import GroupBetti.OrderOperator

/-! # Equality of the conjugation limsup and the norm in the symmetric case
Finite support suffices. Cauchy-Schwarz makes the ratios of the norms
of successive iterates nondecreasing. Their even moments are bounded
by the largest conjugation atom times a fixed finite ℓ¹ factor. -/
namespace GroupBetti.MW.Order
open Finset Real Overlap Filter
open scoped Classical ENNReal lp RealInnerProductSpace
noncomputable section

variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {X : Ω → G}

theorem finite_entry {C q : ℝ} (h : Geometric μ X C q) (E : Finset (NZ G))
    (v : Space G) (n : ℕ) :
    let w := ∑ x ∈ E, basis x (v x)
    ⟪(operator μ X ^ n) w,w⟫ ≤ (∑ x ∈ E, |v x|)^2 * (C*q^n) := by
  dsimp only
  rw [map_sum,sum_inner,pow_two,Finset.sum_mul,Finset.sum_mul]
  apply sum_le_sum
  intro x _
  rw [inner_sum,Finset.mul_sum,Finset.sum_mul]
  apply sum_le_sum
  intro y _
  have hx : basis x (v x) = v x • basis x 1 := by
    unfold basis
    rw [← lp.single_smul,smul_eq_mul,mul_one]
  rw [hx,map_smul,real_inner_smul_left]
  change v x * ⟪(operator μ X ^ n) (basis x 1),lp.single 2 y (v y)⟫ ≤ _
  rw [lp.inner_single_right,Real.inner_apply,entry,mul_comm _ (v y),←mul_assoc]
  apply mul_le_mul _ (h n x.val y.val x.property) ((μ.iid _).nonneg _) (by positivity)
  rw [←abs_mul]
  exact le_abs_self _

private theorem ratios {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (hs : ∀ x y, ⟪T x,y⟫ = ⟪x,T y⟫) {v : E} (hv : 0 < ‖v‖)
    {r : ℝ} (hr : 0 < r) (hb : r*‖v‖ ≤ ‖T v‖) (n : ℕ) :
    r^n * ‖v‖ ≤ ‖(T^n) v‖ := by
  have he (m : ℕ) : 0 < ‖(T^m) v‖ ∧ r*‖(T^m) v‖ ≤ ‖(T^(m+1)) v‖ := by
    induction m with
    | zero => simpa using And.intro hv hb
    | succ m ih =>
      have hp := (mul_pos hr ih.1).trans_le ih.2
      refine ⟨hp,?_⟩
      have hh : ‖(T^(m+1)) v‖^2 ≤ ‖(T^m) v‖*‖(T^(m+1+1)) v‖ := by
        rw [←real_inner_self_eq_norm_sq,pow_succ' T (m+1),pow_succ' T m,
          mul_apply_eq_comp,mul_apply_eq_comp,hs]
        exact real_inner_le_norm _ _
      apply le_of_mul_le_mul_left _ ih.1
      exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right ih.2 hp.le]) hh
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hr.le).trans (he n).2

private theorem compare {U r q V : ℝ} (hu : 0 < U) (_hv : 0 ≤ V) (hq : 0 < q)
    (hr : q < r) (h : ∀ n : ℕ, (r^n * U)^2 ≤ V*q^(n+n)) : False := by
  have hr' : 0 < r := hq.trans hr
  have hqr : (q/r)^2 < 1 := by
    have hh := (div_lt_one hr').mpr hr
    nlinarith [show 0 < q/r by positivity]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hqr).const_mul V
  have he : U^2 ≤ V*0 := by
    apply ge_of_tendsto ht
    apply Eventually.of_forall
    intro n
    rw [← pow_mul,two_mul,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact le_trans (by rw [pow_add,mul_pow,pow_two (r^n)]; exact le_of_eq (by ring)) (h n)
  nlinarith

theorem finite_upper [Nontrivial G] (hs : SymmetricStep μ X) (hk : kappa μ X < 1)
    (E : Finset (NZ G)) (v : Space G) :
    let w := ∑ x ∈ E, basis x (v x)
    ‖operator μ X w‖ ≤ kappa μ X * ‖w‖ := by
  let T := operator μ X
  let w := ∑ x ∈ E, basis x (v x)
  change ‖T w‖ ≤ _ * ‖w‖
  by_contra! h
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (fun e => by simp [e] at h)
  obtain ⟨r,hk',hr⟩ := exists_between (lt_min ((lt_div_iff₀ hw).mpr h) hk)
  obtain ⟨q,hq,hqr⟩ := exists_between hk'
  obtain ⟨C,hC,hb⟩ := geometric_of_kappa hq (hqr.trans (lt_min_iff.mp hr).2)
  have he (n : ℕ) (u z : Space G) : ⟪(T^n) u,z⟫ = ⟪u,(T^n) z⟫ := by
    induction n generalizing u z with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,hs.symmetric,ih,←mul_apply_eq_comp,←pow_succ,←pow_succ']
  apply compare (V:=(∑ x ∈ E, |v x|)^2 * C) hw (by positivity)
    ((kappa_pos μ X).trans hq) hqr
  intro n
  have hr0 := (kappa_pos μ X).trans hk'
  have hu := ratios T hs.symmetric hw hr0 ((lt_div_iff₀ hw).mp (lt_min_iff.mp hr).1).le n
  apply (pow_le_pow_left₀ (by positivity) hu 2).trans
  rw [←real_inner_self_eq_norm_sq,←he,←mul_apply_eq_comp,←pow_add,mul_assoc]
  exact finite_entry hb E v (n+n)

theorem kappa_operator [Nontrivial G] (hs : SymmetricStep μ X) (hk : kappa μ X < 1) :
    kappa μ X = ‖operator μ X‖ := by
  apply le_antisymm
  · have hn : 0 < ‖operator μ X‖ := by
      by_contra! h
      have hh := le_antisymm h (norm_nonneg _)
      obtain ⟨x,hx⟩ : ∃ x, 0 < μ.w x := by
        by_contra! h
        have hh := sum_nonpos (s:=univ) (f:=μ.w) (fun i _ => h i)
        rw [μ.total] at hh
        exact one_pos.not_ge hh
      have he := (operator_bound μ X) 1
      rw [hh,pow_one,mul_zero] at he
      have hu : maximumAtom μ X 1 ≤ 0 := by
        apply csSup_le
        · obtain ⟨g,hg⟩ := exists_ne (1:G)
          exact ⟨_,g,1,hg,rfl⟩
        rintro _ ⟨a,z,ha,rfl⟩
        exact he a z ha
      exact hx.not_ge (by simpa using (repeat_step μ X 1 x).trans hu)
    exact (operator_bound μ X).le zero_lt_one hn
  · refine (operator μ X).opNorm_le_bound (kappa_pos μ X).le ?_
    intro v
    have ht : Tendsto (fun E : Finset (NZ G) => ∑ x ∈ E, basis x (v x)) atTop (nhds v) :=
      lp.hasSum_single ENNReal.ofNat_ne_top v
    have hh := ((operator μ X).continuous.tendsto v).comp ht
    exact le_of_tendsto_of_tendsto hh.norm (ht.norm.const_mul (kappa μ X))
      (Eventually.of_forall (fun E => finite_upper hs hk E v))

/-- The two-step formula for a symmetric original law. The retained operator
is on exactly the same nonidentity conjugation space. -/
theorem symmetric_return [Nontrivial G] (hs : SymmetricStep μ X)
    (hk : kappa μ X < 1) (ha : 0 < returnMass μ X 2) :
    let a := returnMass μ X 2
    let q := ‖operator μ X‖
    let q' := (q^2-a)/(1-a)
    ∃ hm : a < 1,
      ‖operator (retained μ X 2 hm) (endpt X 2)‖ = q' ∧
        0 < q' ∧ q' < 1 ∧ log (1/q)/2 < (1-a)*log (1/q')/4 := by
  have hm := return_lt (by decide : 0 < 2) hk
  have h := retained_law μ X 2 hm
  have hu := h.strict (by decide) ha hm hk
  have he := h.identity (by decide) ha.le hm
  let k := kappa (retained μ X 2 hm) (endpt X 2)
  have he' : (‖operator μ X‖^2 - returnMass μ X 2)/(1-returnMass μ X 2) = k := by
    rw [←kappa_operator hs hk, he,add_sub_cancel_left,mul_div_cancel_left₀ _ (by linarith)]
  refine ⟨hm,?_,?_,?_,?_⟩
  · rw [he']
    exact (kappa_operator (hs.deleted hm h) hu.1).symm
  · rw [he']
    exact kappa_pos _ _
  · rw [he']
    exact hu.1
  · rw [he',←kappa_operator hs hk]
    have he := hu.2
    norm_num at he
    unfold k
    simp only [one_div,log_inv]
    linarith

end
end GroupBetti.MW.Order
