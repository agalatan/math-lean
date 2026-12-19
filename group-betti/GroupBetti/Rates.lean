-- group-betti/GroupBetti/Rates.lean
import GroupBetti.WalkRisk
import GroupBetti.VisibleRate
import GroupBetti.VisibleStretch
import GroupBetti.Budget
import GroupBetti.Scale

/-! # Uniform exponential range for independent right products -/
noncomputable section
namespace GroupBetti.MW
open Finset Overlap Real Filter
open scoped Classical
variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω}
    {step : Ω → G} {A S : Finset G} {n M T t q k : ℕ} {len : G → ℕ}
    {f : G → ℝ} {y : G} {δ L r a C H p s : ℝ} {b e d : ℕ → ℝ}

theorem cutoff (hk : 0 < k) (hp : 0 < p) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∃ t : ℕ, 1 ≤ t ∧ t ≤ n ∧
        B * n ≤ t ∧ t ≤ n / (2*k) ∧
        ((2 * (2 * (4 * t + 1)) : ℕ) : ℝ) < p * (n/(2*k) : ℕ) / 8 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (160/p)
  have hm' : 160 < p * m := by rw [mul_comm]; exact (div_lt_iff₀ hp).mp hm
  have hm0 : 0 < m := (Nat.cast_pos (α := ℝ)).mp ((by positivity : 0 < 160/p).trans hm)
  let D := 2*k*m
  have hd : 0 < D := by unfold D; positivity
  refine ⟨(2*(D:ℝ))⁻¹, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop D] with n hn
  let t := n/D
  have ht : 1 ≤ t := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  have hf : t*m ≤ n/(2*k) := by
    rw [← Nat.le_div_iff_mul_le hm0,Nat.div_div_eq_div_mul]
  have hj : t ≤ n/(2*k) := (Nat.le_mul_of_pos_right _ hm0).trans hf
  refine ⟨t,ht,hj.trans (Nat.div_le_self _ _),?_,hj,?_⟩
  · rw [inv_mul_le_iff₀ (by positivity)]
    have hu : n ≤ 2 * D * t := by
      have hh : n < (t+1)*D := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self t)
      nlinarith
    exact_mod_cast hu
  · have hh : (1:ℝ) ≤ t := by exact_mod_cast ht
    have hu : (t:ℝ)*m ≤ (n/(2*k) : ℕ) := by exact_mod_cast hf
    push_cast
    linarith [mul_lt_mul_of_pos_right hm' (by linarith : 0 < (t:ℝ)),
      mul_le_mul_of_nonneg_left hu hp.le]


def Disperses (μ : Law Ω) (step : Ω → G) (K c θ : ℝ) :=
  ∀ n : ℕ, (∀ z, (μ.iid (Fin n)).pr (fun ω => walk step ω n = z) ≤
        K * exp (-c*(n:ℝ)^θ)) ∧
     (∀ x y, x ≠ 1 → (μ.iid (Fin n)).pr (fun ω =>
        walk step ω n * x * (walk step ω n)⁻¹ = y) ≤ K * exp (-c*(n:ℝ)^θ))

def PolynomialRisk (μ : Law Ω) (step : Ω → G) (len : G → ℕ) (θ : ℝ) :=
  ∃ (C R : ℝ) (d : ℕ), 0 < C ∧ 0 < R ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (k M T : ℕ) (A : Finset G), (∀ x ∈ A, len x ≤ T) →
      walkRisk μ step n (Fin k) A M ≤
        C * ((2+n+k+M+A.card+T : ℕ) : ℝ)^d * exp (-(R*(n:ℝ)^θ))

theorem polynomial {K c θ : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hdis : Disperses μ step K c θ)
    (hmean : ∀ z, Visible.expect μ (fun x => signal f (step x) z) = 0)
    (hfirst : 0 < Visible.expect μ (fun x => |signal f (step x) y|))
    (hC : 0 ≤ C) (henergy : ∀ x (A : Finset G), ∑ z ∈ A, (signal f (step x) z)^2 ≤ C)
    (h : Control f len q L) (hl : Length len)
    (hs : ∀ x ∈ S, len x ≤ 1) (hs' : ∀ x, step x ∈ S) :
    PolynomialRisk μ step len θ := by
  let r := fun i : ℕ => K * exp (-c*(i:ℝ)^θ)
  let a := Visible.expect μ (fun x => |signal f (step x) y|)
  have w : WalkInput μ step f y a C r :=
    ⟨hmean,le_rfl,henergy,fun _ => by unfold r; positivity,fun i => (hdis i).1⟩
  obtain ⟨k,δ,H,p,s,e,d,hδ,hp,hsp,hpar⟩ :=
    Visible.stretched_parameters (r := r) hfirst hC hK.le hc hθ hθ1 (fun _ => le_rfl)
  obtain ⟨B,hB,hcut⟩ := cutoff (hpar 1).block hp
  let R := min (c * B^θ) (s*p*B/16)
  have hR : 0 < R := by unfold R; positivity
  let W := K + 1
  have hw : 1 ≤ W := by unfold W; linarith
  have hw0 : 0 < W := by linarith
  have hcc := budgetConstant_pos S.card q h.nonneg hδ
  refine ⟨budgetConstant S.card q L δ * W,R,budgetDegree q,by positivity,hR,?_⟩
  filter_upwards [hcut] with n hn
  obtain ⟨t,ht,htn,hb,htk,hct⟩ := hn
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  let E := exp (-(R*(n:ℝ)^θ))
  have he : 0 < E := exp_pos _

  have hr (m : ℕ) (hm : t ≤ m) : r m ≤ W * E := by
    refine mul_le_mul (by unfold W; linarith : K ≤ W) (exp_le_exp.mpr ?_) (exp_pos _).le hw0.le
    rw [neg_mul, neg_le_neg_iff]
    calc
      _ ≤ c * B^θ * (n:ℝ)^θ :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = c * (B * n)^θ := by rw [Real.mul_rpow hB.le hn0.le, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (hb.trans (Nat.cast_le.mpr hm)) hθ.le) hc.le
  have hv : exp (-(s * (n:ℝ)^(θ-1) * p * (n/(2*k) : ℕ) / 16)) ≤ W * E := by
    refine le_trans ?_ (le_mul_of_one_le_left he.le hw)
    unfold E; rw [exp_le_exp,neg_le_neg_iff]
    calc
      _ ≤ s*p*B/16 * (n:ℝ)^θ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = s * (n:ℝ)^(θ-1) * p * (B*n) / 16 := by
        rw [Real.rpow_sub_one hn0.ne']; field_simp
      _ ≤ _ := by
        have hx := hb.trans (Nat.cast_le.mpr htk)
        gcongr
  intro l M T A ha
  have hat := atoms_of_endpoints μ step len n t (radius n M T) (mul_pos hw0 he).le
    hl.one hl.mul hl.inv (fun x => hs _ (hs' x))
    (fun m hm _ z => ((hdis m).1 z).trans (hr _ hm))
    (fun m hm _ x y hx _ => ((hdis m).2 x y hx).trans (hr _ hm))
  have hb' := walkRisk_bound w h hl ha hs hs' ht htn hδ hat (hpar n) hct (Fin l)
  rw [Fintype.card_fin] at hb'
  refine hb'.trans ?_
  have hw' := mul_le_mul_of_nonneg_right
    (cost_bound S.card A.card n l M T q h.nonneg hδ) (mul_pos hw0 he).le
  push_cast
  unfold tolerance
  refine le_trans ?_ (hw'.trans (le_of_eq ?_))
  · rw [add_mul _ _ (W * E)]
    apply add_le_add le_rfl
    rw [mul_left_comm, mul_assoc (2:ℝ)]
    gcongr
  · unfold E
    rw [← mul_assoc, mul_right_comm (budgetConstant _ _ _ _) _ W]

end GroupBetti.MW
