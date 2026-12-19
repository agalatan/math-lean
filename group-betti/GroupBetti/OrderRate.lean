-- group-betti/GroupBetti/OrderRate.lean
import GroupBetti.OrderVisible

/-! # The single-element exponential rate under conjugation atom estimates -/
namespace GroupBetti.MW.Order
open Finset Real Overlap
open scoped Classical
noncomputable section

variable {r C A c v d B δ : ℝ} {k : ℕ}

theorem cost_rate (hr : 1 ≤ r) (hA : 0 ≤ A) (hC : 0 ≤ C) (v c : ℝ) (n j : ℕ) :
    cost (exp (v*n)) r (A*exp (-(c/2)*n)) ((j:ℝ)^r*C) =
    j * ((A*C)^r⁻¹ * exp (-((c/2-(r-1)*v)*r⁻¹)*n)) := by
  have hr' : r ≠ 0 := by linarith
  rw [cost_eq (exp_pos _).le hr (by positivity) (by positivity),
    mul_rpow hA (exp_pos _).le,mul_rpow (rpow_nonneg (Nat.cast_nonneg _) _) hC,
    rpow_rpow_inv (Nat.cast_nonneg _) hr',mul_rpow hA hC,←exp_mul,←exp_mul]
  have he : -((c/2-(r-1)*v)*r⁻¹)*n =
      v*n*(1-r⁻¹) + -(c/2)*n*r⁻¹ := by
    field_simp
    ring
  rw [he,exp_add]
  ring

theorem scale (hk : 0 < k) (hB : 0 < B) (hd : 0 < d) {e : ℝ} (he : 0 < e) :
    ∃ (L : ℕ) (η : ℝ), 0 < L ∧ 0 < η ∧
      ∀ n : ℕ, k*(n/L) ≤ n/2 ∧
        exp (-d*(n/L:ℕ)) ≤ exp d * exp (-η*n) ∧
        exp (B*(n/L:ℕ)) * (n * exp (-e*n)) ≤ (4/e) * exp (-η*n) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (4*B/e + (2*k:ℕ))
  have hkL : 2*k ≤ L := by
    exact_mod_cast (show ((2*k:ℕ):ℝ) ≤ L by linarith [show 0 < 4*B/e by positivity])
  have hl : 0 < L := by omega
  have hl' : 0 < (L:ℝ) := by positivity
  have hBL : B ≤ e/4 * L := by
    have h := (div_lt_iff₀ he).mp
      (show 4*B/e < L by linarith [show 0 < ((2*k:ℕ):ℝ) by positivity])
    linarith
  let η := min (d/L) (e/4)
  have heη : η ≤ e/4 := min_le_right _ _
  have hdη : η * L ≤ d := (le_div_iff₀ hl').mp (min_le_left _ _)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨L,η,hl,hη,?_⟩
  intro n
  let t := n / L
  have ht : L*t ≤ n := Nat.mul_div_le n L
  have ht' : n < L*(t+1) := Nat.lt_mul_div_succ n hl
  have htℝ : (L:ℝ)*t ≤ n := by exact_mod_cast ht
  have hsℝ : (n:ℝ) < (L:ℝ)*(t+1) := by exact_mod_cast ht'
  refine ⟨?_,?_,?_⟩
  · have hh := (Nat.mul_le_mul_right t hkL).trans ht
    rw [Nat.mul_assoc] at hh
    change k*t ≤ n/2
    omega
  · rw [← exp_add]
    apply exp_monotone
    have h₁ := mul_le_mul_of_nonneg_right hdη (by positivity : 0 ≤ (t:ℝ)+1)
    have h₂ := mul_le_mul_of_nonneg_left hsℝ.le hη.le
    change -d*t ≤ _
    linarith
  · have h₁ := mul_le_mul_of_nonneg_right hBL (by positivity : 0 ≤ (t:ℝ))
    have h₂ := mul_le_mul_of_nonneg_left htℝ (by positivity : 0 ≤ e/4)
    have h₃ := mul_le_mul_of_nonneg_right heη (by positivity : 0 ≤ (n:ℝ))
    have h₄ : (n:ℝ) ≤ (4/e) * exp (e/4*n) := by
      calc
        _ = (4/e) * (e/4*n) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (e/4*n)])
          (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₄ (exp_pos _).le) (exp_pos _).le)
    rw [mul_assoc,mul_left_comm _ (4/e),←exp_add,←exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_monotone
    change B*t + _ ≤ _
    linarith [mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) n)]

variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω}
    {X : Ω → G} {f : G → ℝ} {y : G}

def ExpAtoms (μ : Law Ω) (X : Ω → G) (A c : ℝ) : Prop :=
  ∀ i : ℕ, Atoms (μ.iid (Fin i)) (endpt X i) (A * exp (-c*i))

/-- The probability statement includes all n, including zero. -/
def FastOrder (μ : Law Ω) (X : Ω → G) (v : ℝ) : Prop :=
  ∃ D η : ℝ, 0 < D ∧ 0 < η ∧ ∀ n : ℕ,
    (μ.iid (Fin n)).pr (fun ω => Short (exp (v*n)) (endpt X n ω)) ≤ D*exp (-η*n)

theorem half_atoms (ha : ExpAtoms μ X A c) (hA : 0 ≤ A) (hc : 0 < c)
    {n j : ℕ} (hj : n/2 ≤ j) :
    Atoms (μ.iid (Fin j)) (endpt X j) ((A*exp c) * exp (-(c/2)*n)) := by
  intro a z hn
  apply (ha j a z hn).trans
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hA
  apply exp_monotone
  have h : (n:ℝ) ≤ 2*j+1 := by exact_mod_cast (show n ≤ 2*j+1 by omega)
  nlinarith

theorem rate_of_tests (hr : 1 ≤ r) (hC : NormBound f r C X) (hC0 : 0 ≤ C)
    (hA : 0 ≤ A) (hc : 0 < c) (ha : ExpAtoms μ X A c) (hv : PrefixTests μ X f)
    (hgap : 2*(r-1)*v < c) : FastOrder μ X v := by
  obtain ⟨k,δ,d,B,hk,hδ,hd,hB,hv⟩ := hv
  let e := (c/2 - (r-1)*v)*r⁻¹
  have hr' : 0 < r := by linarith
  have he : 0 < e := mul_pos (by linarith) (by positivity)
  obtain ⟨L,η,hL,hη,hs⟩ := scale hk hB hd he
  let H := A * exp c
  let P := (H*C)^r⁻¹
  have hH : 0 ≤ H := by unfold H; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨2 * exp d + P / δ * (4/e), η, by positivity, hη, ?_⟩
  intro n
  obtain ⟨h₁,h₂,h₃⟩ := hs n
  rw [add_mul,mul_assoc,mul_assoc]
  by_cases ht : 0 < n/L
  · obtain ⟨E,hE,hvis⟩ := hv (n/L) ht
    let m := n / 2
    let l := n - m
    have hml : m+l=n := by unfold l m; omega
    have hu := half_atoms ha hA hc (n:=n) (j:=m) le_rfl
    have hw := half_atoms ha hA hc (n:=n) (j:=l) (by unfold l m; omega)
    have h := finite_walk (exp_pos (v*n)).le hr (by positivity) (by positivity)
      hu hw hC hδ (hvis m h₁)
    rw [hml,cost_rate hr hH hC0,cost_rate hr hH hC0,←add_mul,←Nat.cast_add,hml] at h
    apply h.trans
    apply add_le_add (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    change (E.card:ℝ) * (n * (P * exp (-e*n))) / δ ≤ _
    calc
      _ = P / δ * (E.card * (n * exp (-e*n))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hE (by positivity)).trans h₃) (by positivity)
  · have hon : 1 ≤ exp d * exp (-η*n) := by
      simpa only [Nat.eq_zero_of_not_pos ht,Nat.cast_zero,mul_zero,exp_zero] using h₂
    have hP' : (μ.iid (Fin n)).pr (fun ω => Short (exp (v*n)) (endpt X n ω)) ≤ 1 := by
      apply le_trans ((μ.iid (Fin n)).mono (C:=fun _ => True) (by simp))
      simp [Law.pr,Law.total]
    exact hP'.trans ((show (1:ℝ) ≤ 2*(exp d * exp (-η*n)) by linarith).trans
      (le_add_of_nonneg_right (by positivity)))

/-- The order exponent v is admissible whenever 2(r−1)v is smaller than
the exponential decay exponent c of the conjugation atoms. This holds for
all r ≥ 1 and arbitrary finite probability laws. -/
theorem order_rate (hr : 1 ≤ r) (hC : NormBound f r C X)
    (hmean : ∀ z, Visible.expect μ (fun x => signal f (X x) z) = 0)
    (hfirst : 0 < Visible.expect μ (fun x => |signal f (X x) y|))
    (hA : 0 ≤ A) (hc : 0 < c) (ha : ExpAtoms μ X A c)
    (hgap : 2*(r-1)*v < c) : FastOrder μ X v := by
  obtain ⟨x,hx⟩ : ∃ x, X x ≠ 1 := by
    by_contra! h
    simp [Visible.expect,h,signal] at hfirst
  have h0 : 0 ≤ C := by simpa using hC x ∅
  exact rate_of_tests hr hC h0 hA hc ha
    (prefix_tests hr hC hmean hfirst hA hc (fun i z => (ha i).regular hx z)) hgap

end
end GroupBetti.MW.Order
