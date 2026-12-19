-- group-betti/GroupBetti/OrderSuffix.lean
import GroupBetti.OrderBlocks

/-! # Uniform order estimate for a walk followed by a fixed last factor -/
namespace GroupBetti.MW.Order
open Finset Real Overlap
open scoped Classical
noncomputable section

variable {G Ω : Type*} [Group G] [Fintype Ω] {r C A c v d B δ : ℝ} {μ : Law Ω}
    {X : Ω → G} {f : G → ℝ} {y : G}

def GoodLast (f : G → ℝ) (r C : ℝ) (z : G) :=
  ∀ E : Finset G, ∑ x ∈ E, |signal f z x|^r ≤ C

theorem Atoms.tail (ha : Atoms μ X A) (z : G) : Atoms μ (fun x => X x * z) A := by
  intro u w hu
  have hn : z*u*z⁻¹ ≠ 1 := by
    intro he
    exact hu (by simpa [mul_assoc] using congrArg (fun y => z⁻¹*y*z) he)
  apply le_trans (μ.mono ?_) (ha _ w hn)
  intro x h
  simpa only [mul_inv_rev,mul_assoc] using h

omit [Fintype Ω] in
theorem NormBound.tail (hC : NormBound f r C X) (hC0 : 0 ≤ C) (hr : 1 ≤ r)
    {z : G} (hz : GoodLast f r C z) (l : ℕ) (hl : 1 ≤ l) :
    NormBound f r ((l:ℝ)^r*(2^r*C)) (fun ω => endpt X l ω * z) := by
  let Y : Option Ω → G := fun o => o.elim z X
  have ht : NormBound f r C Y := by
    rintro (_|i)
    · exact hz
    · exact hC i
  intro ω E
  let η (i : Fin (l+1)) : Option Ω := if h : i.val < l then some (ω ⟨i.val,h⟩) else none
  have he (j : ℕ) (hj : j ≤ l) : Overlap.walk Y η j = Overlap.walk X ω j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Overlap.walk,Overlap.walk,ih (by omega),dite_eq_left (show j < l+1 by omega),dite_eq_left (show j < l from hj)]
      simp [Y,η,show j < l from hj]
  have h : endpt Y (l+1) η = endpt X l ω * z := by
    unfold endpt
    rw [Overlap.walk,he l le_rfl]
    simp [Y,η]
  dsimp only
  rw [← h]
  apply (ht.walk hr (l+1) η E).trans
  rw [←mul_assoc, ← mul_rpow (Nat.cast_nonneg _) (by norm_num)]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow (Nat.cast_nonneg _)
    (by exact_mod_cast (show l+1 ≤ l*2 by omega)) (by linarith)) hC0

def FastTail (μ : Law Ω) (X : Ω → G) (f : G → ℝ) (r C v : ℝ) :=
  ∃ D η : ℝ, 0 < D ∧ 0 < η ∧ ∀ (n : ℕ) (z : G), GoodLast f r C z →
    (μ.iid (Fin n)).pr (fun ω => Short (exp (v*n)) (endpt X n ω * z)) ≤ D*exp (-η*n)

theorem tail_of_tests (hr : 1 ≤ r) (hC : NormBound f r C X) (hC0 : 0 ≤ C)
    (hA : 0 ≤ A) (hc : 0 < c) (ha : ExpAtoms μ X A c) (hv : PrefixTests μ X f)
    (hgap : 2*(r-1)*v < c) : FastTail μ X f r C v := by
  obtain ⟨k,δ,d,B,hk,hδ,hd,hB,hv⟩ := hv
  let e := (c/2 - (r-1)*v)*r⁻¹
  have hr' : 0 < r := by linarith
  have he : 0 < e := mul_pos (by linarith) (by positivity)
  obtain ⟨L,η,hL,hη,hs⟩ := scale hk hB hd he
  let H := A * exp c
  let P := (H*(2^r*C))^r⁻¹
  have hH : 0 ≤ H := by unfold H; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hC' : NormBound f r (2^r*C) X := fun i E => (hC i E).trans
    (le_mul_of_one_le_left hC0 (Real.one_le_rpow (by norm_num) hr'.le))
  refine ⟨2 * exp d + P / δ * (4/e), η, by positivity, hη, ?_⟩
  intro n z hz
  obtain ⟨h₁,h₂,h₃⟩ := hs n
  rw [add_mul,mul_assoc,mul_assoc]
  by_cases ht : 0 < n/L
  · obtain ⟨E,hE,hvis⟩ := hv (n/L) ht
    let m := n / 2
    let l := n - m
    have hml : m+l=n := by unfold l m; omega
    have hl : 1 ≤ l := by
      have hh := Nat.mul_pos hk ht
      unfold l m
      omega
    have hu := half_atoms ha hA hc (n:=n) (j:=m) le_rfl
    have hw := half_atoms ha hA hc (n:=n) (j:=l) (by unfold l m; omega)
    have h := probability (exp_pos (v*n)).le hr (by positivity) (by positivity)
      hu ((hw.tail z).inverse (by positivity)) (hC'.walk hr m)
      (hC.tail hC0 hr hz l hl).inverse hδ (hvis m h₁)
    simp only [inv_inv,←mul_assoc (endpt X m _) (endpt X l _) z] at h
    have hx := split_walk μ X m l (fun x => Short (exp (v*n)) (x*z))
    rw [hml] at hx
    rw [hx]
    rw [cost_rate hr hH (by positivity),cost_rate hr hH (by positivity),
      ←add_mul,←Nat.cast_add,hml] at h
    apply h.trans
    apply add_le_add (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    change (E.card:ℝ) * (n * (P * exp (-e*n))) / δ ≤ _
    calc
      _ = P / δ * (E.card * (n * exp (-e*n))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hE (by positivity)).trans h₃) (by positivity)
  · have hon : 1 ≤ exp d * exp (-η*n) := by
      simpa only [Nat.eq_zero_of_not_pos ht,Nat.cast_zero,mul_zero,exp_zero] using h₂
    have hP' : (μ.iid (Fin n)).pr
        (fun ω => Short (exp (v*n)) (endpt X n ω*z)) ≤ 1 := by
      apply le_trans ((μ.iid (Fin n)).mono (C:=fun _ => True) (by simp))
      simp [Law.pr,Law.total]
    exact hP'.trans ((show (1:ℝ) ≤ 2*(exp d * exp (-η*n)) by linarith).trans
      (le_add_of_nonneg_right (by positivity)))

theorem sharp_tail [Nontrivial G] (hr : 1 ≤ r) (hC : NormBound f r C X)
    (hmean : ∀ z, Visible.expect μ (fun x => signal f (X x) z) = 0)
    (hfirst : 0 < Visible.expect μ (fun x => |signal f (X x) y|))
    (hv : 0 < v) (hgap : 2*(r-1)*v < log (1/kappa μ X)) : FastTail μ X f r C v := by
  rw [one_div,log_inv] at hgap
  obtain ⟨d,hd,hd'⟩ := exists_between hgap
  have hpos : 0 < d := lt_of_le_of_lt (by positivity) hd
  have hk : kappa μ X < exp (-d) := by
    rw [← exp_log (kappa_pos μ X), exp_lt_exp]
    linarith
  obtain ⟨B,hB,h⟩ := expAtoms_of_kappa hpos hk
  obtain ⟨x,hx⟩ : ∃ x, X x ≠ 1 := by
    by_contra! h
    simp [Visible.expect,h,signal] at hfirst
  have h0 : 0 ≤ C := by simpa using hC x ∅
  exact tail_of_tests hr hC h0 hB.le hpos h
    (prefix_tests hr hC hmean hfirst hB.le hpos (fun i z => (h i).regular hx z)) hd

end
end GroupBetti.MW.Order
