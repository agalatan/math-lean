-- group-betti/GroupBetti/Budget.lean
import GroupBetti.Dictionary
import GroupBetti.OverlapTuple

/-! # Explicit polynomial needed to pay for all the bad events -/
noncomputable section
namespace GroupBetti.MW

def budgetDegree (p : ℕ) := 8+16*p
def budgetConstant (s p : ℕ) (L δ : ℝ) :=
  7 * ((2*((s:ℝ)+2)+1) * ((12*L/δ)^p+1)^2)^2

theorem budgetConstant_pos (s p : ℕ) {L δ : ℝ} (hL : 0 ≤ L) (hd : 0 < δ) :
    0 < budgetConstant s p L δ := by
  unfold budgetConstant
  positivity

private theorem cap_bound (n M T p : ℕ) {K L δ : ℝ} (hL : 0 ≤ L) (hd : 0 < δ)
    (hK : 2 + (n:ℝ) + M + T ≤ K) :
    (cap L (δ/(((M:ℝ)+2)*(2*n+2))) (1+T+radius n M T) p : ℝ)
      ≤ ((12*L/δ)^p+1)*K^(4*p) := by
  have hn : (0:ℝ) ≤ n := by positivity
  have ht : (0:ℝ) ≤ T := by positivity
  have hm : (0:ℝ) ≤ M := by positivity
  have hK' : 1 ≤ K := by linarith
  have hN : ((1+T+radius n M T : ℕ) : ℝ) ≤ 6*K^2 := by
    unfold radius
    push_cast
    calc
      _ ≤ K + 2*(K*(2*K)) := by gcongr <;> linarith
      _ ≤ _ := by nlinarith
  have hD : ((M:ℝ)+2)*(2*n+2) ≤ 2*K^2 := by
    calc
      _ ≤ K*(2*K) := by gcongr <;> linarith
      _ = _ := by ring
  unfold cap
  refine le_trans (Nat.ceil_lt_add_one (by positivity)).le ?_
  rw [← div_pow, div_div_eq_mul_div, add_mul _ 1, one_mul]
  refine add_le_add ?_ (one_le_pow₀ hK')
  calc
    _ ≤ (L*(6*K^2)*(2*K^2)/δ)^p := by gcongr
    _ = _ := by rw [pow_mul, ← mul_pow]; congr 1; ring

private theorem label_bound (s a c p : ℕ) {K Z : ℝ}
    (hK : 1 ≤ K) (ha : (a:ℝ) ≤ K) (hZ : 1 ≤ Z) (hc : (c:ℝ) ≤ Z*K^(4*p)) :
    (labelBudget s a c : ℝ) ≤ (2*((s:ℝ)+2)+1)*Z^2*K^(1+8*p) := by
  let W := Z*K^(4*p)
  have hw : 1 ≤ W := one_le_mul_of_one_le_of_one_le hZ (one_le_pow₀ hK)
  let d := ((s:ℝ)+2*a)*c
  have hd : d ≤ ((s:ℝ)+2)*K*W := by
    have hs : (s:ℝ) ≤ s*K := le_mul_of_one_le_right (by positivity) hK
    apply mul_le_mul _ hc (by positivity) (by positivity)
    linarith
  unfold labelBudget
  dsimp only
  push_cast
  change d + (d+1)*c ≤ _
  calc
    _ ≤ d*W + (d+1)*c := by
      exact add_le_add_left (le_mul_of_one_le_right (by unfold d; positivity) hw) _
    _ ≤ (((s:ℝ)+2)*K*W)*W + (((s:ℝ)+2)*K*W+K*W)*W := by
      have hd' : 0 ≤ d := by unfold d; positivity
      have hkw := one_le_mul_of_one_le_of_one_le hK hw
      gcongr
    _ = _ := by unfold W; ring

private theorem overlap_bound (k n a e p : ℕ) {K B : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B)
    (hk : (k:ℝ) ≤ K) (hn : (n:ℝ)+1 ≤ K) (ha : (a:ℝ) ≤ K) (he : (e:ℝ) ≤ B*K^(1+8*p)) :
    Overlap.cost k n a e + 2*(k:ℝ) ≤ 7 * B^2 * K^(budgetDegree p) := by
  let U := B*K^(1+8*p)
  have hu : 1 ≤ U := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hK)
  let V := K^2*K^4*U^2
  have hh : K^2 ≤ V := by
    exact le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hK))
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu))
  have hk2 : (k:ℝ) ≤ K^2 := hk.trans (by nlinarith)
  have h1 : (k:ℝ)*a ≤ V := le_trans (by rw [sq]; gcongr) hh
  have h2 : ((n:ℝ)+1)^2 ≤ K^4 :=
    le_trans (pow_le_pow_left₀ (by positivity) hn _) (pow_le_pow_right₀ hK (by decide))
  have h3 : (k:ℝ)*(n+1 : ℝ)^2*e^2 ≤ V := by unfold V; gcongr
  have h4 : (k:ℝ)*(n+1 : ℝ)^4*e^2 ≤ V := by unfold V; gcongr
  have h5 : (k:ℝ)^2*(n+1 : ℝ)^4*e^2 ≤ V := by unfold V; gcongr
  calc
    _ ≤ 7*V := by
      unfold Overlap.cost
      linarith only [h1,h3,h4,h5,hk2.trans hh]
    _ = _ := by unfold V U budgetDegree; ring

theorem cost_bound (s a n k M T p : ℕ) {L δ : ℝ} (hL : 0 ≤ L) (hd : 0 < δ) :
    Overlap.cost k n a (labelBudget s a (cap L (δ/(((M:ℝ)+2)*(2*n+2))) (1+T+radius n M T) p))
      + 2*(k:ℝ) ≤ budgetConstant s p L δ * ((2:ℝ)+n+k+M+a+T)^(budgetDegree p) := by
  let K := (2:ℝ)+n+k+M+a+T
  let Z := (12*L/δ)^p+1
  have hZ : 1 ≤ Z := le_add_of_nonneg_left (by positivity)
  have hK : 1 ≤ K := by unfold K; linarith
  have hB : 1 ≤ (2*((s:ℝ)+2)+1)*Z^2 :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) (one_le_pow₀ hZ)
  have ha : (a:ℝ) ≤ K := by unfold K; linarith
  have hc := cap_bound n M T p hL hd (K := K) (by unfold K; linarith)
  exact overlap_bound k n a _ p hK hB (by linarith) (by linarith) ha
    (label_bound s a _ p hK ha hZ hc)

end GroupBetti.MW
