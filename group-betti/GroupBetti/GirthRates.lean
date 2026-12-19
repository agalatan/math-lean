-- group-betti/GroupBetti/GirthRates.lean
import GroupBetti.ExponentialRisk
import GroupBetti.GirthChain
import GroupBetti.QuotientHeat

/-! # Random generating tuples of large girth in the original group
The estimates are joint. Generation, the radius bound and girth hold for
the same random tuple. Only its image is assumed to avoid mixed words.
-/
noncomputable section
namespace GroupBetti.MW.Marking
open Real Filter Overlap
open scoped Classical

variable {G H Ω I : Type*} [Group G] [Group H] [Fintype Ω] {μ : Law Ω}
    {step : Ω → G} {len : H → ℕ} {L : G → ℕ} {l q : ℕ} {θ : ℝ}

/-- The fixed-coefficient version is enough for all the generating tuples. -/
def Supply (μ : Law Ω) (step : Ω → H) (θ : ℝ) :=
  ∀ A : Finset H, ∃ α : ℝ, 0 < α ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ k M : ℕ, (k:ℝ) ≤ exp (α*(n:ℝ)^θ) → (M:ℝ) ≤ exp (α*(n:ℝ)^θ) →
      walkRisk μ step n (Fin k) A M ≤ exp (-(c*(n:ℝ)^θ))

private theorem eventual_size {α : ℝ} (hα : 0 < α) (hθ : 0 < θ) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, D ≤ α*(n:ℝ)^θ := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)^θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop (D/α))] with n hn
  rw [mul_comm]; exact (div_le_iff₀ hα).mp hn

theorem supply_of_exponential_risk {t : Ω → H} (h : ExponentialRisk μ t len) : Supply μ t 1 := by
  intro A
  obtain ⟨α,hα,c,hc,h⟩ := h
  refine ⟨α,hα,c,hc,?_⟩
  simp only [Real.rpow_one]
  have hT := eventual_size hα (show (0:ℝ) < 1 by norm_num) ((A.sup len:ℕ) : ℝ)
  simp only [Real.rpow_one] at hT
  filter_upwards [h,hT] with n hn ht
  intro k M hk hm
  refine le_trans ?_ (hn k M (A.sup len) hk hm ht)
  apply Law.mono
  exact fun ω hw ha => hw (ha.mono (fun x hx => Finset.le_sup (f := len) hx) le_rfl)

theorem supply_of_polynomial {t : Ω → H} (h : PolynomialRisk μ t len θ)
    (hθ : 0 < θ) : Supply μ t θ := by
  intro A
  obtain ⟨C,R,d,hC,hR,hr⟩ := h
  let T := A.sup len
  have hb : (1:ℝ) ≤ A.card + (1:ℝ) := by simp
  obtain ⟨α,hα,c,hc,h⟩ := scale_stretched d hC.le hR hb hθ
  refine ⟨α,hα,c,hc,?_⟩
  filter_upwards [hr,h,eventual_size hα hθ T] with n hn hn' ht
  intro k M hk hm
  refine (hn k M T A (fun x hx => Finset.le_sup (f := len) hx)).trans
    (hn' _ _ _ _ hk hm ?_ ht)
  exact (le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ hb (Nat.succ_ne_zero _))

/-- A tuple generates, lies in the prescribed ball and has no freely
reduced relation of positive integer length strictly below r. -/
def Good (L : G → ℕ) (R : ℕ) (r : ℝ) (s : I → G) :=
  Subgroup.closure (Set.range s) = ⊤ ∧ (∀ i, L (s i) ≤ R) ∧
  ∀ w : List (I × Bool), w ≠ [] → w.IsChain Girth.Adj →
    (w.length : ℝ) < r → Girth.eval s w ≠ 1

private theorem good_of {D R : ℕ} {r : ℝ} {s : I → G}
    (h : Subgroup.closure (Set.range s) = ⊤ ∧ Girth.GirthGT s (D-1))
    (hr : ∀ i, L (s i) ≤ R) (hd : r ≤ D) : Good L R r s := by
  refine ⟨h.1,hr,fun w he hw hl => h.2 w he hw ?_⟩
  have : w.length < D := Nat.cast_lt.mp (hl.trans_le hd)
  omega

omit [Fintype Ω] in
theorem walk_length (hl : Length L) (hs : ∀ x, L (step x) ≤ 1) {n : ℕ}
    (ω : Fin n → Ω) (k : ℕ) : L (walk step ω k) ≤ k := by
  induction k with
  | zero => simp [walk,hl.one]
  | succ k ih =>
    rw [walk]
    exact (hl.mul _ _).trans (Nat.add_le_add ih (by split; apply hs; simp [hl.one]))

/-- The number of independent walks in the general construction is
floor(α n^θ / 4) + 1. -/
def extra (α θ : ℝ) (n : ℕ) := ⌊α*(n:ℝ)^θ/4⌋₊

private theorem scale_two {α : ℝ} (hα : 0 < α) (hθ : 0 < θ) (q : ℕ) :
    ∀ᶠ n : ℕ in atTop,
    let m := extra α θ n
    ((m+1:ℕ) : ℝ) ≤ exp (α*(n:ℝ)^θ) ∧
    ((q*(2^(m+1)-1):ℕ) : ℝ) ≤ exp (α*(n:ℝ)^θ) ∧
    exp ((α/4 * log 2)*(n:ℝ)^θ) ≤ ((2^(m+1):ℕ):ℝ) := by
  filter_upwards [eventual_size hα hθ (4*((q:ℝ)+1))] with n hn
  let m := extra α θ n
  let u := α*(n:ℝ)^θ
  change 4*((q:ℝ)+1) ≤ u at hn
  have hu : 0 ≤ u := by linarith
  have hmf : (m:ℝ) ≤ u/4 := Nat.floor_le (by positivity)
  have hml : u/4 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hm : ((m+1:ℕ) : ℝ) ≤ u/2 := by push_cast; linarith
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hex : ((2^(m+1):ℕ):ℝ) = exp (((m+1:ℕ):ℝ)*log 2) := by
    rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
    push_cast
    rfl
  change ((m+1:ℕ):ℝ) ≤ exp u ∧ _ ≤ exp u ∧ _ ≤ ((2^(m+1):ℕ):ℝ)
  refine ⟨by linarith [add_one_le_exp u],?_,?_⟩
  · have hq : (q:ℝ) ≤ exp (u/2) := by linarith [add_one_le_exp (u/2)]
    have hh : ((2^(m+1)-1:ℕ):ℝ) ≤ exp (u/2) := by
      refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans ?_
      rw [hex,exp_le_exp]
      exact (mul_le_of_le_one_right (by positivity)
        (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])).trans hm
    rw [Nat.cast_mul]
    exact (mul_le_mul hq hh (by positivity) (exp_pos _).le).trans (by rw [← exp_add]; ring_nf; exact le_rfl)
  · rw [hex,exp_le_exp]
    push_cast
    unfold u at hml
    nlinarith [mul_lt_mul_of_pos_right hml hl]

private theorem on_dictionary (φ : G →* H) (h : Supply μ (φ ∘ step) θ)
    (s : Fin l → G) :
    ∃ α : ℝ, 0 < α ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ k M : ℕ, (k:ℝ) ≤ exp (α*(n:ℝ)^θ) → (M:ℝ) ≤ exp (α*(n:ℝ)^θ) →
      ((μ.iid (Fin n)).iid (Fin k)).pr (fun ω =>
        ¬Avoid (φ ∘ fun i => walk step (ω i) n) (Girth.dictionary (φ ∘ s)) M)
          ≤ exp (-(c*(n:ℝ)^θ)) := by
  obtain ⟨A,hA,_⟩ := Girth.dictionary_size (φ ∘ s)
  obtain ⟨α,hα,c,hc,h⟩ := h A
  refine ⟨α,hα,c,hc,?_⟩
  filter_upwards [h] with n hn
  intro k M hk hM
  rw [← hA]
  refine le_trans ?_ (hn k M hk hM)
  apply Law.mono
  intro ω hω ha
  apply hω
  have e : (φ ∘ fun i => walk step (ω i) n) = fun i => walk (φ ∘ step) (ω i) n :=
    funext fun _ => map_walk φ step _ _
  rwa [e]

private theorem one_sample (φ : G →* H) (Y : Fin 1 → G) {A : Set H} {D : ℕ}
    (h : Avoid (φ ∘ Y) A D) : Girth.SingleAvoid (φ (Y 0)) A D := by
  let e : Unit ↪ Fin 1 := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩
  exact Avoid.girth (h.reindex e)

/-- Probabilistic Corollary 12, including the radius and generation
event, for stretched-exponential or exponential avoidance. -/
theorem shifted_rate (φ : G →* H) (h : Supply μ (φ ∘ step) θ) (hθ : 0 < θ)
    (hl : Length L) (hs : ∀ x, L (step x) ≤ 1) (s : Fin l → G)
    (hg : Subgroup.closure (Set.range s) = ⊤)
    (hn : ∀ i, (φ ∘ s) i ≠ 1) (hi : Function.Injective (φ ∘ s))
    (hq : l < q) (hcop : ∀ Y : G, Nat.Coprime q (orderOf Y)) :
    ∃ B : ℕ, ∃ b : ℝ, 0 < b ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (μ.iid (Fin n)).pr (fun ω => ¬Good L (B*n) (exp (b*(n:ℝ)^θ))
        (Girth.shifted s (walk step ω n) q)) ≤ exp (-(c*(n:ℝ)^θ)) := by
  obtain ⟨α,hα,c,hc,h⟩ := on_dictionary φ h s
  let B := Finset.univ.sup (fun i => L (s i))
  have hs' (i) : L (s i) ≤ B := Finset.le_sup (f := fun i => L (s i)) (Finset.mem_univ _)
  have := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨B+q,α/4*log 2,by positivity,c,hc,?_⟩
  filter_upwards [h,scale_two hα hθ q,eventually_ge_atTop 1] with n hh hscale hn'
  let D := 2^(extra α θ n+1)
  have h1 : (↑(1:ℕ):ℝ) ≤ exp (α*(n:ℝ)^θ) := by
    rw [Nat.cast_one]; exact one_le_exp (by positivity)
  rw [← Law.marginal _ (0 : Fin 1)]
  refine le_trans ?_ (hh 1 (q*(D-1)) h1 hscale.2.1)
  apply Law.mono
  intro ω hω ha
  apply hω
  exact good_of (Girth.coprime_girth φ s hg hn hi hq (walk step (ω 0) n)
    (hcop _) _ (one_sample φ _ ha))
    (fun i => (Girth.shifted_radius L hl.one hl.mul hs'
      (walk_length hl hs (ω 0) n) hq i).trans (by
        rw [Nat.add_mul B]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hn') _))
    hscale.2.2

/-- Probabilistic Proposition 11 with explicit tuple size. -/
theorem chain_rate (φ : G →* H) (h : Supply μ (φ ∘ step) θ) (hθ : 0 < θ)
    (hl : Length L) (hs : ∀ x, L (step x) ≤ 1) (s : Fin l → G)
    (hg : Subgroup.closure (Set.range s) = ⊤)
    (hn : ∀ i, (φ ∘ s) i ≠ 1) (hi : Function.Injective (φ ∘ s)) :
    ∃ B : ℕ, ∃ α : ℝ, 0 < α ∧ ∃ b : ℝ, 0 < b ∧ ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop,
      ((μ.iid (Fin n)).iid (Fin (extra α θ n + 1))).pr (fun ω =>
      ¬Good L (B*n) (exp (b*(n:ℝ)^θ))
        (Girth.Triangle.chain s (fun i => walk step (ω i) n) 2)) ≤ exp (-(c*(n:ℝ)^θ)) := by
  obtain ⟨α,hα,c,hc,h⟩ := on_dictionary φ h s
  let B := Finset.univ.sup (fun i => L (s i))
  let p := (l+1)*2+1
  have hs' (i) : L (s i) ≤ B := Finset.le_sup (f := fun i => L (s i)) (Finset.mem_univ _)
  have := log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨B+p,α,hα,α/4*log 2,by positivity,c,hc,?_⟩
  filter_upwards [h,scale_two hα hθ p,eventually_ge_atTop 1] with n hh hscale hn'
  let D := 2^(extra α θ n+1)
  refine le_trans ?_ (hh _ (p*(D-1)) hscale.1 hscale.2.1)
  apply Law.mono
  intro ω hω ha
  apply hω
  exact good_of (Girth.Triangle.growing_girth φ s hg hi hn
    (fun i => walk step (ω i) n) (by decide : 0 < 2) ha)
    (fun i => (Girth.Triangle.chain_radius s _ L hl.one hl.mul hs'
      (fun i => walk_length hl hs (ω i) n) 2 i).trans (by
        rw [Nat.add_mul B]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hn') _))
    hscale.2.2

/-- For walks satisfying ExponentialRisk, change the output marking by the
triangular formula with N = 2. The rank is l + 1 + floor(α n / 4). -/
theorem growing_girth (φ : G →* H) (h : ExponentialRisk μ (φ ∘ step) len)
    (hl : Length L) (hs : ∀ x, L (step x) ≤ 1) (s : Fin l → G)
    (hg : Subgroup.closure (Set.range s) = ⊤)
    (hn : ∀ i, (φ ∘ s) i ≠ 1) (hi : Function.Injective (φ ∘ s)) :
    ∃ B : ℕ, ∃ α : ℝ, 0 < α ∧ ∃ b : ℝ, 0 < b ∧ ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop,
      ((μ.iid (Fin n)).iid (Fin (extra α 1 n + 1))).pr (fun ω =>
      ¬Good L (B*n) (exp (b*n))
        (Girth.Triangle.chain s (fun i => walk step (ω i) n) 2)) ≤ exp (-(c*n)) := by
  simpa only [Real.rpow_one] using
    chain_rate φ (supply_of_exponential_risk h) zero_lt_one hl hs s hg hn hi

/-- Single-walk form of Corollary 12. -/
theorem coprime_girth (φ : G →* H) (h : ExponentialRisk μ (φ ∘ step) len)
    (hl : Length L) (hs : ∀ x, L (step x) ≤ 1) (s : Fin l → G)
    (hg : Subgroup.closure (Set.range s) = ⊤)
    (hn : ∀ i, (φ ∘ s) i ≠ 1) (hi : Function.Injective (φ ∘ s))
    (hq : l < q) (hcop : ∀ Y : G, Nat.Coprime q (orderOf Y)) :
    ∃ B : ℕ, ∃ b : ℝ, 0 < b ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (μ.iid (Fin n)).pr (fun ω => ¬Good L (B*n) (exp (b*n))
        (Girth.shifted s (walk step ω n) q)) ≤ exp (-(c*n)) := by
  simpa only [Real.rpow_one] using
    shifted_rate φ (supply_of_exponential_risk h) zero_lt_one hl hs s hg hn hi hq hcop

/-- Concrete 5-group specialization. On the good event, the random triple
(Y³, aY, bY²) generates G, lies in the ball of radius Bn and has girth
at least exp(dn), with d positive and independent of n. -/
theorem torsion5 (φ : G →* H) (h : ExponentialRisk μ (φ ∘ step) len)
    (hl : Length L) (hs : ∀ x, L (step x) ≤ 1) (a b : G)
    (hg : Subgroup.closure ({a,b} : Set G) = ⊤)
    (ha : φ a ≠ 1) (hb : φ b ≠ 1) (hne : φ a ≠ φ b)
    (ht : ∀ Y : G, ∃ m : ℕ, Y ^ (5 ^ m : ℕ) = 1) :
    ∃ B : ℕ, ∃ d : ℝ, 0 < d ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (μ.iid (Fin n)).pr (fun ω => ¬Good L (B*n) (exp (d*n))
        (Girth.triple a b (walk step ω n))) ≤ exp (-(c*n)) := by
  have hc (Y : G) : Nat.Coprime 3 (orderOf Y) := by
    obtain ⟨m,hm⟩ := ht Y
    exact Nat.Coprime.of_dvd_right (orderOf_dvd_iff_pow_eq_one.mpr hm)
      ((show Nat.Coprime 3 5 from by decide).pow_right m)
  have gen : Subgroup.closure (Set.range (Girth.pair a b)) = ⊤ := by rwa [Girth.pair_range]
  have himg : ∀ i, (φ ∘ Girth.pair a b) i ≠ 1 := by
    simp [Fin.forall_fin_two,Girth.pair,ha,hb]
  have hinj : Function.Injective (φ ∘ Girth.pair a b) := by
    simp [Function.Injective,Fin.forall_fin_two,Girth.pair,hne,Ne.symm hne]
  exact coprime_girth φ h hl hs (Girth.pair a b) gen himg hinj (by decide : 2 < 3) hc

private theorem dominate {α : ℝ} (hα : 0 < α) (hθ : 0 < θ) (C d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((C * n^d : ℕ) : ℝ) ≤ exp (α*(n:ℝ)^θ) := by
  have h := absorb_stretched d (by positivity : 0 ≤ (C:ℝ)) hθ hα
  filter_upwards [h] with n hn
  rw [zero_mul,neg_zero,exp_zero,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul] at hn
  push_cast
  exact le_trans (by gcongr; linarith) hn

private theorem fixed_risks (l m j : ℕ) {α : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧
      ((m+1:ℕ):ℝ) ≤ exp (α*(n:ℝ)^θ) ∧
      ((((l+1)*n^j+1)*((n^j)^(m+1)-1):ℕ):ℝ) ≤ exp (α*(n:ℝ)^θ) := by
  filter_upwards [eventually_ge_atTop 1,dominate hα hθ (m+1) 0,
    dominate hα hθ (l+2) (j*(m+2))] with n hn h h'
  refine ⟨hn,by simpa using h,(Nat.cast_le.mpr ?_).trans h'⟩
  have hp : 1 ≤ n^j := Nat.pow_pos hn
  calc
    _ ≤ ((l+2)*n^j)*((n^j)^(m+1)) :=
      Nat.mul_le_mul (by rw [Nat.succ_mul (l+1)]; omega) (Nat.sub_le _ _)
    _ = _ := by rw [pow_mul,pow_succ' _ (m+1),Nat.mul_assoc]

/-- At fixed rank one may use the N = n^j construction for any fixed
integer j. The failure probability remains stretched-exponentially small. -/
theorem fixed_rate (φ : G →* H) (h : Supply μ (φ ∘ step) θ) (hθ : 0 < θ)
    (hl : Length L) (hs : ∀ x, L (step x) ≤ 1) (s : Fin l → G)
    (hg : Subgroup.closure (Set.range s) = ⊤)
    (hn : ∀ i, (φ ∘ s) i ≠ 1) (hi : Function.Injective (φ ∘ s)) (m j : ℕ) :
    ∃ B : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ((μ.iid (Fin n)).iid (Fin (m+1))).pr (fun ω =>
      ¬Good L (B*n^(j+1)) (((n^j)^(m+1):ℕ):ℝ)
        (Girth.Triangle.chain s (fun i => walk step (ω i) n) (n^j))) ≤
        exp (-(c*(n:ℝ)^θ)) := by
  obtain ⟨α,hα,c,hc,h⟩ := on_dictionary φ h s
  let B := Finset.univ.sup (fun i => L (s i))
  have hs' (i) : L (s i) ≤ B := Finset.le_sup (f := fun i => L (s i)) (Finset.mem_univ _)
  refine ⟨B+(l+2),c,hc,?_⟩
  filter_upwards [h,fixed_risks l m j hα hθ] with n hh hscale
  refine le_trans ?_ (hh (m+1) _ hscale.2.1 hscale.2.2)
  apply Law.mono
  intro ω hω ha
  apply hω
  have hp : 0 < n^j := Nat.pow_pos hscale.1
  refine good_of (Girth.Triangle.growing_girth φ s hg hi hn
    (fun i => walk step (ω i) n) hp ha) ?_ le_rfl
  intro i
  refine (Girth.Triangle.chain_radius s _ L hl.one hl.mul hs'
      (fun i => walk_length hl hs (ω i) n) (n^j) i).trans ?_
  rw [Nat.add_mul B,pow_succ,← Nat.mul_assoc (l+2)]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.mul_pos hp hscale.1))
    (Nat.mul_le_mul_right _ (by rw [Nat.succ_mul (l+1)]; omega))

private theorem choose_time (K j : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∃ n : ℕ, K ≤ n ∧ 1 ≤ n ∧ n^(j+2) ≤ R ∧ R ≤ n^(j+3) := by
  let D := K+1+2^(j+2)
  filter_upwards [eventually_ge_atTop (D^(j+2))] with R hR
  have hex : ∃ i : ℕ, R < i^(j+2) := by
    refine ⟨R+1,(Nat.lt_succ_self _).trans_le ?_⟩
    exact le_self_pow₀ (by omega) (by omega)
  have hlo : D < Nat.find hex := by
    by_contra! h
    exact (Nat.not_lt.mpr ((Nat.pow_le_pow_left h _).trans hR)) (Nat.find_spec hex)
  have hu := Nat.find_spec hex
  have hm : ∀ {i}, i < Nat.find hex → ¬ R < i^(j+2) := fun h => Nat.find_min hex h
  generalize Nat.find hex = i at hu hm hlo
  cases i with
  | zero => exact (Nat.not_lt_zero D hlo).elim
  | succ n =>
    have hd : D ≤ n := by omega
    have hn : K+1 ≤ n := (Nat.le_add_right _ _).trans hd
    refine ⟨n,by omega,by omega,le_of_not_gt (hm (Nat.lt_succ_self _)),hu.le.trans ?_⟩
    calc
      _ ≤ (2*n)^(j+2) := Nat.pow_le_pow_left (by omega) _
      _ = 2^(j+2)*n^(j+2) := mul_pow _ _ _
      _ ≤ n*n^(j+2) := Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans hd)
      _ = _ := (pow_succ' n (j+2)).symm

/-- The probability statement implies an actual successful configuration. -/
theorem exists_good {E : Ω → Prop} {r : ℝ} (h : μ.pr (fun x => ¬ E x) ≤ r)
    (hr : r < 1) : ∃ x, E x := by
  by_contra! h'
  simp [Law.pr,h',Law.total] at h
  exact hr.not_ge h

/-- Fixed rank assertion of Proposition 11. For *each* integer m+1 > b,
l+m+1 generators suffice for all large radii. The proof uses a polynomial
choice of N and walk times and does not round logarithms. -/
theorem fixed_rank [Infinite H] (φ : G →* H) (hφ : Function.Surjective φ)
    (h : Supply μ (φ ∘ step) θ) (hθ : 0 < θ)
    (hl : Length L) (hs : ∀ x, L (step x) ≤ 1) (s : Fin l → G)
    (hg : Subgroup.closure (Set.range s) = ⊤)
    (m : ℕ) {b : ℝ} (hb : 0 < b) (hm : b < (m:ℝ)+1) :
    ∀ᶠ R : ℕ in atTop, ∃ t : Fin (m+1) ⊕ Fin l → G, Good L R ((R:ℝ)^b) t := by
  obtain ⟨s',hg',hn,hi⟩ := Girth.choose_generators φ hφ s hg
  obtain ⟨j,hj⟩ := exists_nat_gt (3*b/((m:ℝ)+1-b))
  have hex : ((j+3:ℕ):ℝ)*b ≤ ((j*(m+1):ℕ):ℝ) := by
    push_cast
    linarith [(div_lt_iff₀ (sub_pos.mpr hm)).mp hj]
  obtain ⟨B,c,hc,h⟩ := fixed_rate φ h hθ hl hs s' hg' hn hi m j
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  filter_upwards [choose_time (K+B) j] with R hR
  obtain ⟨n,hkn,hn,hr,hr'⟩ := hR
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hfail : exp (-(c*(n:ℝ)^θ)) < 1 :=
    exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  obtain ⟨ω,hg'',hball,hgirth⟩ := exists_good (hK n (by omega)) hfail
  refine ⟨_,hg'',fun i => (hball i).trans ?_,fun w he hw hlen => hgirth w he hw ?_⟩
  · refine le_trans (Nat.mul_le_mul_right _ (by omega : B ≤ n)) ?_
    rwa [← pow_succ' n]
  · refine hlen.trans_le ?_
    calc
      _ ≤ ((n^(j+3):ℕ):ℝ)^b := Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hr') hb.le
      _ = (n:ℝ)^(((j+3:ℕ):ℝ)*b) := by
        rw [Real.rpow_natCast_mul (by positivity),Nat.cast_pow]
      _ ≤ (n:ℝ)^((j*(m+1):ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le hn' hex
      _ = _ := by rw [Real.rpow_natCast,pow_mul,Nat.cast_pow,Nat.cast_pow]

/-- Existence statement with the size bound written out, allowing arbitrary
input generators in G and selecting separated markers in H internally. -/
theorem growing_rank [Infinite H] (φ : G →* H) (hφ : Function.Surjective φ)
    (h : Supply μ (φ ∘ step) θ) (hθ : 0 < θ)
    (hl : Length L) (hs : ∀ x, L (step x) ≤ 1) (s : Fin l → G)
    (hg : Subgroup.closure (Set.range s) = ⊤) :
    ∃ B : ℕ, ∃ d b : ℝ, 0 < d ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (m : ℕ) (t : Fin (m+1) ⊕ Fin l → G),
        ((m+1+l:ℕ):ℝ) ≤ d*(n:ℝ)^θ ∧ Good L (B*n) (exp (b*(n:ℝ)^θ)) t := by
  obtain ⟨s',hg',hn,hi⟩ := Girth.choose_generators φ hφ s hg
  obtain ⟨B,α,hα,b,hb,c,hc,h⟩ := chain_rate φ h hθ hl hs s' hg' hn hi
  refine ⟨B,α,b,hα,hb,?_⟩
  filter_upwards [h,eventual_size hα hθ (2*((l:ℝ)+1)),eventually_ge_atTop 1] with n hh hsize hn'
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn'
  have hfail : exp (-(c*(n:ℝ)^θ)) < 1 :=
    exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  obtain ⟨ω,hgood⟩ := exists_good hh hfail
  refine ⟨extra α θ n,_,?_,hgood⟩
  have hf : (extra α θ n:ℝ) ≤ α*(n:ℝ)^θ/4 := Nat.floor_le (by positivity)
  push_cast
  linarith

/-- Finitely many primes among all element orders. The condition also
forces torsion since orderOf is zero on elements of infinite order.
The exponent q is chosen once, before the sampling time is chosen. -/
theorem finite_primes [Infinite H] (φ : G →* H) (hφ : Function.Surjective φ)
    (h : Supply μ (φ ∘ step) θ) (hθ : 0 < θ)
    (hl : Length L) (hs : ∀ x, L (step x) ≤ 1) (s : Fin l → G)
    (hg : Subgroup.closure (Set.range s) = ⊤)
    (hp : {p : ℕ | Nat.Prime p ∧ ∃ x : G, p ∣ orderOf x}.Finite) :
    ∃ (s' : Fin l → G) (q B : ℕ) (b c : ℝ), l < q ∧ Nat.Prime q ∧
      0 < b ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (μ.iid (Fin n)).pr (fun ω => ¬Good L (B*n) (exp (b*(n:ℝ)^θ))
        (Girth.shifted s' (walk step ω n) q)) ≤ exp (-(c*(n:ℝ)^θ)) := by
  obtain ⟨s',hg',hn,hi⟩ := Girth.choose_generators φ hφ s hg
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (l + hp.toFinset.sup id + 1)
  have hc (Y : G) : Nat.Coprime q (orderOf Y) := by
    refine hprime.coprime_iff_not_dvd.mpr ?_
    intro hqY
    have hu : q ∈ hp.toFinset := (hp.mem_toFinset).mpr ⟨hprime,Y,hqY⟩
    have hv : q ≤ hp.toFinset.sup id := Finset.le_sup (f:=id) hu
    omega
  obtain ⟨B,b,hb,c,hc',h⟩ := shifted_rate φ h hθ hl hs s' hg' hn hi (by omega : l < q) hc
  exact ⟨s',q,B,b,c,by omega,hprime,hb,hc',h⟩

end GroupBetti.MW.Marking
