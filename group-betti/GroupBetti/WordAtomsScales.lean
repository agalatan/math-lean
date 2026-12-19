-- group-betti/GroupBetti/WordAtomsScales.lean
import GroupBetti.WordAtoms

/-! # Corollary 10. Individual and simultaneous scales
The final estimates are for the free product itself. The common substitution
fixes G, separates the entire ball and comes with a bound on image lengths.
-/
noncomputable section
namespace GroupBetti.MW.WordAtoms
open Finset Filter Real Mixed Overlap
open scoped Classical
variable {G Ω I : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {step : Ω → G}
    {len : G → ℕ} {θ : ℝ} {B : ℕ}

private theorem choose_length {D a : ℝ} (hd : 0 < D) (ha : 0 < a) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, a ≤ x → ∃ n : ℕ, 1 ≤ n ∧
      D*x ≤ (n:ℝ)^θ ∧ (n:ℝ) ≤ C*x^θ⁻¹ := by
  refine ⟨D^θ⁻¹+(a^θ⁻¹)⁻¹,by positivity,?_⟩
  intro x hx
  have hp := ha.trans_le hx
  let y := (D*x)^θ⁻¹
  have hy : 0 < y := by unfold y; positivity
  refine ⟨⌈y⌉₊,Nat.ceil_pos.mpr hy,?_,?_⟩
  · have h := Real.rpow_le_rpow hy.le (Nat.le_ceil y) hθ.le
    rwa [show y^θ = D*x from Real.rpow_inv_rpow (by positivity) hθ.ne'] at h
  · refine (Nat.ceil_lt_add_one hy.le).le.trans ?_
    unfold y
    rw [add_mul,Real.mul_rpow hd.le hp.le]
    apply add_le_add_right
    rw [le_inv_mul_iff₀ (by positivity),mul_one]
    exact Real.rpow_le_rpow ha.le hx (by positivity)

private theorem time_log (d : ℕ) {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (hθ : 0 < θ) :
    ∃ L : ℝ, 0 < L ∧ ∀ m : ℕ, ∃ n : ℕ, (n:ℝ) ≤ L*(log (2+m))^θ⁻¹ ∧
      C * (2+(m:ℝ))^d * exp (-(c*(n:ℝ)^θ)) < 1 := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  let A := |log C| / log 2
  have hA : 0 ≤ A := by unfold A; positivity
  let D := (A+d+1)/c
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨L,hL,h⟩ := choose_length hD hl hθ
  refine ⟨L,hL,fun m => ?_⟩
  have hm := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ 2+m by simp)
  obtain ⟨n,_,hn,hn'⟩ := h _ hm
  refine ⟨n,hn',?_⟩
  rw [exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _),one_mul]
  have hh : log C ≤ A*log (2+m) := by
    refine le_trans (le_abs_self _) ?_
    calc
      _ = A * log 2 := (div_mul_cancel₀ _ hl.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hA
  have hd : c*D = A+d+1 := mul_div_cancel₀ _ hc.ne'
  rw [← Real.log_lt_log_iff (by positivity) (exp_pos _),
    Real.log_mul hC.ne' (by positivity),log_pow,log_exp]
  have h' := mul_le_mul_of_nonneg_left hn hc.le
  rw [← mul_assoc,hd] at h'
  linarith

/-- Individual non-solutions. The radius is independent of the number of
unused variables. Constants unequal to one are included. -/
theorem individual (h : PolynomialRisk μ step len θ) (hl : Length len)
    (hs : ∀ x, len (step x) ≤ 1) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type*} [Fintype I] (m : ℕ) (u : FP G I),
      u ∈ Ball len m → u ≠ 1 → ∃ X : I → G, subst X u ≠ 1 ∧
      ∀ i, (len (X i):ℝ) ≤ C * (log (2+m))^θ⁻¹ := by
  obtain ⟨K,c,d,hK,hc,h⟩ := atom_of_polynomial_risk h hl hs hθ
  obtain ⟨C,hC,ht⟩ := time_log d hK hc hθ
  refine ⟨C,hC,?_⟩
  intro I _ m u hu hn
  by_cases hv : Const u
  · obtain ⟨a,rfl⟩ := hv
    refine ⟨fun _ => 1,?_,fun i => ?_⟩
    · rw [subst_inl]
      intro he
      exact hn (by simp [he])
    · have hlog := Real.log_pos (show (1:ℝ) < 2+m by linarith)
      rw [hl.one,Nat.cast_zero]; positivity
  obtain ⟨n,hr,hn'⟩ := ht m
  have hh := h m n u hu hv 1
  have hex : ∃ ω : I → Fin n → Ω, subst (fun i => walk step (ω i) n) u ≠ 1 := by
    by_contra! hbad
    simp [Law.pr,hbad,Law.total] at hh
    exact hn'.not_ge hh
  obtain ⟨ω,hω⟩ := hex
  exact ⟨_,hω,fun i => (Nat.cast_le.mpr (Marking.walk_length hl hs (ω i) n)).trans hr⟩

private theorem cutoff (h : PolynomialRisk μ step len θ) (hl : Length len)
    (hθ : 0 < θ) (hb : Balls len B) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ n : ℕ in atTop, ∀ k M T : ℕ,
    (k:ℝ) ≤ exp (α*(n:ℝ)^θ) → (M:ℝ) ≤ exp (α*(n:ℝ)^θ) →
    (T:ℝ) ≤ α*(n:ℝ)^θ →
    ∃ X : Fin k → Fin n → Ω,
      Avoid (fun i => walk step (X i) n) {g | len g ≤ T} M := by
  obtain ⟨A,hA,hAB⟩ := hb 0
  have ha : 1 ≤ A.card := Finset.card_pos.mpr ⟨1,(hA _).mpr hl.one.le⟩
  have hB : 1 ≤ (B:ℝ) := by
    have hh := ha.trans hAB
    simp only [zero_add,pow_one] at hh
    exact_mod_cast hh
  obtain ⟨K,R,d,hK,hR,h⟩ := h
  obtain ⟨α,hα,c,hc,hscale⟩ := scale_stretched d hK.le hR hB hθ
  refine ⟨α,hα,?_⟩
  filter_upwards [h,hscale,eventually_ge_atTop 1] with n hn hs hn'
  intro k M T hk hM hT
  obtain ⟨A,hA,hAB⟩ := hb T
  have hp := (hn k M T A (fun x hx => (hA x).mp hx)).trans
    (hs _ _ _ _ hk hM (by exact_mod_cast hAB) hT)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn'
  have hc' : exp (-(c*(n:ℝ)^θ)) < 1 := exp_lt_one_iff.mpr (by
    exact neg_lt_zero.mpr (by positivity))
  rw [show {g | len g ≤ T} = (A : Set G) from Set.ext (fun x => (hA x).symm)]
  exact risk_lt_one (hp.trans_lt hc')

private theorem time_radius {α : ℝ} (hα : 0 < α) (hθ : 0 < θ) (N k : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, (n:ℝ) ≤ L*(m:ℝ)^θ⁻¹ ∧
      1 ≤ n ∧ N ≤ n ∧ (k:ℝ) ≤ exp (α*(n:ℝ)^θ) ∧ ((2*m:ℕ):ℝ) ≤ α*(n:ℝ)^θ := by
  let D := (N:ℝ)^θ + ((k:ℝ)+2)/α
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨L,hL,h⟩ := choose_length hd (show (0:ℝ) < 1 by norm_num) hθ
  refine ⟨L,hL,fun m hm => ?_⟩
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  obtain ⟨n,hn,ht,hr⟩ := h m hm'
  have hh : ((k:ℝ)+2)*m ≤ α*(n:ℝ)^θ := by
    have hu := mul_le_mul_of_nonneg_left ht hα.le
    unfold D at hu
    rw [← mul_assoc,mul_add,mul_div_cancel₀ _ hα.ne',add_mul] at hu
    exact (le_add_of_nonneg_left (by positivity)).trans hu
  refine ⟨n,hr,hn,?_,?_,?_⟩
  · have hD : (N:ℝ)^θ ≤ D := le_add_of_nonneg_right (by positivity)
    have hN := (hD.trans (le_mul_of_one_le_right hd.le hm')).trans ht
    have hf := Real.rpow_le_rpow (by positivity) hN (inv_nonneg.mpr hθ.le)
    rw [Real.rpow_rpow_inv (by positivity) hθ.ne',Real.rpow_rpow_inv (by positivity) hθ.ne'] at hf
    exact Nat.cast_le.mp hf
  · nlinarith [add_one_le_exp (α*(n:ℝ)^θ)]
  · push_cast
    nlinarith

/-- Common non-solution for the whole ball, fixing coefficients, injective
on the ball and controlling the radius of its image. -/
theorem simultaneous (h : PolynomialRisk μ step len θ) (hl : Length len)
    (hs : ∀ x, len (step x) ≤ 1) (hθ : 0 < θ) (hb : Balls len B)
    (I : Type*) [Fintype I] :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∃ X : I → G,
      (∀ i, (len (X i):ℝ) ≤ C*(m:ℝ)^θ⁻¹) ∧
      (∀ g, subst X (Monoid.Coprod.inl g) = g) ∧
      Set.InjOn (subst X) (Ball len m) ∧
      (∀ u ∈ Ball len m, u ≠ 1 → subst X u ≠ 1) ∧
      (∀ u ∈ Ball len m, (len (subst X u):ℝ) ≤ C*(m:ℝ)^(1+θ⁻¹)) := by
  obtain ⟨α,hα,h⟩ := cutoff h hl hθ hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨C,hC,h⟩ := time_radius hα hθ N (Fintype.card I)
  refine ⟨C,hC,fun m hm => ?_⟩
  obtain ⟨n,hr,hn,hn',hk,hM⟩ := h m hm
  obtain ⟨Y,hY⟩ := hN n hn' _ (2*m) (2*m) hk
    (hM.trans (by linarith [add_one_le_exp (α*(n:ℝ)^θ)])) hM
  let e := (Fintype.equivFin I).toEmbedding
  let X := (fun i => walk step (Y i) n) ∘ e
  have hx (i) : len (X i) ≤ n := Marking.walk_length hl hs (Y (e i)) n
  obtain ⟨ha,hi,hu⟩ := Mixed.retraction hl.one hl.inv hl.mul
    (fun _ h => h) (hY.reindex e) hx hn
  refine ⟨X,fun i => (Nat.cast_le.mpr (hx i)).trans hr,ha,hi,?_,?_⟩
  · intro u hm' he h
    exact he (hi hm' ⟨0,Nat.zero_le _,Cost.empty⟩ (by rw [h,map_one]))
  · intro u hm'
    refine (Nat.cast_le.mpr (hu u hm')).trans ?_
    have hp : (0:ℝ) < m := by exact_mod_cast hm
    rw [Nat.cast_mul,Real.rpow_add hp,Real.rpow_one,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left hr hp.le

/-- The literal total length of a mixed spelling before any cancellations. -/
def total (len : G → ℕ) (z : G) : List (Letter G I) → ℕ
 | [] => len z
 | (g,_,_)::w => len g + (total len z w + 1)

theorem spelling_cost (z : G) (w : List (Letter G I)) :
    Cost len (total len z w) (spell z w) := by
  induction w with
  | nil => simpa [spell,total] using (Cost.left z (Cost.empty (I:=I) (len:=len)))
  | cons a w ih =>
    obtain ⟨g,i,b⟩ := a
    rw [spell,mul_assoc]
    exact .left g (.letter i b ih)

private theorem separate [Fintype I] (h : Marking.Supply μ step θ)
    (hθ : 0 < θ) (A : Finset G) (M : ℕ) : ∃ X : I → G, Avoid X A M := by
  obtain ⟨α,hα,c,hc,h⟩ := h A
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,ht,hn'⟩ := (h.and
    ((ht.eventually (eventually_ge_atTop (((Fintype.card I:ℝ)+M)/α))).and
      (eventually_ge_atTop 1))).exists
  have hs : (Fintype.card I:ℝ)+M ≤ α*(n:ℝ)^θ := by
    rw [mul_comm]; exact (div_le_iff₀ hα).mp ht
  have h' := add_one_le_exp (α*(n:ℝ)^θ)
  have he := hn (Fintype.card I) M (by linarith) (by linarith)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn'
  have hc' : exp (-(c*(n:ℝ)^θ)) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  obtain ⟨ω,hω⟩ := risk_lt_one (he.trans_lt hc')
  exact ⟨_,hω.reindex (Fintype.equivFin I).toEmbedding⟩

theorem spelling_nonconstant [Fintype I] (h : PolynomialRisk μ step len θ) (hθ : 0 < θ)
    (z : G) (w : List (Letter G I)) (hw : w ≠ []) (hr : w.IsChain Linked) :
    ¬ Const (spell z w) := by
  rintro ⟨g,hg⟩
  let A := insert (z*g⁻¹) (w.map Prod.fst).toFinset
  obtain ⟨X,hX⟩ := separate (I:=I) (Marking.supply_of_polynomial h hθ) hθ A w.length
  have he : read X z w = g := by rw [← subst_spell,hg,subst_inl]
  refine hX w (z*g⁻¹) hw le_rfl hr ?_ (by simp [A]) ?_
  · intro a ha
    exact mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩))
  · unfold read at he ⊢
    rw [← mul_assoc,he,mul_inv_cancel]

/-- Corollary 3 directly in signed variable and coefficient notation. -/
theorem atom_spelling (h : PolynomialRisk μ step len θ) (hl : Length len)
    (hs : ∀ x, len (step x) ≤ 1) (hθ : 0 < θ) :
    ∃ (C c : ℝ) (d : ℕ), 0 < C ∧ 0 < c ∧
    ∀ {I : Type*} [Fintype I] [DecidableEq I] (m n : ℕ) (z : G) (w : List (Letter G I)),
      w ≠ [] → w.IsChain Linked → total len z w ≤ m → ∀ t : G,
      ((μ.iid (Fin n)).iid I).pr (fun ω => read (fun i => walk step (ω i) n) z w = t) ≤
        C * (2+(m:ℝ))^d * exp (-(c*(n:ℝ)^θ)) := by
  obtain ⟨C,c,d,hC,hc,H⟩ := atom_of_polynomial_risk h hl hs hθ
  refine ⟨C,c,d,hC,hc,?_⟩
  intro I _ _ m n z w hw hr ht t
  simpa only [subst_spell] using H m n (spell z w) ⟨_,ht,spelling_cost z w⟩
    (spelling_nonconstant h hθ z w hw hr) t

end GroupBetti.MW.WordAtoms
