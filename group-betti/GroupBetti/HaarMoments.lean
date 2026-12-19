-- group-betti/GroupBetti/HaarMoments.lean
import GroupBetti.Statement.FreeHaar
import GroupBetti.FreeFactors
import GroupBetti.MovingLower
import GroupBetti.HaarEmbed
import GroupBetti.HaarReturns
import GroupBetti.VApprox
import GroupBetti.VSupport

/-! # From separation of mixed words to joint moments with L(G)

We follow every Fourier coordinate through substitution. Prepending a
group letter permutes the coordinates. For a general coefficient, truncate
just that coefficient and use a uniform bound for the vector on its right.
No operator norm estimate on the Fourier truncations is needed.
-/
noncomputable section
namespace GroupBetti.MW.VN
open Filter Monoid.Coprod Mixed
open scoped Topology Classical lp
variable {G H I : Type*} [Group G] [Group H]

private theorem column_bound (w : List (Token G I)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : I → G, ‖vec (wordOp id X w)‖ ≤ C := by
  induction w with
  | nil => exact ⟨‖e (1:G)‖,norm_nonneg _,fun X => by simp [vec,wordOp]⟩
  | cons t w ih =>
    obtain ⟨C,hC,h⟩ := ih
    rcases t with a|⟨i,b⟩
    · refine ⟨‖a.val‖*C,by positivity,fun X => ?_⟩
      change ‖a.val (vec (wordOp id X w))‖ ≤ _
      exact (a.val.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h X) (norm_nonneg _))
    · refine ⟨C,hC,fun X => ?_⟩
      cases b <;> simpa only [wordOp,List.map_cons,List.prod_cons,letterOp,Bool.false_eq_true,
        ↓reduceIte,lhs_star,vec,mul_apply_eq_comp,lhs_isometry] using h X

private theorem close_column {a b : Op G} (ha : InLG a) (hb : InLG b)
    (v : V G) (x : G) :
    dist (a v x) (b v x) ≤ ‖v‖ * ‖vec (a-b)‖ := by
  rw [dist_eq_norm]
  change ‖(a-b) v x‖ ≤ _
  rw [op_coefficient, mul_comm, ← adj_column_norm x (ha.sub hb)]
  exact norm_inner_le_norm _ _

private theorem trunc_apply (a : Op G) (F : Finset G) (v : V G) (x : G) :
    trunc a F v x = ∑ g ∈ F, vec a g * v (g⁻¹*x) := by
  simp only [trunc,_root_.sum_apply,_root_.smul_apply,lp.coeFn_sum,lp.coeFn_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,lhs_apply]

private theorem lifted_trunc_apply (i : G →* H) (hi : Function.Injective i)
    (a : Op G) (F : Finset G) (v : V H) (x : H) :
    liftOp i hi (trunc a F) v x = ∑ g ∈ F, vec a g * v ((i g)⁻¹*x) := by
  simp only [liftOp_trunc,_root_.sum_apply,_root_.smul_apply,lp.coeFn_sum,lp.coeFn_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,lhs_apply]

/-- Pointwise convergence at moving coordinates is preserved by multiplying
on the left by an arbitrary coefficient of the group von Neumann algebra. -/
private theorem multiply_column (i : G →* H) (hi : Function.Injective i) (σ : ℕ → H →* G)
    (hs : ∀ n g, σ n (i g) = g) (a : Op G) (ha : InLG a)
    (v : ℕ → V G) (w : V H) {C : ℝ} (hC : 0 ≤ C) (hv : ∀ n, ‖v n‖ ≤ C)
    (h : ∀ x : H, Tendsto (fun n => v n (σ n x)) atTop (𝓝 (w x))) (x : H) :
    Tendsto (fun n => a (v n) (σ n x)) atTop (𝓝 (liftOp i hi a w x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let D := C + ‖w‖
  have hd : 0 ≤ D := by unfold D; positivity
  obtain ⟨F,_,hF⟩ := trunc_close a 1 (ε := ε/3 / (D+1)) (by positivity)
  have he : D * ‖vec (trunc a F - a)‖ < ε/3 :=
    close_term hd (by positivity) hF
  have hf : Tendsto (fun n => trunc a F (v n) (σ n x)) atTop
      (𝓝 (liftOp i hi (trunc a F) w x)) := by
    simp only [trunc_apply,lifted_trunc_apply]
    apply tendsto_finsetSum
    intro g _
    simpa only [map_mul,map_inv,hs] using
      (h ((i g)⁻¹*x)).const_mul (vec a g)
  filter_upwards [Metric.tendsto_nhds.mp hf (ε/3) (by positivity)] with n hn
  have h₁ : dist (a (v n) (σ n x)) (trunc a F (v n) (σ n x)) < ε/3 := by
    rw [dist_comm]
    refine (close_column (in_trunc _ _) ha _ _).trans_lt ?_
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((hv n).trans (le_add_of_nonneg_right (norm_nonneg w))) (norm_nonneg _)) he
  have h₂ : dist (liftOp i hi (trunc a F) w x) (liftOp i hi a w x) < ε/3 := by
    refine (close_column (liftOp_inLG i hi (in_trunc _ _)) (liftOp_inLG i hi ha) _ _).trans_lt ?_
    rw [← liftOp_sub, liftOp_norm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC) (norm_nonneg _)) he
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add h₁ hn) h₂).trans_eq (by ring))

private theorem copy_lift (i : G →* H) (hi : Function.Injective i) :
    GroupCopy i (liftHom i hi) := by
  refine ⟨liftHom_injective i hi, liftOp_lhs i hi, fun a =>
    ⟨(mem_groupVN_iff _).mpr ⟨?_,liftOp_support i hi a.val⟩,liftOp_vec i hi a.val⟩, ?_⟩
  · exact liftOp_inLG i hi (standard_groupVN ⊤ _ a.property)
  intro b hb
  obtain ⟨a, ha, he⟩ := liftHom_onto i hi b hb
  exact ⟨⟨a, ha⟩, he⟩

private theorem free_power (G : Type*) [Group G] (i : I) (m : ℤ) (hm : m ≠ 0) :
    vec (lhs ((inr (FreeGroup.of i) : FP G I) ^ m)) 1 = 0 := by
  rw [vec_lhs,e_apply,ite_eq_right]
  intro he
  rw [← map_zpow,← map_one (inr : FreeGroup I →* FP G I)] at he
  have hh := inr_injective he
  have h := congrArg (FreeGroup.lift fun _ : I => Multiplicative.ofAdd (1:ℤ)) hh
  rw [map_one,map_zpow,FreeGroup.lift_apply_of] at h
  have h' := congrArg Multiplicative.toAdd h
  rw [toAdd_zpow] at h'
  change (0:ℤ) = m • (1:ℤ) at h'
  exact hm (by simpa using h'.symm)

variable {X : ℕ → I → G}

/-- We obtain every Fourier coordinate before specializing to the trace.
The left index is evaluated at the same substitution as the word. -/
theorem coordinate_limit (hX : Mixed.Separates X) (w : List (Token G I)) (x : FP G I) :
    Tendsto (fun n => vec (wordOp id (X n) w) (subst (X n) x)) atTop
      (𝓝 (vec (wordOp (liftOp inl inl_injective) (fun i => inr (FreeGroup.of i)) w) x)) := by
  induction w generalizing x with
  | nil =>
    apply tendsto_const_nhds.congr'
    filter_upwards [hX.pair x 1] with n hn
    have he : subst (X n) x = 1 ↔ x = 1 := by
      simpa only [map_one] using (show subst (X n) x = subst (X n) 1 ↔ x = 1 from
        ⟨hn,congrArg (subst (X n))⟩)
    simp only [wordOp,List.map_nil,List.prod_nil,vec,one_apply_eq_self,e_apply,he]
  | cons t w ih =>
    rcases t with a|⟨i,b⟩
    · obtain ⟨C,hC,h⟩ := column_bound w
      exact multiply_column inl inl_injective (fun n => subst (X n))
        (fun n g => subst_inl (X n) g) a.val (standard_groupVN ⊤ _ a.property)
        (fun n => vec (wordOp id (X n) w))
        (vec (wordOp (liftOp inl inl_injective) (fun i => inr (FreeGroup.of i)) w))
        hC (fun n => h (X n)) ih x
    · have h := ih ((symb G i b)⁻¹ * x)
      cases b <;> simpa only [map_mul,map_inv,subst_symb,wordOp,List.map_cons,List.prod_cons,
        letterOp,vec,mul_apply_eq_comp,Bool.false_eq_true,↓reduceIte,lhs_star,lhs_apply,
        symb,subst,Monoid.Coprod.lift_apply_inr,FreeGroup.lift_apply_of] using h

private theorem word_inLG (j : Op G → Op H) (hj : ∀ a : Coeff G, InLG (j a.val))
    (Y : I → H) (w : List (Token G I)) : InLG (wordOp j Y w) := by
  induction w with
  | nil =>
    simp only [wordOp, List.map_nil, List.prod_nil]
    rw [← lhs_one]
    exact lhs_inLG _
  | cons t w ih =>
    rw [wordOp, List.map_cons, List.prod_cons]
    refine InLG.mul ?_ ih
    rcases t with a | ⟨i, b⟩
    · exact hj a
    · cases b
      · exact (lhs_inLG (Y i)).star
      · exact lhs_inLG _

/-- All matrix entries converge when both indices follow the substitution,
including for finite linear combinations with arbitrary L(G) coefficients. -/
theorem matrix_limit (hX : Mixed.Separates X) (P : PolynomialWords G I) (x y : FP G I) :
    Tendsto (fun n => polyOp id (X n) P (e (subst (X n) y)) (subst (X n) x)) atTop
      (𝓝 (polyOp (liftOp inl inl_injective) (fun i => inr (FreeGroup.of i)) P (e y) x)) := by
  induction P with
  | nil =>
    simp only [polyOp, List.map_nil, List.sum_nil, _root_.zero_apply, lp.coeFn_zero,
      Pi.zero_apply]
    exact tendsto_const_nhds
  | cons t P ih =>
    have hw (n : ℕ) := word_inLG id (fun a : Coeff G => standard_groupVN ⊤ _ a.property)
      (X n) t.2
    have hu := word_inLG (liftOp (inl : G →* FP G I) inl_injective)
      (fun a : Coeff G => liftOp_inLG _ _ (standard_groupVN ⊤ _ a.property))
      (fun i => inr (FreeGroup.of i)) t.2
    have ht := coordinate_limit hX t.2 (x * y⁻¹)
    simp only [map_mul, map_inv] at ht
    simp only [polyOp, List.map_cons, List.sum_cons, _root_.add_apply, _root_.smul_apply,
      lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      fun n => hw n (subst (X n) y) (subst (X n) x), hu y x]
    exact (ht.const_mul t.1).add ih

/-- A separating sequence has the full joint *-moments of the free generators
with coefficients in the copy of L(G) inside L(G ∗ F(I)). -/
theorem free_moments (hX : Mixed.Separates X) : FreeMoments X := by
  refine ⟨liftHom inl inl_injective,copy_lift _ _,
    ⟨liftHom inr inr_injective, copy_lift _ _⟩, free_factors G (FreeGroup I),
    free_power G, fun P => ?_⟩
  constructor
  · have h := matrix_limit hX P 1 1
    simp only [map_one] at h
    exact h
  · exact moving_lower (fun n => subst (X n)) hX.inj _ _ (matrix_limit hX P)

/-- Two returning conjugates give a single sequence witnessing all joint moments. -/
theorem haar_of_returns [Countable G] {N : VonNeumannAlgebra (V G)}
    {h : G} (hh : h ≠ 1) {u : ℕ → G} (hu : Fourier.Alternates u)
    (hm : ∀ᶠ n in atTop, lhs (Fourier.conj (u n) h) ∈ N) : HasFreeHaarLimit N := by
  obtain ⟨v,hv,hs⟩ := hu.free_sequence hh (S := {g | lhs g ∈ N}) hm
    (fun a ha b hb => by
      change lhs (a*b) ∈ N
      rw [← lhs_mul]
      exact N.mul_mem ha hb)
  exact ⟨v,hv,free_moments hs.mixed⟩

end GroupBetti.MW.VN
