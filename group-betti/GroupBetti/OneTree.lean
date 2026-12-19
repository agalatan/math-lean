-- group-betti/GroupBetti/OneTree.lean
import GroupBetti.HeatTransferExponential

/-! # Two disjoint forward translates force exponential growth
We use the composite letters ts and st. Their spellings have the same
length even when the generating alphabet omits the identity. -/
namespace GroupBetti.MW.Ends
open Finset HeatTransfer Real
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G] {S : Finset G}

private theorem spelling (hg : Subgroup.closure (S : Set G) = ⊤) (x : G) :
    ∃ n : ℕ, x ∈ (S ∪ S⁻¹)^n ∧ x⁻¹ ∈ (S ∪ S⁻¹)^n := by
  have hx : x ∈ Subgroup.closure (S : Set G) := hg.symm ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem g h =>
    refine ⟨1,by rw [pow_one]; exact mem_union_left _ h,?_⟩
    rw [pow_one]
    exact mem_union_right _ (mem_inv.mpr ⟨g,h,rfl⟩)
  | one => exact ⟨0,by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n,hx,hx'⟩ := hx
    obtain ⟨m,hy,hy'⟩ := hy
    refine ⟨n+m,?_,?_⟩
    · rw [pow_add]
      exact mem_mul.mpr ⟨_,hx,_,hy,rfl⟩
    · rw [mul_inv_rev,add_comm,pow_add]
      exact mem_mul.mpr ⟨_,hy',_,hx',rfl⟩
  | inv x _ hx =>
    obtain ⟨n,hx,hx'⟩ := hx
    exact ⟨n,hx',by rwa [inv_inv]⟩

private theorem levels {A : Set G} {a s t : G} (ha : a ∈ A)
    (hs : ∀ x ∈ A, x*s ∈ A) (ht : ∀ x ∈ A, x*t ∈ A)
    (hd : ∀ x ∈ A, ∀ y ∈ A, x*s ≠ y*t)
    {m : ℕ} (h1 : t*s ∈ S^m) (h2 : s*t ∈ S^m) (j : ℕ) :
    ∃ U : Finset G, U ⊆ S^(j*m) ∧ (∀ x ∈ U, a*x ∈ A) ∧ U.card = 2^j := by
  induction j with
  | zero => exact ⟨{1},by simp,by simpa using ha,by simp⟩
  | succ j ih =>
    obtain ⟨U,hU,hA,hcard⟩ := ih
    let V := U.image (fun g => g * (t*s))
    let W := U.image (fun g => g * (s*t))
    have hdis : Disjoint V W := by
      apply disjoint_left.mpr
      intro x hv hw
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      obtain ⟨z,hz,he⟩ := mem_image.mp hw
      apply hd _ (ht _ (hA y hy)) _ (hs _ (hA z hz))
      simpa only [mul_assoc] using congrArg (fun x => a*x) he.symm
    refine ⟨V ∪ W,?_,?_,?_⟩
    · intro x hx
      rw [Nat.succ_mul,pow_add]
      rcases mem_union.mp hx with hx|hx
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact mem_mul.mpr ⟨_,hU hy,_,h1,rfl⟩
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact mem_mul.mpr ⟨_,hU hy,_,h2,rfl⟩
    · intro x hx
      rcases mem_union.mp hx with hx|hx
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        simpa only [mul_assoc] using hs _ (ht _ (hA y hy))
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        simpa only [mul_assoc] using ht _ (hs _ (hA y hy))
    · rw [card_union_of_disjoint hdis]
      unfold V W
      rw [card_image_of_injective _ (fun _ _ h => mul_right_cancel h),
        card_image_of_injective _ (fun _ _ h => mul_right_cancel h),hcard,pow_succ,mul_two]

private theorem comparison {m : ℕ} (hm : 0 < m) (hn : S.Nonempty)
    (h : ∀ j : ℕ, 2^j ≤ (S^(j*m)).card) (R : ℕ) :
    exp (-(log 2)) * exp (log 2 / m * R) ≤ ((S^R).card:ℝ) := by
  let j := ⌊(R:ℝ)/m⌋₊
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hj : j*m ≤ R := by
    have hr : (j:ℝ) * m ≤ R :=
      (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
    exact_mod_cast hr
  have hr : (R:ℝ) / m < (j:ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨u,hu⟩ := hn
  have he : (S^(j*m)).card ≤ (S^R).card := by
    refine card_le_card_of_injOn (fun x => x * u^(R-j*m)) ?_ (fun _ _ _ _ h => mul_right_cancel h)
    intro x hx
    have hh : x * u^(R-j*m) ∈ S^(j*m)*S^(R-j*m) :=
      mem_mul.mpr ⟨x,hx,_,pow_mem_pow hu,rfl⟩
    rwa [← pow_add,Nat.add_sub_of_le hj] at hh
  refine le_trans (b := (2:ℝ)^j) ?_ (by exact_mod_cast (h j).trans he)
  rw [← exp_add, ← exp_log (by norm_num : (0:ℝ) < 2), ← exp_nat_mul,
    log_exp,exp_le_exp,div_mul_eq_mul_div,mul_div_assoc]
  have hlog : 0 < log 2 := log_pos (by norm_num)
  linarith [mul_le_mul_of_nonneg_left hr.le hlog.le]

theorem exponential (hg : Subgroup.closure (S : Set G) = ⊤)
    {A : Set G} (hne : A.Nonempty) (s t : G)
    (hs : ∀ x ∈ A, x*s ∈ A) (ht : ∀ x ∈ A, x*t ∈ A)
    (hd : ∀ x ∈ A, ∀ y ∈ A, x*s ≠ y*t) : ExpGrowth S := by
  obtain ⟨a,ha⟩ := hne
  obtain ⟨m,hm,_⟩ := spelling hg s
  obtain ⟨n,hn,_⟩ := spelling hg t
  let U := S ∪ S⁻¹
  have h1 : t*s ∈ U^(m+n) := by
    rw [add_comm,pow_add]
    exact mem_mul.mpr ⟨_,hn,_,hm,rfl⟩
  have h2 : s*t ∈ U^(m+n) := by
    rw [pow_add]
    exact mem_mul.mpr ⟨_,hm,_,hn,rfl⟩
  have hpos : 0 < m+n := by
    by_contra! h
    rw [show m = 0 by omega] at hm
    rw [show n = 0 by omega] at hn
    simp only [pow_zero,mem_one] at hm hn
    exact hd a ha a ha (by rw [hm,hn])
  have hu : U.Nonempty := by
    have hh := h1
    rw [← Nat.succ_pred_eq_of_pos hpos,pow_succ] at hh
    obtain ⟨_,_,u,hu,_⟩ := mem_mul.mp hh
    exact ⟨u,hu⟩
  have hvol (j : ℕ) : 2^j ≤ (U^(j*(m+n))).card := by
    obtain ⟨V,hV,_,he⟩ := levels ha hs ht hd h1 h2 j
    rw [← he]
    exact card_le_card hV
  exact ⟨_,_,exp_pos _,div_pos (log_pos (by norm_num)) (Nat.cast_pos.mpr hpos),
    comparison hpos hu hvol⟩

theorem tree (hg : Subgroup.closure (S : Set G) = ⊤)
    {A : Set G} (hne : A.Nonempty) (s t : G)
    (hs : ∀ x ∈ A, x*s ∈ A) (ht : ∀ x ∈ A, x*t ∈ A)
    (hd : ∀ x ∈ A, ∀ y ∈ A, x*s ≠ y*t) : FastGrowth S :=
  (exponential hg hne s t hs ht hd).fast

end GroupBetti.MW.Ends
