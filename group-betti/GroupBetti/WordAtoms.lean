-- group-betti/GroupBetti/WordAtoms.lean
import GroupBetti.GirthRates

/-! # Corollary 3. Uniform control of all point masses
Only the indices used by the word enter the bound. The assertion is
about actual elements of the free product, with arbitrary finite index type.
-/
noncomputable section
namespace GroupBetti.MW.WordAtoms
open Finset Filter Real Mixed Overlap
open scoped Classical
variable {G Ω I J : Type*} [Group G] [Fintype Ω] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {μ : Law Ω} {step : Ω → G}
    {len : G → ℕ} {n m k : ℕ} {θ : ℝ}

/-- The restriction to any nonempty selected set of coordinates is iid. -/
theorem marginal [Nonempty J] (μ : Law Ω) (e : J → I) (he : Function.Injective e)
    (A : (J → Ω) → Prop) :
    (μ.iid I).pr (fun x => A (x ∘ e)) = (μ.iid J).pr A := by
  let g := Function.invFun e
  have hge : ∀ j, g (e j) = j := Function.leftInverse_invFun he
  let U := univ.image e
  have hU (j) : e j ∈ U := mem_image_of_mem e (mem_univ _)
  have single (y : J → Ω) :
      ∑ x : I → Ω with x ∘ e = y, (μ.iid I).w x = (μ.iid J).w y := by
    let f (i : I) (a : Ω) := if i ∈ U then (if a = y (g i) then μ.w a else 0) else μ.w a
    have hf (x : I → Ω) :
        (if x ∘ e = y then (μ.iid I).w x else 0) = ∏ i, f i (x i) := by
      split
      · rename_i h
        change (∏ i, μ.w (x i)) = _
        refine prod_congr rfl ?_
        intro i _
        by_cases hi : i ∈ U
        · obtain ⟨j,_,rfl⟩ := mem_image.mp hi
          have hj : x (e j) = y j := congrFun h j
          simp [f,hU,hge,hj]
        · simp [f,hi]
      · rename_i h
        obtain ⟨j,hj⟩ := Function.ne_iff.mp h
        change x (e j) ≠ y j at hj
        symm
        exact prod_eq_zero (mem_univ (e j)) (by simp [f,hU,hge,hj])
    have hi (i : I) : (∑ a, f i a) = if i ∈ U then μ.w (y (g i)) else 1 := by
      by_cases h : i ∈ U
      · simp [h,f]
      · simp [h,f,μ.total]
    rw [sum_filter]
    simp_rw [hf]
    rw [← Fintype.prod_sum (κ := fun _ : I => Ω) f]
    simp_rw [hi]
    rw [← prod_filter,show univ.filter (fun i => i ∈ U) = U by ext; simp]
    unfold U
    rw [prod_image he.injOn]
    simp [hge,Law.iid]
  unfold Law.pr
  rw [← sum_fiberwise univ (fun x : I → Ω => x ∘ e)]
  refine sum_congr rfl ?_
  intro y _
  by_cases hy : A y
  · rw [ite_eq_left hy,← single y]
    refine sum_congr rfl ?_
    intro x hx
    exact ite_eq_left (by change A (x ∘ e); rwa [(mem_filter.mp hx).2])
  · rw [ite_eq_right hy]
    refine sum_eq_zero ?_
    intro x hx
    exact ite_eq_right (by change ¬ A (x ∘ e); rwa [(mem_filter.mp hx).2])


omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem linked_map {w : List (Letter G I)} (hr : w.IsChain Linked)
    (g : I → J) (e : J → I) (h : ∀ a ∈ w, e (g a.2.1) = a.2.1) :
    (w.map (fun a => (a.1,g a.2.1,a.2.2))).IsChain Linked := by
  induction w with
  | nil => simp
  | cons a w ih =>
    cases w with
    | nil => simp
    | cons b w =>
      obtain ⟨hab,hw⟩ := List.isChain_cons_cons.mp hr
      refine .cons_cons ?_ (ih hw (fun i hi => h i (List.mem_cons_of_mem _ hi)))
      exact hab.imp_right fun h' => h'.imp_left fun hn he =>
        hn ((h a (by simp)).symm.trans ((congrArg e he).trans (h b (by simp))))

omit [Fintype I] [DecidableEq I] in
private theorem trim (w : List (Letter G I)) (z : G) (hne : w ≠ [])
    (hr : w.IsChain Linked) :
    ∃ (k : ℕ) (_ : Nonempty (Fin k)) (e : Fin k → I),
      k ≤ w.length ∧ Function.Injective e ∧
      ∀ (A : Set G) (D : ℕ) (X : I → G), (∀ t ∈ w, t.1 ∈ A) → z ∈ A →
        w.length ≤ D → Avoid (X ∘ e) A D → read X z w ≠ 1 := by
  let U := (w.map (fun a => a.2.1)).toFinset
  have hu (a) (ha : a ∈ w) : a.2.1 ∈ U :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
  let e (i : Fin U.card) : I := (U.equivFin.symm i).val
  have he : Function.Injective e := Subtype.val_injective.comp U.equivFin.symm.injective
  have hi : Nonempty (Fin U.card) := ⟨U.equivFin ⟨_,hu _ (List.head_mem hne)⟩⟩
  let g := Function.invFun e
  have hg (a) (ha : a ∈ w) : e (g a.2.1) = a.2.1 :=
    Function.invFun_eq ⟨U.equivFin ⟨_,hu a ha⟩,by simp [e]⟩
  have hk : U.card ≤ w.length := by simpa using List.toFinset_card_le (w.map (fun a => a.2.1))
  refine ⟨_,hi,e,hk,he,?_⟩
  intro A D X hw hz hd ha
  have ht := ha _ z (by simpa) (by simpa) (linked_map hr g e hg) (by
    intro x hx
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp hx
    exact hw a ha') hz
  unfold read at *
  rw [List.map_map,List.map_congr_left (g := part X) (by
    intro a ha'
    simp [part,signed,hg a ha'])] at ht
  exact ht

private theorem event (μ : Law Ω) (step : Ω → G) (hl : Length len)
    (w : List (Letter G I)) (z t : G) (hne : w ≠ []) (hr : w.IsChain Linked)
    (hw : w.length ≤ m) (hz : len z ≤ m) (hc : ∀ a ∈ w, len a.1 ≤ m)
    (ht : len t ≤ m*n) :
    ∃ (k : ℕ) (A : Finset G), k ≤ m ∧ A.card ≤ m+2 ∧
      (∀ a ∈ A, len a ≤ m*(n+1)) ∧
      ((μ.iid (Fin n)).iid I).pr (fun ω => read (fun i => walk step (ω i) n) z w = t) ≤
        walkRisk μ step n (Fin k) A m := by
  let T := (w.map Prod.fst).toFinset
  let A := insert (1:G) (insert (z*t⁻¹) T)
  obtain ⟨k,hk,e,hk',he,hh⟩ := trim w (z*t⁻¹) hne hr
  refine ⟨k,A,hk'.trans hw,?_,?_,?_⟩
  · have hT : T.card ≤ w.length := by simpa using List.toFinset_card_le (w.map Prod.fst)
    exact (card_insert_le _ _).trans
      ((Nat.add_le_add_right (card_insert_le _ _) 1).trans (by omega))
  · intro a ha
    rw [Nat.mul_succ]
    simp only [A,T,mem_insert,List.mem_toFinset,List.mem_map] at ha
    rcases ha with rfl|rfl|⟨a,ha,rfl⟩
    · simp [hl.one]
    · have h := hl.mul z t⁻¹
      rw [hl.inv] at h
      omega
    · exact (hc a ha).trans (Nat.le_add_left _ _)
  · unfold walkRisk risk
    rw [← marginal _ e he]
    apply Law.mono
    intro ω hω hav
    refine hh A m (fun i => walk step (ω i) n) ?_ (by simp [A]) hw hav ?_
    · intro a ha
      exact mem_insert_of_mem (mem_insert_of_mem
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)))
    · unfold read at hω ⊢
      rw [← mul_assoc,hω,mul_inv_cancel]

def Const (u : FP G I) := ∃ g : G, u = Monoid.Coprod.inl g

private theorem reduction (μ : Law Ω) (hl : Length len) (hs : ∀ x, len (step x) ≤ 1)
    (hn : 1 ≤ n) {u : FP G I} (hu : u ∈ Ball len m) (hvar : ¬Const u) (t : G) :
    let p := ((μ.iid (Fin n)).iid I).pr (fun ω => subst (fun i => walk step (ω i) n) u = t)
    p = 0 ∨ ∃ (k : ℕ) (A : Finset G), k ≤ m ∧ A.card ≤ m+2 ∧
      (∀ a ∈ A, len a ≤ m*(n+1)) ∧ p ≤ walkRisk μ step n (Fin k) A m := by
  dsimp only
  by_cases h : ∃ ω : I → Fin n → Ω, subst (fun i => walk step (ω i) n) u = t
  · obtain ⟨ω,hω⟩ := h
    obtain ⟨r,hr,hc⟩ := hu
    have ht : len t ≤ m*n := hω ▸ (hc.len_subst hl.one hl.inv hl.mul
        (fun i => Marking.walk_length hl hs (ω i) n) hn).trans (Nat.mul_le_mul_right _ hr)
    obtain ⟨w,z,hw,e,hw',hz,hcoeff⟩ := hc.normal hl.one hl.mul
    have he : w ≠ [] := by rintro rfl; exact hvar ⟨z,e.symm⟩
    right
    rw [← e]
    simp_rw [subst_spell]
    exact event μ step hl w z t he hw (hw'.trans hr) (hz.trans hr)
      (fun a ha => (hcoeff a ha).trans hr) ht
  · left
    push Not at h
    simp [Law.pr,h]

private theorem pr_le_one (μ : Law Ω) (A : Ω → Prop) : μ.pr A ≤ 1 := by
  rw [← μ.total]
  exact sum_le_sum (fun x _ => by split; exact le_rfl; apply μ.pos)

/-- Uniformly in the target, the word, the number and names of unused
variables, and the walk time (including time zero). -/
theorem atom_of_polynomial_risk (h : PolynomialRisk μ step len θ) (hl : Length len)
    (hs : ∀ x, len (step x) ≤ 1) (hθ : 0 < θ) :
    ∃ (C c : ℝ) (d : ℕ), 0 < C ∧ 0 < c ∧
    ∀ {I : Type*} [Fintype I] [DecidableEq I] (m n : ℕ) (u : FP G I),
      u ∈ Ball len m → ¬Const u → ∀ t : G,
      ((μ.iid (Fin n)).iid I).pr (fun ω => subst (fun i => walk step (ω i) n) u = t) ≤
        C * (2+(m:ℝ))^d * exp (-(c*(n:ℝ)^θ)) := by
  obtain ⟨K,R,d,hK,hR,h⟩ := h
  let c := R/2
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (h.and ((eventually_ge_atTop (1:ℕ)).and (absorb_stretched d
      (by positivity : 0 ≤ K*4^d) hθ (half_lt_self hR))))
  let C := exp (c*(N:ℝ)^θ)
  have hc1 : 1 ≤ C := one_le_exp (by positivity)
  have hc0 : 0 < C := exp_pos _
  refine ⟨C,c,d,hc0,hc,?_⟩
  intro I _ _ m n u hu hv t
  by_cases hn : N ≤ n
  · obtain ⟨hr,hn1,habs⟩ := hN n hn
    rcases reduction μ hl hs hn1 hu hv t with he|⟨k,A,hk,hA,hT,ha⟩
    · rw [he]; positivity
    refine ha.trans ((hr _ _ _ _ hT).trans ?_)
    have hp : ((2+n+k+m+A.card+m*(n+1):ℕ):ℝ) ≤ 4*((n:ℝ)+1)*(2+(m:ℝ)) := by
      exact_mod_cast (show 2+n+k+m+A.card+m*(n+1) ≤ 4*(n+1)*(2+m) by nlinarith)
    calc
      _ ≤ K * (4*((n:ℝ)+1)*(2+m))^d * exp (-(R*(n:ℝ)^θ)) := by gcongr
      _ = (2+(m:ℝ))^d * (K * 4^d * ((n:ℝ)+1)^d * exp (-(R*(n:ℝ)^θ))) := by
        rw [mul_pow,mul_pow]; ring
      _ ≤ (2+(m:ℝ))^d * exp (-(c*(n:ℝ)^θ)) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hc1)
        (exp_pos _).le
  · refine (pr_le_one _ _).trans ?_
    have ht := Real.rpow_le_rpow (by positivity : 0 ≤ (n:ℝ))
      (Nat.cast_le.mpr (le_of_not_ge hn)) hθ.le
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul]
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hc.le)).trans
      (le_mul_of_one_le_right hc0.le (one_le_pow₀ (by linarith)))

end GroupBetti.MW.WordAtoms
