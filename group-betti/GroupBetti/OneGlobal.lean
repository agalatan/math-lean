-- group-betti/GroupBetti/OneGlobal.lean
import GroupBetti.PaperLaw
import GroupBetti.OneConverse

/-! # The virtually cyclic exception for ordinary laws on arbitrary groups -/
noncomputable section
namespace MW
open Filter Finset HeatTransfer
open scoped ENNReal Classical Topology
variable {G : Type*} [Group G]

private theorem normal_power (N : Subgroup G) [N.Normal] [IsCyclic N]
    (x h : G) (hh : h ∈ N) : ∃ n : ℤ, x*h*x⁻¹ = h^n := by
  obtain ⟨t,ht⟩ := IsCyclic.exists_generator (α := N)
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp (ht ⟨h,hh⟩)
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp
    (ht ⟨x*t.val*x⁻¹,Subgroup.Normal.conj_mem t.val t.property x⟩)
  have he : t.val ^ m = h := congrArg Subtype.val hm
  have he' : t.val ^ n = x*t.val*x⁻¹ := congrArg Subtype.val hn
  refine ⟨n,?_⟩
  rw [← he,←zpow_mul,mul_comm,zpow_mul,he']
  exact map_zpow (MulAut.conj x) t.val m

private theorem finite_moves (hc : ∀ K : Subgroup G, Group.FG K → Group.IsVirtuallyCyclic K)
    (T : Finset G) (x : G) :
    let H := Subgroup.closure (T : Set G)
    ∃ B : Set G, B.Finite ∧ ∀ h : H, ∃ s ∈ B, ∃ y : H, s*h.val = y.val*x := by
  intro H
  let K := Subgroup.closure ((insert x T : Finset G) : Set G)
  have hfg : Group.FG K := (Group.fg_iff_subgroup_fg _).mpr
    ((Subgroup.fg_iff _).mpr ⟨_,rfl,(insert x T).finite_toSet⟩)
  have hvc := hc K hfg
  have hle : H ≤ K := Subgroup.closure_mono (fun _ h => mem_insert_of_mem h)
  let i := Subgroup.inclusion hle
  let X : K := ⟨x,Subgroup.subset_closure (mem_insert_self _ _)⟩
  obtain ⟨N,_,_,_⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal K
  let J := N.comap i
  let s (q : H ⧸ J) := x * (q.out.val)⁻¹
  refine ⟨Set.range s,Set.finite_range _,fun h => ?_⟩
  let q : H ⧸ J := h
  have hj : q.out⁻¹ * h ∈ J := QuotientGroup.eq.mp (Quotient.out_eq q)
  obtain ⟨n,hn⟩ := normal_power N X (i (q.out⁻¹*h)) hj
  refine ⟨s q,Set.mem_range_self _,(q.out⁻¹*h)^n,?_⟩
  have he : x * (q.out.val⁻¹ * h.val) * x⁻¹ = ((q.out⁻¹*h)^n).val := congrArg Subtype.val hn
  unfold s
  rw [← he,mul_assoc,mul_assoc,inv_mul_cancel,mul_one]

private theorem small_coset (hc : ∀ K : Subgroup G, Group.FG K → Group.IsVirtuallyCyclic K)
    (hn : ¬Group.IsVirtuallyCyclic G)
    {f : G → ℝ} (hf : ∀ s : G, Summable (fun z => ‖f z - f (s⁻¹*z)‖))
    (T : Finset G) {ε : ℝ} (he : 0 < ε) :
    let H := Subgroup.closure (T : Set G)
    ∃ x : G, ∀ h k : H, f (h.val*x) - f (k.val*x) ≤ ε := by
  intro H
  have hfg : Group.FG H := (Group.fg_iff_subgroup_fg _).mpr
    ((Subgroup.fg_iff _).mpr ⟨_,rfl,T.finite_toSet⟩)
  have : Countable H := fg_countable H
  obtain ⟨S,h1,_,hg⟩ := Burnside.exists_symmetric_generators H
  have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,h1⟩)
  let d (s z : G) := ‖f z - f (s⁻¹*z)‖
  have ht : ∀ᶠ B : Finset G in atTop, ∀ s ∈ S,
      (∑' z : {z // z ∉ B}, d s z) ≤ ε / S.card := by
    refine (Finset.eventually_all S).mpr fun s _ => ?_
    exact (tendsto_tsum_compl_atTop_zero (d s)).eventually_le_const (div_pos he hp)
  obtain ⟨B,hB⟩ := ht.exists
  let K := Subgroup.closure ((T ∪ B : Finset G) : Set G)
  have hkg : Group.FG K := (Group.fg_iff_subgroup_fg _).mpr
    ((Subgroup.fg_iff _).mpr ⟨_,rfl,(T ∪ B).finite_toSet⟩)
  have hle : H ≤ K := Subgroup.closure_mono (fun _ h => mem_union_left _ h)
  have he : ∃ x : G, x ∉ K := by
    by_contra! h
    have := hc K hkg
    exact hn (Group.IsVirtuallyCyclic.of_surjective K.subtype (fun g => ⟨⟨g,h g⟩,rfl⟩))
  obtain ⟨x,hx⟩ := he
  have ho (h : H) : h.val*x ∉ B := by
    intro hm
    have hu : h.val*x ∈ K := Subgroup.subset_closure (mem_union_right T hm)
    exact hx (by simpa using K.mul_mem (K.inv_mem (hle h.property)) hu)
  let i (h : H) := h.val*x
  have hi : Function.Injective i := fun _ _ he => Subtype.ext (mul_right_cancel he)
  have hs (s : H) : Summable (fun h => ‖f (i h) - f (i (s⁻¹*h))‖) := by
    simpa [i,mul_assoc,Function.comp_def] using (hf s.val).comp_injective hi
  refine ⟨x, fun h k => (oscillation_le_variation (f:=fun h => f (i h)) hg
    (fun s _ => hs s) k h).trans ?_⟩
  have heq : ∑ _s ∈ S, ε / (S.card:ℝ) = ε := by
    rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']
  refine le_trans (sum_le_sum ?_) heq.le
  intro s h
  refine le_trans ?_ (hB s h)
  refine Summable.tsum_le_tsum_of_inj (fun j => ⟨i j,ho j⟩)
    (fun _ _ he => hi (congrArg Subtype.val he)) (fun _ _ => norm_nonneg _) ?_
    (hs s) ((hf s.val).subtype _)
  intro j
  simp [i,d,mul_assoc]

theorem locally_cyclic_zero (hc : ∀ K : Subgroup G, Group.FG K → Group.IsVirtuallyCyclic K)
    (hn : ¬Group.IsVirtuallyCyclic G) : Subsingleton (ReducedLp G 1) := by
  rw [reducedLp_subsingleton_iff (by norm_num)]
  rintro ⟨d,hd,hm,ha⟩
  obtain ⟨T,hT⟩ := local_detection (by norm_num) hm ha
  let H := Subgroup.closure (T : Set G)
  have he := hT H (fun x hx => Subgroup.subset_closure hx)
  obtain ⟨u,hu⟩ := potential hd
  let f (z : G) := -u z
  have heq (g z : G) : d g z = f z - f (g⁻¹*z) := by
    rw [hu,signal]
    unfold f
    ring
  have hs (g : G) : Summable (fun z => ‖d g z‖) := by
    simpa only [ENNReal.toReal_one,Real.rpow_one] using (hm g).summable (by norm_num)
  have hf (g : G) : Summable (fun z => ‖f z - f (g⁻¹*z)‖) := by
    simp_rw [← heq]
    exact hs g
  obtain ⟨a,b,hab,hl,hr⟩ := tails_of_nontrivial (f:=fun h : H => f h)
    (fun s => (hs s).comp_injective H.subtype_injective) (fun s z => heq s z) he
  let ε := (b-a)/4
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨x,hx⟩ := small_coset hc hn hf T hε
  obtain ⟨B,hB,hcover⟩ := finite_moves hc T x
  have hlim : ∀ᶠ h : H in cofinite, ∀ s ∈ B, ‖f h - f (s*h.val)‖ < ε := by
    refine hB.eventually_all.mpr fun s _ => ?_
    have ht := ((hf s⁻¹).comp_injective H.subtype_injective).tendsto_cofinite_zero
    simpa [Function.comp_def] using ht.eventually_lt_const hε
  obtain ⟨y,hy,hy'⟩ := (hl.frequently_cofinite.and_eventually hlim).exists
  obtain ⟨z,hz,hz'⟩ := (hr.frequently_cofinite.and_eventually hlim).exists
  obtain ⟨s,hS,i,hi⟩ := hcover y
  obtain ⟨t,hU,j,hj⟩ := hcover z
  have h₁ := hy' s hS
  have h₂ := hz' t hU
  change f y ≤ a at hy
  change b ≤ f z at hz
  rw [hi,Real.norm_eq_abs,abs_lt] at h₁
  rw [hj,Real.norm_eq_abs,abs_lt] at h₂
  have h₃ := hx j i
  unfold ε at h₁ h₂ h₃
  linarith

theorem corollary9_global {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 ≤ p.toReal)
    (hn : 1 < p.toReal ∨ ¬Group.IsVirtuallyCyclic G)
    {I : Type*} [Fintype I] {w : FreeGroup I}
    (hw : w ≠ 1) (hlaw : ∀ X : I → G, FreeGroup.lift X w = 1) :
    Subsingleton (ReducedLp G p) := by
  by_cases hc : ∀ K : Subgroup G, Group.FG K → Group.IsVirtuallyCyclic K
  · rcases hp.eq_or_lt with he | hp'
    · have hpt : p ≠ ⊤ := by rintro rfl; simp at he
      have h1 : p = 1 :=
        (ENNReal.toReal_eq_toReal_iff' hpt ENNReal.one_ne_top).mp (by simpa using he.symm)
      subst p
      exact locally_cyclic_zero hc (hn.resolve_left (by norm_num))
    exact reducedLp_vanishing_global hp' hw hlaw
  exact corollary9_local hp (.inr hc) hw hlaw

end MW
