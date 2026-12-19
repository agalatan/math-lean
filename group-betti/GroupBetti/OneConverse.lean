-- group-betti/GroupBetti/OneConverse.lean
import GroupBetti.OneCut
import GroupBetti.ReducedLp

/-! # The cut criterion for reduced regular cohomology in degree one

Oscillation is bounded by the total variation of the generator differences.
This follows by covering every intervening level by one generator interval.
Consequently a potential separating infinite tails cannot represent the zero
class. The indicator of a nontrivial cut is such a potential.
-/
noncomputable section
namespace GroupBetti.MW
open HeatTransfer Filter MeasureTheory Finset
open scoped ENNReal Topology Classical
variable {G : Type*} [Group G]

/-- Every intervening level is crossed on some generating edge. -/
private theorem levels_covered {f : G → ℝ} {S : Finset G}
    (hgen : Subgroup.closure (S : Set G) = ⊤) (x y : G) :
    Set.Ioo (f x) (f y) ⊆ ⋃ s ∈ S, ⋃ z : G, Set.uIcc (f (s⁻¹*z)) (f z) := by
  intro t ht
  by_contra hn
  have he (s : G) (hs : s ∈ S) (z : G) : f (s⁻¹*z) ≤ t ↔ f z ≤ t := by
    have hu : t ∉ Set.uIcc (f (s⁻¹*z)) (f z) :=
      fun h => hn (Set.mem_iUnion₂.mpr ⟨s,hs,Set.mem_iUnion.mpr ⟨z,h⟩⟩)
    constructor
    · intro h
      by_contra h'
      exact hu (Set.mem_uIcc.mpr (.inl ⟨h,le_of_not_ge h'⟩))
    · intro h
      by_contra h'
      exact hu (Set.mem_uIcc.mpr (.inr ⟨h,le_of_not_ge h'⟩))
  have hi (g : G) (hg : g ∈ Subgroup.closure (S : Set G)) :
      ∀ z, f (g⁻¹*z) ≤ t ↔ f z ≤ t := by
    induction hg using Subgroup.closure_induction with
    | mem g hs => exact he g hs
    | one => simp
    | mul a b _ _ ha hb =>
      intro z
      rw [mul_inv_rev,mul_assoc,hb,ha]
    | inv a _ ha =>
      intro z
      simpa using (ha (a*z)).symm
  have h := hi (x*y⁻¹) (hgen.symm ▸ Subgroup.mem_top _) x
  rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one] at h
  exact ht.2.not_ge (h.mpr ht.1.le)

/-- Summable generator differences control every pair of values. -/
theorem oscillation_le_variation [Countable G] {f : G → ℝ} {S : Finset G}
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hs : ∀ s ∈ S, Summable fun z => ‖f z - f (s⁻¹*z)‖) (x y : G) :
    f y - f x ≤ ∑ s ∈ S, ∑' z, ‖f z - f (s⁻¹*z)‖ := by
  apply (ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun _ _ => tsum_nonneg fun _ => norm_nonneg _)).mp
  rw [← Real.volume_Ioo,ENNReal.ofReal_sum_of_nonneg (fun _ _ => tsum_nonneg fun _ => norm_nonneg _)]
  refine (measure_mono (levels_covered hgen x y)).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine sum_le_sum fun s h => (measure_iUnion_le _).trans ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hs s h)]
  exact le_of_eq (tsum_congr fun z => by
    change volume (Set.Icc (min _ _) (max _ _)) = _
    rw [Real.volume_Icc,max_sub_min_eq_abs, Real.norm_eq_abs])

omit [Group G] in
private theorem mem_one_sum {v : G → ℝ} (hv : Memℓp v 1) :
    Summable fun x => ‖v x‖ := by
  simpa only [ENNReal.toReal_one,Real.rpow_one] using hv.summable (by norm_num)

/-- A quantitative obstruction to being a reduced coboundary. -/
theorem tails_obstruction [Countable G] {f : G → ℝ} {S : Finset G}
    (hgen : Subgroup.closure (S : Set G) = ⊤)
    (hs : ∀ s : G, Memℓp (fun z => f z - f (s⁻¹*z)) 1)
    {a b : ℝ} (ha : {x | f x ≤ a}.Infinite)
    (hb : {x | b ≤ f x}.Infinite)
    {v : G → ℝ} (hv : Memℓp v 1) :
    b - a ≤ ∑ s ∈ S, ∑' z, ‖(f z - f (s⁻¹*z)) - (v z - v (s⁻¹*z))‖ := by
  let D (s z : G) := ‖(f z - f (s⁻¹*z)) - (v z - v (s⁻¹*z))‖
  let T := ∑ s ∈ S, ∑' z, D s z
  by_contra! h
  change T < b - a at h
  let ε := (b - a - T) / 2
  have hp : 0 < ε := by unfold ε; linarith
  have he : ∀ᶠ z in cofinite, ‖v z‖ < ε :=
    (mem_one_sum hv).tendsto_cofinite_zero.eventually_lt_const hp
  obtain ⟨x,hx,hx'⟩ := (ha.frequently_cofinite.and_eventually he).exists
  obtain ⟨y,hy,hy'⟩ := (hb.frequently_cofinite.and_eventually he).exists
  change f x ≤ a at hx
  change b ≤ f y at hy
  rw [Real.norm_eq_abs,abs_lt] at hx' hy'
  have hu (s z : G) : ‖(f z - v z) - (f (s⁻¹*z) - v (s⁻¹*z))‖ = D s z := by
    unfold D
    congr 1
    ring
  have hm (s : G) (_ : s ∈ S) : Summable fun z => ‖(f z - v z) - (f (s⁻¹*z) - v (s⁻¹*z))‖ := by
    simp_rw [hu]
    have ht : Memℓp (fun z => v (s⁻¹*z)) 1 :=
      memℓp_gen ((hv.summable (by norm_num)).comp_injective (Equiv.mulLeft s⁻¹).injective)
    exact mem_one_sum ((hs s).sub (hv.sub ht))
  have ho := oscillation_le_variation (f := fun z => f z - v z) hgen hm x y
  simp_rw [hu] at ho
  change f y - v y - (f x - v x) ≤ T at ho
  unfold ε at hx' hy'
  linarith

theorem hasLpClass_of_tails [Group.FG G] {f : G → ℝ}
    (hs : ∀ s : G, Memℓp (fun z => f z - f (s⁻¹*z)) 1)
    {a b : ℝ} (hab : a < b) (ha : {x | f x ≤ a}.Infinite)
    (hb : {x | b ≤ f x}.Infinite) : HasLpClass G 1 := by
  let : Countable G := fg_countable G
  obtain ⟨S,h1,_,hg⟩ := Burnside.exists_symmetric_generators G
  have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨1,h1⟩)
  refine ⟨fun s z => f z - f (s⁻¹*z),?_,hs,?_⟩
  · intro s t x
    dsimp only
    rw [mul_inv_rev,mul_assoc]
    ring
  · intro hi
    let ε := (b-a) / S.card
    obtain ⟨v,hv,he⟩ := hi S ε (div_pos (sub_pos.mpr hab) hp)
    simp only [ENNReal.toReal_one,Real.rpow_one] at he
    have hu := (tails_obstruction hg hs ha hb hv).trans_lt (sum_lt_sum_of_nonempty ⟨1,h1⟩ he)
    rw [sum_const,nsmul_eq_mul] at hu
    unfold ε at hu
    rw [mul_div_cancel₀ _ hp.ne'] at hu
    exact (lt_irrefl _) hu

theorem hasLpClass_of_cut [Group.FG G] {A : Set G} (ha : A.Infinite)
    (hb : Aᶜ.Infinite) (hc : ∀ g : G, {x | ¬ (g*x ∈ A ↔ x ∈ A)}.Finite) :
    HasLpClass G 1 := by
  let f (z : G) : ℝ := if z ∈ A then 0 else 1
  refine hasLpClass_of_tails (f := f) ?_ zero_lt_one (ha.mono ?_) (hb.mono ?_)
  · intro s
    apply Memℓp.of_exponent_ge _ (show (0 : ℝ≥0∞) ≤ 1 from bot_le)
    apply memℓp_zero
    apply (hc s⁻¹).subset
    intro x hx he
    apply hx
    simp [f,he]
  · intro z hz
    change f z ≤ 0
    simp [f,hz]
  · intro z hz
    change 1 ≤ f z
    simp [f,show z ∉ A from hz]

theorem one_cut_iff [Group.FG G] :
    HasLpClass G 1 ↔ ∃ A : Set G, A.Infinite ∧ Aᶜ.Infinite ∧
      ∀ g : G, {x | ¬ (g*x ∈ A ↔ x ∈ A)}.Finite :=
  ⟨HasLpClass.one_cut,fun ⟨_,ha,hb,hc⟩ => hasLpClass_of_cut ha hb hc⟩

theorem reduced_one_cut_iff [Group.FG G] :
    Nontrivial (ReducedLp G 1) ↔ ∃ A : Set G, A.Infinite ∧ Aᶜ.Infinite ∧
      ∀ g : G, {x | ¬ (g*x ∈ A ↔ x ∈ A)}.Finite :=
  (hasLpClass_iff (by norm_num)).symm.trans one_cut_iff

end GroupBetti.MW
