-- group-betti/GroupBetti/OrderKappa.lean
import GroupBetti.OrderRate

/-! # Exact order threshold from the conjugation limsup -/
namespace GroupBetti.MW.Order
open Finset Real Overlap Filter
open scoped Classical Topology
noncomputable section

variable {G Ω : Type*} [Group G] [Fintype Ω] {r C A c v : ℝ} {μ : Law Ω}
    {X : Ω → G} {f : G → ℝ} {y : G}

def masses (μ : Law Ω) (X : Ω → G) (i : ℕ) : Set ℝ :=
  {z | ∃ a b : G, a ≠ 1 ∧
    (μ.iid (Fin i)).pr (fun ω => endpt X i ω * a * (endpt X i ω)⁻¹ = b) = z}

def maximumAtom (μ : Law Ω) (X : Ω → G) (i : ℕ) := sSup (masses μ X i)
def root (μ : Law Ω) (X : Ω → G) (i : ℕ) := maximumAtom μ X i ^ (i:ℝ)⁻¹
def kappa (μ : Law Ω) (X : Ω → G) := limsup (root μ X) atTop

private theorem unit (i : ℕ) {z : ℝ} (hz : z ∈ masses μ X i) : z ≤ 1 := by
  obtain ⟨_,_,_,rfl⟩ := hz
  apply le_trans ((μ.iid (Fin i)).mono (C:=fun _ => True) (by simp))
  simp [Law.pr,Law.total]

theorem maximum_bound (μ : Law Ω) (X : Ω → G) (i : ℕ) :
    Atoms (μ.iid (Fin i)) (endpt X i) (maximumAtom μ X i) := by
  intro a b ha
  exact le_csSup (show BddAbove (masses μ X i) from ⟨1,fun _ => unit i⟩) ⟨a,b,ha,rfl⟩

variable [Nontrivial G]

private theorem masses_nonempty (μ : Law Ω) (X : Ω → G) (i : ℕ) :
    (masses μ X i).Nonempty := by
  obtain ⟨a,ha⟩ := exists_ne (1:G)
  exact ⟨_,a,1,ha,rfl⟩

theorem maximum_le (μ : Law Ω) (X : Ω → G) (i : ℕ) : maximumAtom μ X i ≤ 1 :=
  csSup_le (masses_nonempty μ X i) (fun _ => unit i)

theorem maximum_nonneg (μ : Law Ω) (X : Ω → G) (i : ℕ) : 0 ≤ maximumAtom μ X i := by
  obtain ⟨a,ha⟩ := exists_ne (1:G)
  exact ((μ.iid (Fin i)).nonneg _).trans (maximum_bound μ X i a 1 ha)

theorem root_bdd (μ : Law Ω) (X : Ω → G) :
    IsBoundedUnder (· ≤ ·) atTop (root μ X) :=
  isBoundedUnder_of_eventually_le (a:=1) (Eventually.of_forall fun i =>
    rpow_le_one (maximum_nonneg μ X i) (maximum_le μ X i) (by positivity))

theorem repeat_step (μ : Law Ω) (X : Ω → G) (i : ℕ) (x : Ω) :
    μ.w x ^ i ≤ maximumAtom μ X i := by
  let ω : Fin i → Ω := fun _ => x
  obtain ⟨a,ha⟩ := exists_ne (1:G)
  let y := endpt X i ω
  apply le_trans _ (maximum_bound μ X i a (y*a*y⁻¹) ha)
  unfold Law.pr
  apply le_trans _ (single_le_sum (a:=ω) (by
    intro η _
    split <;> simp [Law.pos]) (mem_univ _))
  simp [ω,y,Law.iid]

theorem kappa_pos (μ : Law Ω) (X : Ω → G) : 0 < kappa μ X := by
  obtain ⟨x,hx⟩ : ∃ x, 0 < μ.w x := by
    by_contra! h
    have hh := sum_nonpos (s:=univ) (f:=μ.w) (fun i _ => h i)
    rw [μ.total] at hh
    exact one_pos.not_ge hh
  refine hx.trans_le (le_limsup_of_frequently_le (Eventually.frequently ?_) (root_bdd μ X))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he := rpow_le_rpow (pow_nonneg (μ.pos x) n) (repeat_step μ X n x)
    (by positivity : 0 ≤ (n:ℝ)⁻¹)
  rwa [pow_rpow_inv_natCast (μ.pos x) hn.ne'] at he

theorem kappa_le (hA : 0 < A) (ha : ExpAtoms μ X A c) : kappa μ X ≤ exp (-c) := by
  have hb : IsCoboundedUnder (· ≤ ·) atTop (root μ X) :=
    (isBoundedUnder_of_eventually_ge (a:=0) (u:=root μ X) (f:=atTop)
      (Eventually.of_forall fun i => rpow_nonneg (maximum_nonneg μ X i) _)).isCoboundedUnder_le
  have ht : Tendsto (fun n : ℕ => A^(n:ℝ)⁻¹ * exp (-c)) atTop (𝓝 (exp (-c))) := by
    have h := (tendsto_const_nhds (x:=A)).rpow
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))) (.inl hA.ne')
    simpa [Function.comp_def] using h.mul_const (exp (-c))
  apply le_trans _ ht.limsup_eq.le
  apply limsup_le_limsup _ hb ht.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop 0] with i hi
  have hm : maximumAtom μ X i ≤ A * exp (-c*i) := by
    apply csSup_le (masses_nonempty μ X i)
    rintro _ ⟨a,z,h,rfl⟩
    exact ha i _ _ h
  have hh := rpow_le_rpow (maximum_nonneg μ X i) hm (by positivity : 0 ≤ (i:ℝ)⁻¹)
  have he : (i:ℝ) ≠ 0 := by positivity
  rwa [mul_rpow hA.le (exp_pos _).le,←exp_mul,mul_assoc,mul_inv_cancel₀ he,mul_one] at hh

theorem expAtoms_of_kappa (hc : 0 < c) (hk : kappa μ X < exp (-c)) :
    ∃ B : ℝ, 0 < B ∧ ExpAtoms μ X B c := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hk (root_bdd μ X))
  refine ⟨exp (c*N),exp_pos _,fun i a b h => (maximum_bound μ X i a b h).trans ?_⟩
  by_cases hn : N < i
  · have hh := pow_le_pow_left₀ (rpow_nonneg (maximum_nonneg μ X i) _)
      (hN i hn.le).le i
    rw [rpow_inv_natCast_pow (maximum_nonneg μ X i) (by omega),←exp_nat_mul,
      mul_comm (i:ℝ)] at hh
    exact hh.trans (le_mul_of_one_le_left (exp_pos _).le (one_le_exp (by positivity)))
  · rw [← exp_add]
    apply (maximum_le μ X i).trans
    apply one_le_exp
    have hh : (i:ℝ) ≤ N := by exact_mod_cast (le_of_not_gt hn)
    nlinarith

/-- Sharp admissibility condition, expressed using the actual limsup over
nonidentity conjugation inputs. The tested function need not be proper. -/
theorem sharp (hr : 1 ≤ r) (hC : NormBound f r C X)
    (hmean : ∀ z, Visible.expect μ (fun x => signal f (X x) z) = 0)
    (hfirst : 0 < Visible.expect μ (fun x => |signal f (X x) y|))
    (hv : 0 < v) (hgap : 2*(r-1)*v < log (1/kappa μ X)) : FastOrder μ X v := by
  rw [one_div,log_inv] at hgap
  obtain ⟨d,hd,hd'⟩ := exists_between hgap
  have hpos : 0 < d := lt_of_le_of_lt (by positivity) hd
  have hk : kappa μ X < exp (-d) := by
    rw [← exp_log (kappa_pos μ X), exp_lt_exp]
    linarith
  obtain ⟨B,hB,h⟩ := expAtoms_of_kappa hpos hk
  exact order_rate hr hC hmean hfirst hB.le hpos h hd

end
end GroupBetti.MW.Order
