-- group-betti/GroupBetti/OverlapHeat.lean
import GroupBetti.OverlapWalk
import GroupBetti.BoundedExponent

/-! # Expansion gives the block estimates for uniform independent increments
The path is a right product. Conditioning on its first step connects its law
to the left convolution and conjugation kernels of BoundedExponent. -/
namespace GroupBetti.MW.Overlap
open Finset
open scoped Classical
noncomputable section

variable {G Ω : Type*} [Group G] [Fintype Ω]

theorem endpoint_rec (μ : Law Ω) (step : Ω → G) (k : ℕ) (C : G → Prop) :
    (μ.iid (Fin (k+1))).pr (fun ω => C (walk step ω (k+1))) =
      ∑ a, μ.w a * (μ.iid (Fin k)).pr (fun ω => C (step a * walk step ω k)) := by
  let i : Fin (k+1) := 0
  rw [μ.split i]
  apply sum_congr rfl
  intro a _
  let D := fun j : Fin (k+1) => j = i
  let A (ω : Fin (k+1) → Ω) := C (step a * seg (walk step ω) 1 (k+1))
  let F (ω : Fin (k+1) → Ω) := ω i = a
  have he : (fun ω : Fin (k+1) → Ω => C (walk step ω (k+1)) ∧ ω i = a)
      = fun ω => A ω ∧ F ω := by
    funext ω
    have e : walk step ω 1 = step (ω i) := by
      simp [walk,i]
    by_cases h : ω i = a <;> simp [A,F,h,seg,e]
  rw [he, μ.independent D A F]
  · unfold F A
    rw [μ.marginal i (fun x => x = a), μ.atom,
      block_law μ step (show 1 ≤ k+1 by omega) le_rfl (fun x => C (step a * x))]
    simp
  · intro ω η
    have hs : seg (walk step (splice D ω η)) 1 (k+1) = seg (walk step ω) 1 (k+1) := by
      apply seg_agree step (by omega)
      intro j hj _
      have h : ¬ D j := by
        intro hji
        change j = i at hji
        rw [hji] at hj
        simp [i] at hj
      simp [splice,h]
    unfold A
    rw [hs]
  · intro ω η
    simp [F,splice,D]

def uniform (S : Finset G) (hS : S.Nonempty) : Law S where
  w _ := (S.card : ℝ)⁻¹
  pos _ := by positivity
  total := by
    have h : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
    simp [h.ne']

variable [DecidableEq G] {S : Finset G}

omit [DecidableEq G] in
theorem uniform_rec (hS : S.Nonempty) (k : ℕ) (C : G → Prop) :
    ((uniform S hS).iid (Fin (k+1))).pr (fun ω => C (walk Subtype.val ω (k+1))) =
    (∑ s ∈ S, ((uniform S hS).iid (Fin k)).pr
        (fun ω => C (s * walk Subtype.val ω k))) / S.card := by
  rw [endpoint_rec, ← sum_coe_sort S, sum_div]
  apply sum_congr rfl
  intro a _
  simp only [uniform,div_eq_mul_inv]
  rw [mul_comm]

theorem regular_endpoint (hS : S.Nonempty) (k : ℕ) (z : G) :
    ((uniform S hS).iid (Fin k)).pr (fun ω => walk Subtype.val ω k = z)
      = (Burnside.averageStep S)^[k] Burnside.deltaOne z := by
  induction k generalizing z with
  | zero =>
    by_cases h : z = 1
    · subst z; simp [Law.pr,Law.iid,walk,Burnside.deltaOne]
    · simp [h,Ne.symm h,Law.pr,walk,Burnside.deltaOne]
  | succ k ih =>
    rw [uniform_rec hS k (fun x => x = z), Function.iterate_succ_apply',Burnside.averageStep]
    congr 1
    apply sum_congr rfl
    intro s _
    rw [← ih]
    simp only [eq_inv_mul_iff_mul_eq]

theorem conjugation_endpoint (hS : S.Nonempty) (k : ℕ) (a b : G) :
    ((uniform S hS).iid (Fin k)).pr
      (fun ω => walk Subtype.val ω k * a * (walk Subtype.val ω k)⁻¹ = b)
      = (Burnside.conjWalk S)^[k] (Burnside.deltaAt a) b := by
  induction k generalizing b with
  | zero =>
    by_cases h : b = a
    · subst b; simp [Law.pr,Law.iid,walk,Burnside.deltaAt]
    · simp [h,Ne.symm h,Law.pr,walk,Burnside.deltaAt]
  | succ k ih =>
    rw [uniform_rec hS k (fun x => x * a * x⁻¹ = b),
      Function.iterate_succ_apply',Burnside.conjWalk]
    congr 1
    apply sum_congr rfl
    intro s _
    rw [← ih]
    have hc (z : G) : s*z*a*(s*z)⁻¹ = b ↔ z*a*z⁻¹ = s⁻¹*b*s := by
      rw [← mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
      simp only [mul_inv_rev, mul_assoc]
    simp only [hc]

omit [Group G] in
private theorem atom_of_energy {f : G → ℝ} {D : Finset G}
    (hs : Function.support f ⊆ ↑D) {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ)
    (he : (∑ᶠ z, (f z)^2) ≤ ρ^n) (x : G) : f x ≤ (Real.sqrt ρ)^n := by
  rw [finsum_eq_sum_of_support_subset (s := insert x D)] at he
  · have hx : (f x)^2 ≤ ρ^n :=
      (single_le_sum (f := fun z => (f z)^2) (fun _ _ => sq_nonneg _) (mem_insert_self x D)).trans he
    have hn := pow_nonneg (Real.sqrt_nonneg ρ) n
    have hh : ((Real.sqrt ρ)^n)^2 = ρ^n := by rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hρ]
    nlinarith
  · intro y hy
    exact mem_insert_of_mem (hs (show f y ≠ 0 from fun h => hy (by simp [h])))

/-- Uniform expansion for translation and for conjugation away from identity
supplies a single exponential estimate for every interval and every radius. -/
theorem atoms_of_expansion (h1 : 1 ∈ S) (he : Burnside.Expands S)
    (hc : Burnside.ConjExpands S (fun a => a ≠ 1)) (len : G → ℕ)
    (hstart : len 1 = 0) (hmul : ∀ a b, len (a * b) ≤ len a + len b)
    (hinv : ∀ a, len a⁻¹ = len a) (hstep : ∀ x ∈ S, len x ≤ 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ n t B : ℕ, AtomBounds
      ((uniform S ⟨1,h1⟩).iid (Fin n)) (walk Subtype.val) len n t B (r^t) := by
  obtain ⟨a,ha,ha',hreg⟩ := Burnside.heat_decay h1 he
  have inv : ∀ s ∈ S, ∀ h : G, h ≠ 1 → s*h*s⁻¹ ≠ 1 := by
    intro s _ h hn heq
    apply hn
    calc h = s⁻¹ * (s*h*s⁻¹) * s := by group
         _ = 1 := by simp [heq]
  obtain ⟨b,hb,hb',hconj⟩ := Burnside.conj_heat_decay h1 hc inv
  let r := max (Real.sqrt a) (Real.sqrt b)
  have hr : 0 ≤ r := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hr' : r < 1 :=
    max_lt (by nlinarith [Real.sq_sqrt ha]) (by nlinarith [Real.sq_sqrt hb])
  refine ⟨r, hr, hr', fun n t B => atoms_of_endpoints _ _ len n t B
    (pow_nonneg hr t) hstart hmul hinv (fun x => hstep _ x.property) ?_ ?_⟩
  · intro k ht _ z
    refine (regular_endpoint (S:=S) ⟨1,h1⟩ k z).le.trans ?_
    exact (atom_of_energy (Burnside.walk_support S k) ha k (hreg k) z).trans
      ((pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) k).trans
        (pow_le_pow_of_le_one hr hr'.le ht))
  · intro k ht _ x y hx _
    refine (conjugation_endpoint (S:=S) ⟨1,h1⟩ k x y).le.trans ?_
    exact (atom_of_energy (Burnside.conj_walk_support S x k) hb k (hconj x hx k) y).trans
      ((pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) k).trans
        (pow_le_pow_of_le_one hr hr'.le ht))

end
end GroupBetti.MW.Overlap
