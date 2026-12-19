-- group-betti/GroupBetti/AllTimesExponential.lean
import GroupBetti.LpLocal
import GroupBetti.Statement
import GroupBetti.Laws
import GroupBetti.Global
import GroupBetti.WordAtomsBeta

/-! # The main statements with all constants and groups exposed -/
noncomputable section
namespace GroupBetti.MW
open Burnside Finset Overlap Filter Real
open scoped ENNReal Pointwise Classical
variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {step : Ω → G}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem vanishing_of_exponent_gt_one (hp : 1 < p.toReal) {m : ℕ} (hm : 0 < m)
    (hexp : ∀ g : G, g ^ m = 1) : Subsingleton (ReducedLp G p) := by
  apply reducedLp_vanishing_global hp (w := (FreeGroup.of () : FreeGroup Unit)^m)
  · intro h
    have hh := congrArg (FreeGroup.lift (fun _ : Unit => Multiplicative.ofAdd (1:ℤ))) h
    rw [map_pow, map_one (FreeGroup.lift _),FreeGroup.lift_apply_of] at hh
    have hx := congrArg Multiplicative.toAdd hh
    simp at hx
    omega
  · intro X
    rw [map_pow]; exact hexp _

omit [Fintype Ω] in
theorem Length.on_ball {len : G → ℕ} (h : Length len) (hs : ∀ a, len (step a) ≤ 1) (T : ℕ) :
    wordBall step T ⊆ {g | len g ≤ T} := by
  rintro _ ⟨l,rfl,hl,ha⟩
  refine le_trans (b := l.length) ?_ hl
  clear hl
  induction l with
  | nil => simp [h.one]
  | cons x l ih =>
    obtain ⟨i,hi⟩ := ha x List.mem_cons_self
    have hx : len x ≤ 1 := by rcases hi with rfl | rfl; exact hs i; rw [h.inv]; exact hs i
    have hh := ih fun u hu => ha u (List.mem_cons_of_mem _ hu)
    rw [List.prod_cons,List.length_cons]
    exact (h.mul _ _).trans (by omega)

theorem probability_le_one (μ : Overlap.Law Ω) (D : Ω → Prop) : μ.pr D ≤ 1 :=
  (μ.mono (C := fun _ => True) (fun _ _ => trivial)).trans (by simp [Law.pr,Law.total])

theorem Conclusion.all_times (h : Conclusion μ step) :
    ExponentialAvoidance μ (FC.proj G ∘ step) := by
  obtain ⟨_,_,len,_,hl,hs,_,_,α,hα,c,hc,h⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨α,c,exp (c*N),hα,hc,exp_pos _,fun n k hk => ?_⟩
  by_cases hn : N ≤ n
  · have hb := hN n hn k _ _ hk (Nat.floor_le (exp_pos _).le) (Nat.floor_le (by positivity))
    refine le_trans ?_ (hb.trans (le_mul_of_one_le_left (exp_pos _).le
      (one_le_exp_iff.mpr (by positivity))))
    apply Law.mono
    exact fun ω he hgood => he (hgood.mono (hl.on_ball hs _) le_rfl)
  · refine (probability_le_one _ _).trans ?_
    rw [← exp_add,one_le_exp_iff]
    have hn' : (n:ℝ) ≤ N := Nat.cast_le.mpr (by omega)
    linarith [mul_le_mul_of_nonneg_left hn' hc.le]

end GroupBetti.MW
