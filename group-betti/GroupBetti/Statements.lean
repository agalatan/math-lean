-- group-betti/GroupBetti/Statements.lean
import GroupBetti.LpLocal
import GroupBetti.Laws
import GroupBetti.Global
import GroupBetti.WordAtomsBeta

/-! # The main statements with all constants and groups exposed -/
noncomputable section
namespace MW
open Burnside Finset Overlap Filter Real
open scoped ENNReal Pointwise Classical
variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {step : Ω → G}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- No cardinality, generation or torsion assumptions on G. -/
theorem law_implies_zero (hp : 1 < p.toReal) {I : Type*} [Fintype I] (w : FreeGroup I)
    (hne : w ≠ 1) (law : ∀ X : I → G, FreeGroup.lift X w = 1) :
    Subsingleton (ReducedLp G p) :=
  reducedLp_vanishing_global hp hne law

theorem bounded_exponent_zero (hp : 1 < p.toReal) {m : ℕ} (hm : 0 < m)
    (hexp : ∀ g : G, g ^ m = 1) : Subsingleton (ReducedLp G p) := by
  apply law_implies_zero hp ((FreeGroup.of () : FreeGroup Unit)^m)
  · intro h
    have hh := congrArg (FreeGroup.lift (fun _ : Unit => Multiplicative.ofAdd (1:ℤ))) h
    rw [map_pow, map_one (FreeGroup.lift _),FreeGroup.lift_apply_of] at hh
    have hx := congrArg Multiplicative.toAdd hh
    simp at hx
    omega
  · intro X
    rw [map_pow]; exact hexp _

theorem free_exponent_zero (hp : 1 < p.toReal) (d m : ℕ) (hm : 0 < m) :
    Subsingleton (ReducedLp (FreeBurnside d m) p) :=
  bounded_exponent_zero hp hm (FreeBurnside.pow_eq_one d m)

/-- The original exponent-five group, with no hypothesis on finiteness. -/
theorem reduced_B25 (hp : 1 < p.toReal) : Subsingleton (ReducedLp (FreeBurnside 2 5) p) :=
  free_exponent_zero hp 2 5 (by decide)


/-- The actual word ball. Each letter is a projected step or its inverse. -/
def wordBall (Y : Ω → G) (T : ℕ) : Set G :=
  {u | ∃ l : List G, l.prod = u ∧ l.length ≤ T ∧
    ∀ x ∈ l, ∃ i : Ω, x = Y i ∨ x = (Y i)⁻¹}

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

def failure (μ : Overlap.Law Ω) (Y : Ω → G) (n k T M : ℕ) :=
  ((μ.iid (Fin n)).iid (Fin k)).pr
    (fun ω => ¬Avoid (fun i => walk Y (ω i) n) (wordBall Y T) M)


theorem Conclusion.all_times (h : Conclusion μ step) :
    ∃ α c C : ℝ, 0 < α ∧ 0 < c ∧ 0 < C ∧ ∀ n k : ℕ, (k:ℝ) ≤ exp (α*n) →
      failure μ (FC.proj G ∘ step) n k ⌊α*n⌋₊ ⌊exp (α*n)⌋₊ ≤ C*exp (-(c*n)) := by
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

theorem main [DecidableEq G] [Group.FG G] (h : 0 < betaOne G) (hg : Generates μ step)
    (hp : ∀ a, 0 < μ.w a) :
    (FC.centre G : Set G).Finite ∧ (∀ x : FC.Q G, x ≠ 1 → (FC.orbit x).Infinite) ∧
    ∃ α c C : ℝ, 0 < α ∧ 0 < c ∧ 0 < C ∧ ∀ n k : ℕ, (k:ℝ) ≤ exp (α*n) →
      failure μ (FC.proj G ∘ step) n k ⌊α*n⌋₊ ⌊exp (α*n)⌋₊ ≤ C*exp (-(c*n)) := by
  have H := theorem_one h hg hp
  exact ⟨H.1,H.2.1,H.all_times⟩

end MW
