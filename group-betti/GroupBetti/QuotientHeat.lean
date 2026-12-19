-- group-betti/GroupBetti/QuotientHeat.lean
import GroupBetti.OverlapHeat
import GroupBetti.FCDescent

/-! # Two heat bounds after dividing out the finite FC-centre

The projected walk keeps its original alphabet, so repeated images of
generators have the correct weights. Each endpoint event downstairs is
covered by at most |FC(G)| endpoint events upstairs.
-/
noncomputable section
namespace GroupBetti.MW.Overlap
open Finset
open scoped Classical

variable {G Ω : Type*} [Group G] [Fintype Ω]

/-- Uniform atom bounds push through the FC projection with loss at most
the cardinality of its kernel. -/
theorem proj_atom (hf : (FC.centre G : Set G).Finite) (μ : Law Ω)
    (X : Ω → G) (Y : Ω → FC.Q G) (hy : ∀ ω, FC.proj G (X ω) = Y ω)
    (r : ℝ) (h : ∀ z, μ.pr (fun ω => X ω = z) ≤ r) (y : FC.Q G) :
    μ.pr (fun ω => Y ω = y) ≤ (hf.toFinset.card:ℝ) * r := by
  obtain ⟨z,rfl⟩ := FC.onto y
  refine μ.cover hf.toFinset (fun i ω => X ω = z*i) ?_ r (fun i _ => h (z*i))
  intro ω hω
  have he : FC.proj G z = FC.proj G (X ω) := by rw [hy,hω]
  refine ⟨z⁻¹ * X ω, ?_, by simp⟩
  rw [Set.Finite.mem_toFinset]
  exact QuotientGroup.eq.mp he

omit [Fintype Ω] in
theorem map_walk {H : Type*} [Group H] (f : G →* H) (step : Ω → G) {n : ℕ}
    (ω : Fin n → Ω) (k : ℕ) :
    f (walk step ω k) = walk (fun s => f (step s)) ω k := by
  induction k with
  | zero => simp [walk]
  | succ j ih =>
    rw [walk,walk,map_mul,ih]
    by_cases h : j < n <;> simp [h]

omit [Group G] in
private theorem energy_atom {f : G → ℝ} {D : Finset G}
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

private theorem exp_comparison {r t : ℝ} (hr : 0 ≤ r) (h : r ≤ t) (n : ℕ) :
    r^n ≤ Real.exp (-(1-t) * n) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ hr (h.trans (by linarith [Real.add_one_le_exp (-(1-t))])) _

private theorem orbit_invariant (s x : G) (h : (FC.orbit x).Infinite) :
    (FC.orbit (s*x*s⁻¹)).Infinite := by
  intro hf
  apply h
  refine hf.subset ?_
  rintro _ ⟨t,rfl⟩
  exact ⟨t*s⁻¹, by group⟩

/-- Both endpoint bounds downstairs, for the projected *original* walk.
No expansion assumption on the quotient or on its generating set is used. -/
theorem quotient_heat [DecidableEq G] {S : Finset G} (h1 : 1 ∈ S)
    (he : Burnside.Expands S)
    (hc : Burnside.ConjExpands S (fun x => (Set.range fun s:G => s*x*s⁻¹).Infinite))
    (hf : (FC.centre G : Set G).Finite) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ n : ℕ,
    (∀ z, ((uniform S ⟨1,h1⟩).iid (Fin n)).pr
        (fun ω => walk (fun s : S => FC.proj G s.val) ω n = z) ≤ K * Real.exp (-c*n)) ∧
    (∀ x y, x ≠ 1 → ((uniform S ⟨1,h1⟩).iid (Fin n)).pr
        (fun ω => walk (fun s : S => FC.proj G s.val) ω n * x *
          (walk (fun s : S => FC.proj G s.val) ω n)⁻¹ = y) ≤ K * Real.exp (-c*n)) := by
  obtain ⟨a,ha,ha',hreg⟩ := Burnside.heat_decay h1 he
  obtain ⟨b,hb,hb',hconj⟩ := Burnside.conj_heat_decay h1 hc (fun s _ => orbit_invariant s)
  let t := max (Real.sqrt a) (Real.sqrt b)
  have ht : t < 1 :=
    max_lt (by nlinarith [Real.sq_sqrt ha]) (by nlinarith [Real.sq_sqrt hb])
  have hk : 0 < hf.toFinset.card := by
    refine Finset.card_pos.mpr ⟨1,?_⟩
    rw [Set.Finite.mem_toFinset]
    exact (FC.centre G).one_mem
  refine ⟨hf.toFinset.card, 1-t, by exact_mod_cast hk, sub_pos.mpr ht, fun n => ⟨?_,?_⟩⟩
  · intro z
    refine proj_atom hf _ (fun ω => walk Subtype.val ω n) _
      (fun ω => map_walk (FC.proj G) _ ω n) _ ?_ z
    intro w
    refine (regular_endpoint (S:=S) ⟨1,h1⟩ n w).le.trans ?_
    exact (energy_atom (Burnside.walk_support S n) ha n (hreg n) w).trans
      (exp_comparison (Real.sqrt_nonneg a) (le_max_left _ _) n)
  · intro x y hx
    obtain ⟨u,rfl⟩ := FC.onto x
    have hu : (FC.orbit u).Infinite := fun h =>
      hx ((QuotientGroup.eq_one_iff _).mpr h)
    refine proj_atom hf _ (fun ω => walk Subtype.val ω n * u * (walk Subtype.val ω n)⁻¹)
        _ ?_ _ ?_ y
    · intro ω
      rw [map_mul,map_mul,map_inv,map_walk]
    · intro w
      refine (conjugation_endpoint (S:=S) ⟨1,h1⟩ n u w).le.trans ?_
      exact (energy_atom (Burnside.conj_walk_support S u n) hb n (hconj u hu n) w).trans
        (exp_comparison (Real.sqrt_nonneg b) (le_max_right _ _) n)

end GroupBetti.MW.Overlap
