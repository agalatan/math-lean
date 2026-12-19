-- group-betti/GroupBetti/VisibleStar.lean
import GroupBetti.VisibleStretch
import GroupBetti.VisibleIID
import GroupBetti.OverlapWalk

/-! # Uniform visibility of the unshifted signal

For all stretched exponential profiles the tests can be confined to
the first half of the trajectory. The level and fraction of successful
tests are independent of the horizon and of the fixed target.
-/
namespace GroupBetti.MW.Visible
open Finset Real Overlap
open scoped Classical
noncomputable section

theorem floor_bound {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n) :
    (n:ℝ) ≤ 4*k*(n/(2*k) : ℕ) := by
  have hp : 0 < 2*k := by omega
  have h1 := Nat.mul_le_mul_left (2*k) ((Nat.one_le_div_iff hp).mpr hn)
  have he := Nat.div_add_mod n (2*k)
  have h2 := Nat.mod_lt n hp
  have h3 : n ≤ 4*k*(n/(2*k) : ℕ) := by
    rw [show 4*k*(n/(2*k)) = 2*(2*k*(n/(2*k))) by ring]
    omega
  exact_mod_cast h3

theorem floor_mass {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n)
    {p : ℝ} (hp : 0 < p) :
    (p / (32*k)) * n ≤ p * (n/(2*k) : ℕ) / 8 := by
  have h := mul_le_mul_of_nonneg_left (floor_bound hk hn) hp.le
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem floor_decay {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n)
    {p s : ℝ} (hp : 0 < p) (hs : 0 < s) (θ : ℝ) :
    (s * p / (64*k)) * (n:ℝ)^θ ≤ s * (n:ℝ)^(θ-1) * p * (n/(2*k) : ℕ) / 16 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm := mul_le_mul_of_nonneg_left (floor_mass hk hn hp)
    (show 0 ≤ s * (n:ℝ)^(θ-1)/2 by positivity)
  have he : s * (n:ℝ)^(θ-1) / 2 * (p / (32*k) * n) = s * p / (64*k) * (n:ℝ)^θ := by
    rw [rpow_sub_one hn'.ne']
    field_simp; norm_num
  rw [he] at hm
  exact hm.trans (le_of_eq (by ring))

variable {Ω G : Type*} [Fintype Ω] [Group G]
    (μ : Overlap.Law Ω) (step : Ω → G)

/-- The unshifted case of Proposition 6 for harmonic real potentials,
given averaged second moments of increments. -/
theorem visibility_of_energy (f : G → ℝ) (y : G)
    {C A c θ : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hmean : ∀ z, expect μ (fun x => signal f (step x) z) = 0)
    (hfirst : 0 < expect μ (fun x => |signal f (step x) y|))
    (hC0 : 0 ≤ C)
    (hvar : ∀ n j i, j+i < n →
      (onPaths μ n).avg (fun ω => energy μ step f y (seg (walk step ω) j (j+i))) ≤
        C * (A * exp (-c * (i:ℝ)^θ))) :
    ∃ δ ρ b K : ℝ, 0 < δ ∧ 0 < ρ ∧ 0 < b ∧ 0 < K ∧
      ∀ (n : ℕ) (u : G → ℝ), (μ.iid (Fin n)).pr (fun ω =>
        (((Icc 1 (n/2)).filter (fun j =>
           δ < |signal f (walk step ω n) (walk step ω j * y) - u (walk step ω j * y)|)).card : ℝ)
             < ρ * n) ≤ K * exp (-(b * (n:ℝ)^θ)) := by
  let r := fun i : ℕ => A * exp (-c * (i:ℝ)^θ)
  obtain ⟨k,δ,L,p,s,e,d,hδ,hp,hs,hpar⟩ :=
    stretched_parameters (r := r) hfirst hC0 hA hc hθ hθ1 (fun _ => le_rfl)
  have hk := (hpar 0).block
  let b := s * p / (64*k)
  have hb : 0 < b := by unfold b; positivity
  let K := 2 * exp (b * ((2*k:ℕ):ℝ)^θ)
  refine ⟨δ,p/(32*k),b,K,hδ,by positivity,hb,by unfold K; positivity,?_⟩
  intro n u
  by_cases hn : 2*k ≤ n
  · have M := weighted_moments μ step f y hmean le_rfl (hvar n)
    have ht := M.test (hpar n) (target step f y u) (known_target μ step f y u)
    rw [onPaths_prob] at ht
    refine le_trans ((μ.iid (Fin n)).mono ?_) (ht.trans ?_)
    · intro ω h
      rw [count_eq_card]
      refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) (lt_of_lt_of_le h (floor_mass hk hn hp))
      intro j hj
      obtain ⟨hstart,hshow⟩ := mem_filter.mp hj
      obtain ⟨hj,hhalf⟩ := starts_bound hstart
      have hj' : 1 ≤ j := by obtain ⟨i,_,rfl⟩ := mem_image.mp hstart; omega
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hj',hhalf⟩,
        (shown_iff step f y u δ (by omega : j ≤ n) ω).mp hshow⟩
    · have hK : 2 ≤ K := le_mul_of_one_le_right (by norm_num) (one_le_exp (by positivity))
      exact mul_le_mul hK (exp_le_exp.mpr (neg_le_neg (floor_decay hk hn hp hs θ)))
        (exp_pos _).le (by linarith)
  · refine le_trans ?_ (show 1 ≤ K * exp (-(b * (n:ℝ)^θ)) from ?_)
    · apply le_trans ((μ.iid (Fin n)).mono (C := fun _ => True) (by simp))
      simp [Overlap.Law.pr,Overlap.Law.total]
    · unfold K
      rw [mul_assoc, ← exp_add]
      have h := mul_le_mul_of_nonneg_left (rpow_le_rpow
        (show (0:ℝ) ≤ n by positivity)
        (show (n:ℝ) ≤ ((2*k:ℕ):ℝ) by exact_mod_cast (le_of_not_ge hn)) hθ.le) hb.le
      linarith [one_le_exp (show 0 ≤ b * ((2*k:ℕ):ℝ)^θ + -(b * (n:ℝ)^θ) by linarith)]

/-- The unshifted case of Proposition 6 for harmonic real potentials,
with the endpoint atom estimate as the sole probabilistic input. -/
theorem visibility_star (f : G → ℝ) (y : G)
    {C A c θ : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hmean : ∀ z, expect μ (fun x => signal f (step x) z) = 0)
    (hfirst : 0 < expect μ (fun x => |signal f (step x) y|))
    (hC : ∀ x (B : Finset G), ∑ z ∈ B, (signal f (step x) z)^2 ≤ C)
    (hatom : ∀ i z, (μ.iid (Fin i)).pr (fun ω => walk step ω i = z) ≤
      A * exp (-c * (i:ℝ)^θ)) :
    ∃ δ ρ b K : ℝ, 0 < δ ∧ 0 < ρ ∧ 0 < b ∧ 0 < K ∧
      ∀ (n : ℕ) (u : G → ℝ), (μ.iid (Fin n)).pr (fun ω =>
        (((Icc 1 (n/2)).filter (fun j =>
           δ < |signal f (walk step ω n) (walk step ω j * y) - u (walk step ω j * y)|)).card : ℝ)
             < ρ * n) ≤ K * exp (-(b * (n:ℝ)^θ)) := by
  have hC0 : 0 ≤ C := by
    by_cases h : Nonempty Ω
    · simpa using hC (Classical.choice h) ∅
    · have : IsEmpty Ω := not_nonempty_iff.mp h
      simp [expect] at hfirst
  refine visibility_of_energy μ step f y hA hc hθ hθ1 hmean hfirst hC0 ?_
  intro n j i hi
  refine variance_bound μ step f y hC j i (by positivity) ?_
  intro z
  rw [block_law μ step (show j ≤ j+i by omega) hi.le (fun x => x = z),
    Nat.add_sub_cancel_left]
  exact hatom _ _

end
end GroupBetti.MW.Visible
