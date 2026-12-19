-- group-betti/GroupBetti/OrderVisible.lean
import GroupBetti.OrderWalk
import GroupBetti.VisibleRate

/-! # Visibility in an arbitrarily short initial fraction of the first walk
The number of testing blocks is a free parameter. Their candidate coordinates
are deterministic, and the bound on their number does not depend on m. -/
namespace GroupBetti.MW.Order
open Finset Real Overlap Visible
open scoped Classical
noncomputable section

variable {G Ω : Type*} [Group G] [Fintype Ω] {r C A c : ℝ} {μ : Overlap.Law Ω}
    {X : Ω → G} {f : G → ℝ} {y : G}

omit [Fintype Ω] in
theorem NormBound.double (h : NormBound f r C X) : NormBound f (2*r) (C^2) X := by
  intro x E
  let z (g : G) := |signal f (X x) g|^r
  have hp (g : G) (_ : g ∈ E) : 0 ≤ z g := rpow_nonneg (abs_nonneg _) _
  have he (g : G) : |signal f (X x) g|^(2*r) = (z g)^2 := by
    rw [mul_comm (2:ℝ),rpow_mul (abs_nonneg _),rpow_two]
  simp_rw [he]
  exact (sum_sq_le_sq_sum_of_nonneg hp).trans
    (pow_le_pow_left₀ (sum_nonneg hp) (h x E) 2)

private theorem test_set (X : Ω → G) (y : G) {k : ℕ} (hk : 0 < k) (t : ℕ) :
    ∃ E : Finset G, (E.card : ℝ) ≤ exp ((1 + Fintype.card Ω * (2*k:ℕ)) * t) ∧
      ∀ (m : ℕ), 2*k*t ≤ m → ∀ j ∈ starts (2*k*t) k, ∀ ω : Fin m → Ω,
        walk X ω j * y ∈ E := by
  let J := 2*k*t
  let E := (starts J k ×ˢ (univ : Finset (Fin J → Ω))).image
    (fun p => walk X p.2 p.1 * y)
  have hc : (starts J k).card = t := by
    rw [starts_card hk,Nat.mul_div_cancel_left _ (by omega : 0 < 2*k)]
  refine ⟨E,?_,?_⟩
  · have hcard : E.card ≤ t * (Fintype.card Ω)^J := by
      exact card_image_le.trans (by simp [hc])
    apply le_trans (Nat.cast_le.mpr hcard : (E.card:ℝ) ≤ _)
    push_cast
    have hu : (Fintype.card Ω : ℝ) ≤ exp (Fintype.card Ω) := by
      linarith [add_one_le_exp (Fintype.card Ω)]
    apply le_trans (mul_le_mul (show (t:ℝ) ≤ exp t by linarith [add_one_le_exp (t:ℝ)])
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hu J) (by positivity) (exp_pos _).le)
    rw [← exp_nat_mul, ← exp_add]
    apply le_of_eq
    congr 1
    unfold J
    push_cast
    ring
  · intro m hm j hj ω
    let ω' : Fin J → Ω := fun i => ω ⟨i.val,lt_of_lt_of_le i.isLt hm⟩
    have he (i : ℕ) (hi : i ≤ J) : walk X ω' i = walk X ω i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [walk,walk,ih (by omega),dite_eq_left (show i < J by omega),
          dite_eq_left (show i < m from lt_of_lt_of_le hi hm)]
    refine mem_image.mpr ⟨(j,ω'),mem_product.mpr ⟨hj,mem_univ _⟩,?_⟩
    exact congrArg (fun z => z*y) (he j (le_trans (starts_bound hj).2 (Nat.div_le_self _ _)))

def PrefixTests (μ : Overlap.Law Ω) (X : Ω → G) (f : G → ℝ) :=
  ∃ (k : ℕ) (δ d B : ℝ), 0 < k ∧ 0 < δ ∧ 0 < d ∧ 0 < B ∧
    ∀ t : ℕ, 0 < t → ∃ E : Finset G, (E.card:ℝ) ≤ exp (B*t) ∧
      ∀ m : ℕ, k*t ≤ m → VisibleOn (μ.iid (Fin m)) (endpt X m) f E δ (2*exp (-d*t))

/-- The nonzero step, harmonicity, finite r-energy and regular endpoint estimates
give a uniform visibility bound at the requested short horizon. -/
theorem prefix_tests (hr : 1 ≤ r) (hC : NormBound f r C X)
    (hmean : ∀ z, expect μ (fun x => signal f (X x) z) = 0)
    (hfirst : 0 < expect μ (fun x => |signal f (X x) y|))
    (hA : 0 ≤ A) (hc : 0 < c)
    (hatom : ∀ i z, (μ.iid (Fin i)).pr (fun ω => endpt X i ω = z) ≤ A * exp (-c*i)) :
    PrefixTests μ X f := by
  have hr' : 0 < r := by linarith
  let b (i : ℕ) := A^r⁻¹ * exp (-(c*r⁻¹)*i)
  obtain ⟨k,δ,L,p,s,e,d,hδ,hp,hs,hpar⟩ := exp_parameters (r:=b)
    hfirst (rpow_nonneg (sq_nonneg C) r⁻¹) (rpow_nonneg hA r⁻¹) (by positivity : 0 < c*r⁻¹)
    (fun _ => le_rfl)
  have hk := (hpar 0).block
  refine ⟨2*k,δ,s*p/16,1 + Fintype.card Ω * (2*k:ℕ),by omega,hδ,by positivity,
    by positivity,?_⟩
  intro t ht
  obtain ⟨E,hE,hall⟩ := test_set X y hk t
  refine ⟨E,hE,?_⟩
  intro m hm u
  have hvar (j i : ℕ) (hi : j+i < m) :
      (onPaths μ m).avg (fun ω => energy μ X f y (seg (walk X ω) j (j+i)))
        ≤ (C^2)^r⁻¹ * b i := by
    have hh (z : G) : (μ.iid (Fin m)).pr (fun ω => seg (walk X ω) j (j+i) = z)
        ≤ A * exp (-c*i) := by
      rw [block_law μ X (show j ≤ j+i by omega) hi.le (fun x => x = z),
        Nat.add_sub_cancel_left]
      exact hatom _ _
    have hx := variance_power μ X f y hr hC.double m j i (by positivity) hh
    have he : 0 ≤ (onPaths μ m).avg
        (fun ω => energy μ X f y (seg (walk X ω) j (j+i))) :=
      avg_nonneg _ (fun ω => sum_nonneg (fun x _ => mul_nonneg (μ.pos x) (sq_nonneg _)))
    have hh' := rpow_le_rpow (rpow_nonneg he r) hx (inv_pos.mpr hr').le
    rw [rpow_rpow_inv he hr'.ne',mul_rpow (sq_nonneg _) (by positivity),
      mul_rpow hA (by positivity),←exp_mul] at hh'
    rwa [show -c * (i:ℝ) * r⁻¹ = -(c*r⁻¹) * i by ring] at hh'
  have M := weighted_moments μ X f y hmean le_rfl hvar
  have hm' := M.many (hpar m) (target X f y u) (known_target μ X f y u)
    (starts (2*k*t) k) (fun _ hj => (starts_bound hj).1.trans hm)
    (fun _ hi _ hj => starts_sep hi hj)
  rw [onPaths_prob,starts_card hk,Nat.mul_div_cancel_left _ (by omega : 0 < 2*k),
    show -(s*p*t/16) = -(s*p/16)*t by ring] at hm'
  refine le_trans ((μ.iid (Fin m)).mono ?_) hm'
  intro ω hω
  rw [count_eq_card,filter_eq_empty_iff.mpr]
  · simp only [card_empty,Nat.cast_zero]
    positivity
  intro j hj h
  have hd := (shown_iff X f y u δ
    (le_trans (Nat.le_add_right _ _) ((starts_bound hj).1.trans hm)) ω).mp h
  exact hd.not_ge (hω _ (hall m hm j hj ω))

end
end GroupBetti.MW.Order
