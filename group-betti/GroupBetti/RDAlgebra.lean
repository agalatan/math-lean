-- group-betti/GroupBetti/RDAlgebra.lean
import GroupBetti.Avoidance
import GroupBetti.RDBase

/-! # Exact algebra of finite sums under substitution

We group terms with coincident products in the source before applying
the homomorphism. This lets a single support and a single coefficient
function work simultaneously in the source and the target. -/
noncomputable section
namespace GroupBetti.MW.RD
open MW.VN Finset
open scoped Classical ComplexInnerProductSpace
variable {D G I : Type*} [Group D] [Group G]

theorem eval_image (φ : D →* G) (T : Finset I) (a : I → D) (f : I → ℂ) :
    eval φ (T.image a) (fun d => ∑ i ∈ T with a i = d, f i) =
      ∑ i ∈ T, f i • lhs (φ (a i)) := by
  apply sum_image'
  intro i _
  refine Eq.trans (Finset.sum_smul (s := T.filter (fun j => a j = a i)) (f := f) (x := lhs (φ (a i)))) ?_
  apply sum_congr rfl
  intro j hj
  rw [(mem_filter.mp hj).2]

theorem RapidDecay.eval {len : G → ℕ} {C s : ℝ} (hRD : RapidDecay len C s)
    (φ : D →* G) (T : Finset D) (f : D → ℂ) {R : ℕ} (hr : ∀ x ∈ T, len (φ x) ≤ R) :
    ‖eval φ T f‖ ≤ C*(1+(R:ℝ))^s * ‖vec (eval φ T f)‖ := by
  have he : MW.RD.eval (MonoidHom.id G) (T.image φ) (fun d => ∑ i ∈ T with φ i = d, f i) =
      MW.RD.eval φ T f := eval_image (MonoidHom.id G) T φ f
  rw [← he]
  apply hRD
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact hr _ hy

private theorem triple (φ : D →* G) (T U : Finset D) (f h : D → ℂ) :
    (star (eval φ T f) * eval φ T f) * eval φ U h =
      ∑ p ∈ (T ×ˢ T) ×ˢ U, (star (f p.1.1) * f p.1.2 * h p.2) •
        lhs (φ (p.1.1⁻¹ * p.1.2 * p.2)) := by
  unfold eval
  erw [star_sum T (fun x => f x • lhs (φ x))]
  rw [Finset.sum_mul,Finset.sum_mul,sum_product,sum_product]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum T,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [map_mul,map_inv,star_smul,lhs_star]
  have he (r s : ℂ) (A B : Op G) : (r • A) * (s • B) = (r*s) • (A*B) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [mul_apply_eq_comp,_root_.smul_apply,map_smul,smul_smul]
    rw [mul_comm s r]
  rw [he,he,lhs_mul,lhs_mul]

theorem power_eval {dlen : D → ℕ} (hd : Length dlen) (T : Finset D) (f : D → ℂ)
    {m : ℕ} (hm : ∀ x ∈ T, dlen x ≤ m) (j : ℕ) (φ : D →* G) :
    ∃ U : Finset D, ∃ h : D → ℂ, (∀ x ∈ U, dlen x ≤ 2*j*m) ∧
      (star (eval (MonoidHom.id D) T f) * eval (MonoidHom.id D) T f)^j =
        eval (MonoidHom.id D) U h ∧
      (star (eval φ T f) * eval φ T f)^j = eval φ U h := by
  induction j with
  | zero =>
    refine ⟨{1}, fun _ => 1, ?_, ?_, ?_⟩ <;> simp [eval,lhs_one,hd.one]
  | succ j ih =>
    obtain ⟨U,h,hU,h1,h2⟩ := ih
    let a (p : (D × D) × D) := p.1.1⁻¹ * p.1.2 * p.2
    let b (p : (D × D) × D) := star (f p.1.1) * f p.1.2 * h p.2
    let W := (T ×ˢ T) ×ˢ U
    refine ⟨W.image a, fun d => ∑ i ∈ W with a i = d, b i, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨⟨u,v⟩,w⟩,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨huv,hw⟩ := mem_product.mp hp
      obtain ⟨hu,hv⟩ := mem_product.mp huv
      calc
        _ ≤ dlen (u⁻¹*v) + dlen w := hd.mul _ _
        _ ≤ dlen u⁻¹ + dlen v + dlen w := Nat.add_le_add_right (hd.mul _ _) _
        _ ≤ m + m + 2*j*m := by rw [hd.inv]; exact Nat.add_le_add (Nat.add_le_add
              (hm _ hu) (hm _ hv)) (hU _ hw)
        _ = _ := by ring
    · rw [pow_succ',h1, triple]
      exact (eval_image _ W a b).symm
    · rw [pow_succ',h2, triple]
      exact (eval_image _ W a b).symm

end GroupBetti.MW.RD
