-- group-betti/GroupBetti/ISR.lean
import GroupBetti.Separating
import GroupBetti.VApprox
import GroupBetti.VSupport
import GroupBetti.VProjection
import GroupBetti.VRectangle

/-! # Relative invariant subalgebra rigidity in the standard representation -/
noncomputable section
namespace MW.VN
open Filter Finset Fourier
open scoped Classical Topology lp InnerProductSpace
variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
variable {G : Type*} [Group G] {K : Subgroup G} {N : VonNeumannAlgebra (V G)}

theorem extract_zero [K.Normal] (hs : Standard N) (hK : Stable K N)
    {k : G} (hk : k ∈ K) (hk' : k ≠ 1) {t : ι → G} (ht : Separates t)
    {a : Op G} (ha : a ∈ N) (ha0 : vec a 1 = 0) {g : G} (hg : g ≠ 1)
    (hag : vec a g ≠ 0) : lhs g ∈ N := by
  let u (n : ι) := Fourier.conj (t n) k
  let w (n : ι) := pair (u n) g g
  have hu (n : ι) : u n ∈ K := Subgroup.Normal.conj_mem k hk (t n)
  have hw (n : ι) : w n ∈ K := by
    have h := Subgroup.Normal.conj_mem (u n)⁻¹ (K.inv_mem (hu n)) g
    simpa [w,pair,Fourier.conj,mul_assoc] using K.mul_mem (hu n) h
  choose b hb hb1 hi horth using fun n => project hs hK (hw n)
  have htr : ∀ ε : ℝ, 0 < ε → ∃ E F : Finset G, g ∈ E ∧ g ∈ F ∧
      ∀ n, ‖∑ p ∈ E ×ˢ F, term (vec a) (b n) (u n) g p‖ ≤ ε := by
    intro ε hε
    obtain ⟨E,F,hE,hF,hEF⟩ := rectangle_close (hs _ ha) g (ε:=ε/2) (by positivity)
    refine ⟨E,F,hE,hF,fun n => ?_⟩
    rw [rect_matrix]
    have hz : inner ℂ (vec (translate (u n) a * star a)) (b n - e (w n)) = 0 :=
      inner_eq_zero_symm.mpr (horth n _ (vec_mem (N.mul_mem (hK _ (hu n) _ ha) (show star a ∈ N from star_mem ha))))

    rw [← sub_zero (inner ℂ _ _), ← hz, ← inner_sub_left]
    have h2 : ‖b n - e (w n)‖ ≤ 2 := (norm_sub_le _ _).trans (by
      rw [e_norm]; linarith [hb1 n])
    refine (norm_inner_le_norm _ _).trans ?_
    exact (mul_le_mul (hEF (u n)).le h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hh := (rectangle_extraction (u:=u) (b:=fun n x => b n x) hk hk' ht
    (fun _ => rfl) hg (energy (vec a)) hag (fun n => bessel (hb1 n)) hi ha0 htr).2
  choose v hv hv1 hv2 using fun n => matrix_fourier hs hK (hu n) ha (hb n)
  have hm : vec a g • e g ∈ space N := by
    refine mem_of_coordinates (columns N).isClosed_topologicalClosure hv
      (C:=‖a‖) (fun n => (hv1 n).trans (mul_le_of_le_one_right (norm_nonneg _) (hb1 n))) ?_
    intro x
    simp only [hv2, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e_apply, mul_ite, mul_one, mul_zero]
    exact hh x
  apply (lhs_mem_iff hs g).mpr
  simpa [smul_smul,hag] using (space N).smul_mem (vec a g)⁻¹ hm


theorem extract [K.Normal] (hs : Standard N) (hK : Stable K N)
    {k : G} (hk : k ∈ K) (hk' : k ≠ 1) {t : ι → G} (ht : Separates t)
    {a : Op G} (ha : a ∈ N) {g : G} (hag : vec a g ≠ 0) : lhs g ∈ N := by
  have h1 : lhs (1:G) ∈ N := by rw [lhs_one]; exact N.one_mem
  by_cases hg : g = 1
  · rw [hg]; exact h1
  let c := a - (vec a 1) • lhs 1
  have hc : c ∈ N := N.sub_mem ha (show (vec a 1) • lhs (1:G) ∈ N from N.toStarSubalgebra.toSubalgebra.smul_mem h1 _)
  have he (x : G) : vec c x = vec a x - vec a 1 * (if x = 1 then 1 else 0) := by
    change (vec a - (vec a 1) • vec (lhs (1:G))) x = _
    rw [vec_lhs,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,e_apply,smul_eq_mul]
  exact extract_zero hs hK hk hk' ht hc (by simp [he]) hg (by simpa [he,hg] using hag)


theorem rigidity [K.Normal] (hs : N ≤ groupVN (⊤ : Subgroup G)) (hK : Stable K N)
    (hne : K ≠ ⊥) {t : ι → G} (ht : Separates t) :
    ∃! H : Subgroup G, K ≤ Subgroup.normalizer (H : Set G) ∧ N = groupVN H := by
  have h : Standard N := fun a ha => standard_groupVN ⊤ a (hs ha)
  have hnon : ∃ k ∈ K, k ≠ 1 := by
    by_contra! h0
    exact hne (bot_unique (fun g hg => Subgroup.mem_bot.mpr (h0 g hg)))
  obtain ⟨k,hk,hk'⟩ := hnon
  let H : Subgroup G := {
    carrier := {g | lhs g ∈ N}
    one_mem' := by change lhs (1:G) ∈ N; rw [lhs_one]; exact N.one_mem
    mul_mem' := by
      intro g x hg hx
      change lhs (g*x) ∈ N
      rw [← lhs_mul]
      exact N.mul_mem hg hx
    inv_mem' := by
      intro x hx
      change lhs x⁻¹ ∈ N
      rw [← lhs_star]
      exact star_mem (show lhs x ∈ N from hx) }
  apply existsUnique_groupVN hK
  exact ⟨H,eq_groupVN h H (fun _ ha _ hg => extract h hK hk hk' ht ha hg) (fun _ hg => hg)⟩


open scoped ENNReal
open Burnside

theorem corollary14_lp [K.Normal] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) (hne : Nontrivial (ReducedLp G p))
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite)
    (hs : N ≤ groupVN (⊤ : Subgroup G)) (hK : Stable K N) (hk : K ≠ ⊥) :
    ∃! H : Subgroup G, K ≤ Subgroup.normalizer (H : Set G) ∧ N = groupVN H := by
  obtain ⟨t,ht⟩ := Fourier.net (G:=G) (fun A _ M =>
    ((hasLpClass_iff hp.le).mpr hne).avoid_icc hp hicc Unit A M)
  exact rigidity hs hK hk ht

theorem of_class [K.Normal] (hc : HasClass G)
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite)
    (hs : N ≤ groupVN (⊤ : Subgroup G)) (hK : Stable K N) (hk : K ≠ ⊥) :
    ∃! H : Subgroup G, K ≤ Subgroup.normalizer (H : Set G) ∧ N = groupVN H := by
  let e := (MulEquiv.ofBijective (FC.proj G) (FC.proj_bijective_of_icc hicc)).symm
  obtain ⟨t,ht⟩ := Fourier.net (G:=G) (fun A _ M =>
    avoid_of_embedding e.toMonoidHom e.injective A
      (fun x _ => e.surjective x) (fun B => hc.finite_avoid Unit B M))
  exact rigidity hs hK hk ht


theorem corollary14 [K.Normal] (hc : Nontrivial (ReducedH1 (regular G)))
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite)
    (hs : N ≤ groupVN (⊤ : Subgroup G)) (hK : Stable K N) (hk : K ≠ ⊥) :
    ∃! H : Subgroup G, K ≤ Subgroup.normalizer (H : Set G) ∧ N = groupVN H :=
  of_class (class_of_reduced hc) hicc hs hK hk

theorem corollary14_beta [K.Normal] [Group.FG G] (hc : 0 < betaOne G)
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite)
    (hs : N ≤ groupVN (⊤ : Subgroup G)) (hK : Stable K N) (hk : K ≠ ⊥) :
    ∃! H : Subgroup G, K ≤ Subgroup.normalizer (H : Set G) ∧ N = groupVN H :=
  of_class (class_of_beta hc) hicc hs hK hk

theorem full (hc : Nontrivial (ReducedH1 (regular G)))
    (hicc : ∀ g : G, g ≠ 1 → (FC.orbit g).Infinite)
    (hs : N ≤ groupVN (⊤ : Subgroup G)) (hK : Stable ⊤ N) :
    ∃! H : Subgroup G, H.Normal ∧ N = groupVN H := by
  have : Nontrivial G := by
    obtain ⟨b,hb,hb'⟩ := class_of_reduced hc
    by_contra! h
    apply hb'
    have hzero : b = 0 := funext (fun x => by
      rw [Subsingleton.elim x 1]; exact cocycle_one hb)
    rw [hzero]
    intro K ε hε
    exact ⟨0,fun g _ => by simpa using hε⟩
  simpa only [top_le_iff,Subgroup.normalizer_eq_top_iff] using
    (corollary14 hc hicc hs hK top_ne_bot)

end MW.VN
