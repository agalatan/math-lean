-- group-betti/GroupBetti/FourierSubgroup.lean
import GroupBetti.FourierTruncate
import GroupBetti.ExponentialRisk

/-! # A relative subgroup criterion for Fourier coefficient spaces
We work with the coefficient subspace of L²(N). The analytic interface is
explicit. In particular closure is only used for sequences bounded in ℓ².
The expectation identities are individual finite-section trace limits,
without a uniformity hypothesis in the group elements. -/
namespace GroupBetti.MW.Fourier
open Filter Finset
open scoped Classical Topology
noncomputable section

variable {G : Type*} [Group G]

/-- Hypotheses on the Fourier coefficient subspace, stripped of operator
algebra terminology. For L²(N), in the last field take b = E_N(w).
The vector `product a b u` represents b* u a u⁻¹. -/
structure CoefficientSpace (K : Subgroup G) (N : Submodule ℂ (G → ℂ)) : Prop where
  finite : ∀ a ∈ N, ∃ C, Energy a C
  closed : ∀ (v : ℕ → G → ℂ) (a : G → ℂ) (C : ℝ), (∀ n, v n ∈ N) →
    (∀ n, Energy (v n) C) → (∀ x, Tendsto (fun n => v n x) atTop (𝓝 (a x))) → a ∈ N
  one : delta 1 ∈ N
  mul : ∀ g h : G, delta g ∈ N → delta h ∈ N → delta (g*h) ∈ N
  inv : ∀ g : G, delta g ∈ N → delta g⁻¹ ∈ N
  stable : ∀ u ∈ K, ∀ g : G, delta g ∈ N → delta (conj u g) ∈ N
  projection : ∀ w ∈ K, ∃ b : G → ℂ, Contract b ∧ Invariant b w ∧
    ∀ u ∈ K, ∀ a ∈ N, product a b u ∈ N ∧ Orthogonal a b u w

variable {K : Subgroup G} {N : Submodule ℂ (G → ℂ)}

def CoefficientSpace.subgroup (hN : CoefficientSpace K N) : Subgroup G where
  carrier := {g | delta g ∈ N}
  mul_mem' := hN.mul _ _
  one_mem' := hN.one
  inv_mem' := hN.inv _

theorem CoefficientSpace.normalized (hN : CoefficientSpace K N) :
    K ≤ Subgroup.normalizer (hN.subgroup : Set G) := by
  intro u hu
  rw [Subgroup.mem_normalizer_iff]
  intro g
  constructor
  · exact hN.stable u hu g
  · intro hm
    change delta g ∈ N
    simpa [conj,mul_assoc] using hN.stable u⁻¹ (K.inv_mem hu) (u*g*u⁻¹) hm

theorem CoefficientSpace.extract [K.Normal] (hN : CoefficientSpace K N)
    {t : ℕ → G} (ht : Separates t) {k : G} (hk : k ∈ K) (hk' : k ≠ 1)
    {a : G → ℂ} (ha : a ∈ N) {g : G} (hag : a g ≠ 0) : delta g ∈ N := by
  by_cases hg : g = 1
  · rw [hg]; exact hN.one
  let c := a - (a 1) • delta 1
  have hc : c ∈ N := N.sub_mem ha (N.smul_mem _ hN.one)
  have hc0 : c 1 = 0 := by simp [c,delta]
  have hcg : c g ≠ 0 := by simpa [c,delta,hg] using hag
  obtain ⟨C,hC⟩ := hN.finite c hc
  let u (n : ℕ) := conj (t n) k
  let w (n : ℕ) := pair (u n) g g
  have hu (n : ℕ) : u n ∈ K := Subgroup.Normal.conj_mem k hk (t n)
  have hw (n : ℕ) : w n ∈ K := by
    have h := Subgroup.Normal.conj_mem (u n)⁻¹ (K.inv_mem (hu n)) g
    simpa [w,pair,conj,mul_assoc] using K.mul_mem (hu n) h
  choose b hb hi hp using fun n => hN.projection (w n) (hw n)
  have hv := uniform_truncation (u:=u) hg hC hc0 hb
    (fun n => (hp n _ (hu n) _ hc).2)
  have hh := (relative_extraction (u:=u) hk hk' ht (fun _ => rfl) hg hC hcg
    (fun n => (hb n).bessel) hi hv).2
  have hδ : c g • delta g ∈ N := by
    apply hN.closed (fun n => product c (b n) (u n)) _ C
      (fun n => (hp n _ (hu n) _ hc).1) (fun n => (hb n).product hC (u n))
    intro x
    simpa [delta,mul_ite] using hh x
  simpa [smul_smul,hcg] using N.smul_mem (c g)⁻¹ hδ

theorem CoefficientSpace.complete [Countable G] (hN : CoefficientSpace K N)
    {a : G → ℂ} {C : ℝ} (hc : Energy a C)
    (hs : ∀ g, a g ≠ 0 → delta g ∈ N) : a ∈ N := by
  obtain ⟨f,hf⟩ := exists_surjective_nat G
  let E (n : ℕ) := (range n).image f
  let v (n : ℕ) := ∑ x ∈ E n, a x • delta x
  have hv (n : ℕ) : v n ∈ N := by
    apply N.sum_mem
    intro x _
    by_cases hz : a x = 0
    · simp [hz]
    exact N.smul_mem _ (hs _ hz)
  have he (n : ℕ) (x : G) : v n x = if x ∈ E n then a x else 0 := by
    simp [v,Finset.sum_apply,delta,mul_ite]
  refine hN.closed v a C hv ?_ ?_
  · intro n F
    apply le_trans _ (hc F)
    apply sum_le_sum
    intro x _
    rw [he]
    split
    · exact le_rfl
    · simp
  · intro x
    obtain ⟨i,rfl⟩ := hf x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    rw [he,ite_eq_left (show f i ∈ E n from mem_image.mpr ⟨i,mem_range.mpr hn,rfl⟩)]

def supportSpace (Λ : Subgroup G) (a : G → ℂ) : Prop :=
  (∃ C, Energy a C) ∧ ∀ g, a g ≠ 0 → g ∈ Λ

theorem subgroup_criterion [Countable G] [K.Normal] (hN : CoefficientSpace K N)
    (hk : ∃ k ∈ K, k ≠ 1) {t : ℕ → G} (ht : Separates t) :
    ∃ Λ : Subgroup G, K ≤ Subgroup.normalizer (Λ : Set G) ∧
      ∀ a : G → ℂ, a ∈ N ↔ supportSpace Λ a := by
  obtain ⟨k,hk,hk'⟩ := hk
  refine ⟨hN.subgroup,hN.normalized, fun a => ⟨fun ha => ?_,fun hh => ?_⟩⟩
  · exact ⟨hN.finite a ha, fun _ hg => hN.extract ht hk hk' ha hg⟩
  · obtain ⟨⟨C,hC⟩,hs⟩ := hh
    exact hN.complete hC hs

theorem of_exponential_risk [Countable G] [K.Normal] {Ω : Type*} [Fintype Ω]
    {μ : Overlap.Law Ω} {step : Ω → G} {len : G → ℕ} (h : ExponentialRisk μ step len)
    (hN : CoefficientSpace K N) (hk : ∃ k ∈ K, k ≠ 1) :
    ∃ Λ : Subgroup G, K ≤ Subgroup.normalizer (Λ : Set G) ∧
      ∀ a : G → ℂ, a ∈ N ↔ supportSpace Λ a := by
  obtain ⟨t,ht⟩ := sequence (fun A _ M => h.finite_avoid Unit A M)
  exact subgroup_criterion hN hk ht

end
end GroupBetti.MW.Fourier
