-- group-betti/GroupBetti/ExponentialRisk.lean
import GroupBetti.Rates
import GroupBetti.ChainWordFree
import GroupBetti.ChainWordSequence

/-! # From a polynomial prefactor to exponential mixed girth and MIF -/
noncomputable section
namespace GroupBetti.MW
open Finset Overlap Real Filter
open scoped Classical
variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω}
    {step : Ω → G} {len : G → ℕ} {B : ℕ}

def Balls (len : G → ℕ) (B : ℕ) :=
  ∀ T : ℕ, ∃ A : Finset G, (∀ g, g ∈ A ↔ len g ≤ T) ∧ A.card ≤ B ^ (T+1)

/-- The coefficient length constraint applies to *each* coefficient.
Both the number of copies and the number of variable occurrences
can grow exponentially in the time. -/
def ExponentialRisk (μ : Law Ω) (step : Ω → G) (len : G → ℕ) :=
  ∃ α : ℝ, 0 < α ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ k M T : ℕ, (k:ℝ) ≤ exp (α*n) → (M:ℝ) ≤ exp (α*n) → (T:ℝ) ≤ α*n →
      ((μ.iid (Fin n)).iid (Fin k)).pr (fun ω =>
        ¬Avoid (fun i => walk step (ω i) n) {g | len g ≤ T} M) ≤ exp (-(c*n))

theorem PolynomialRisk.exponential_risk (h : PolynomialRisk μ step len 1)
    (hB : 1 ≤ B) (hb : Balls len B) : ExponentialRisk μ step len := by
  obtain ⟨C,R,d,hC,hR,hr⟩ := h
  obtain ⟨α,hα,c,hc,h⟩ := scale d hC.le hR (show (1:ℝ) ≤ B by exact_mod_cast hB)
  refine ⟨α,hα,c,hc,?_⟩
  filter_upwards [hr,h] with n hn hn'
  intro k M T hk hM hT
  obtain ⟨A,hA,hA'⟩ := hb T
  have he : {g | len g ≤ T} = (A : Set G) := Set.ext fun x => (hA x).symm
  rw [he]
  have h0 := hn k M T A (fun x hx => (hA x).mp hx)
  rw [Real.rpow_one] at h0
  exact h0.trans (hn' _ _ _ _ hk hM (by exact_mod_cast hA') hT)


theorem ExponentialRisk.exists_avoid (h : ExponentialRisk μ step len) (A : Finset G) (k M : ℕ) :
    ∃ X : Fin k → G, Avoid X A M := by
  obtain ⟨α,hα,c,hc,h⟩ := h
  let T := A.sup len
  obtain ⟨N,hN⟩ := exists_nat_gt (((k:ℝ)+M+T)/α)
  obtain ⟨n,hn,hn',hn0⟩ := (h.and ((eventually_ge_atTop N).and (eventually_ge_atTop 1))).exists
  have hh : (k:ℝ)+M+T < α*n := by
    rw [mul_comm]; exact (div_lt_iff₀ hα).mp (hN.trans_le (Nat.cast_le.mpr hn'))
  have hne := hn k M T (by linarith [add_one_le_exp (α*n)])
    (by linarith [add_one_le_exp (α*n)]) (by linarith)
  have hc' : exp (-(c*n)) < 1 := exp_lt_one_iff.mpr (by
    have : (0:ℝ) < n := Nat.cast_pos.mpr hn0; exact neg_lt_zero.mpr (by positivity))
  have hr : walkRisk μ step n (Fin k) A M < 1 := by
    refine lt_of_le_of_lt ?_ (hne.trans_lt hc')
    apply Law.mono
    exact fun ω hw ha => hw (ha.mono (fun x hx => Finset.le_sup (f := len) hx) le_rfl)
  obtain ⟨ω,hω⟩ := risk_lt_one hr
  exact ⟨_,hω⟩

theorem Avoid.reindex {I J : Type*} {X : I → G} {A : Set G} {M : ℕ}
    (h : Avoid X A M) (e : J ↪ I) : Avoid (X ∘ e) A M := by
  intro w z he hm hr ha hz
  let u : Letter G J → Letter G I := fun x => (x.1,e x.2.1,x.2.2)
  have hv : (w.map u).IsChain Linked := by
    rw [List.isChain_map]
    exact hr.imp fun a b hab => by simpa [Linked,u] using hab
  have hw := h (w.map u) z (by simpa) (by simpa) hv (by
    intro x hx
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp hx
    exact ha _ ha') hz
  unfold read at *
  rw [List.map_map] at hw
  exact hw

theorem ExponentialRisk.finite_avoid (h : ExponentialRisk μ step len) (I : Type*) [Fintype I]
    (A : Finset G) (M : ℕ) : ∃ X : I → G, Avoid X A M := by
  obtain ⟨X,hX⟩ := h.exists_avoid A (Fintype.card I) M
  exact ⟨_,hX.reindex (Fintype.equivFin I).toEmbedding⟩

theorem ExponentialRisk.mif (h : ExponentialRisk μ step len) : Mixed.MIF G :=
  Mixed.mif_of_avoid fun A _ M => h.finite_avoid Unit A M

end GroupBetti.MW
