-- codex-8e3d, #550
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

/-! Midpoint descent. The partner subgroup, the normality of its
intersection with a translate, and adjacent-pair descent are hypotheses. -/

namespace PartnerMidpoint

variable {G : Type*} [Group G]

def cj (a b : G) : G := b⁻¹ * a * b
def mid (u v : G) : G := (u * v⁻¹)^2 * u

theorem recover (five : ∀ a : G, a ^ 5 = 1) (u v : G) :
    mid u v * u⁻¹ * mid u v = v := by
  calc
    _ = (u * v⁻¹)^5 * v := by unfold mid; rw [show (5 : ℕ) = 4+1 from rfl, pow_succ (u * v⁻¹) 4]; group
    _ = v := by rw [five, one_mul]

theorem transfer (m n u x : G) (eq : m * u⁻¹ * m = n * (cj u x)⁻¹ * n) :
    cj (x * n * m⁻¹) u = x * n⁻¹ * m := by
  calc
    _ = x * n⁻¹ * (n * (cj u x)⁻¹ * n) * m⁻¹ * u := by unfold cj; group
    _ = x * n⁻¹ * m := by rw [← eq]; group

variable (H I : Subgroup G)
    (five : ∀ a : G, a ^ 5 = 1)
    (normal : ∀ z ∈ I, ∀ h ∈ H, cj z h ∈ I)

include five normal in
theorem unsquare (p q : G) (hq : q ∈ H) (h : p^2 * (q^2)⁻¹ ∈ I) :
    p * q⁻¹ ∈ I := by
  have hq' := H.inv_mem (H.pow_mem hq 2)
  have h₂ := I.mul_mem h (normal _ h _ hq')
  have h₃ := I.mul_mem h (normal _ h₂ _ hq')
  convert h₃ using 1
  calc
    _ = (p^5 * p) * (q^5 * q)⁻¹ := by simp only [five, one_mul]
    _ = _ := by unfold cj; group

include five normal in
theorem endpoints (x u v : G) (hx : x ∈ H)
    (pull : ∀ z ∈ H, cj z u ∈ H → z ∈ I)
    (step : ∀ z ∈ I, cj z u ∈ I)
    (adj : x ∈ I → u ∈ H)
    (hit : mid u v ∈ H) (next : mid (cj u x) v ∈ H) :
    u ∈ H ∧ v ∈ H := by
  let m := mid u v
  let n := mid (cj u x) v
  have eq : m * u⁻¹ * m = n * (cj u x)⁻¹ * n :=
    (recover five u v).trans (recover five (cj u x) v).symm
  have e := transfer m n u x eq
  have h₁ : x * n * m⁻¹ ∈ I := by
    refine pull _ (H.mul_mem (H.mul_mem hx next) (H.inv_mem hit)) ?_
    rw [e]
    exact H.mul_mem (H.mul_mem hx (H.inv_mem next)) hit
  have h₂ := step _ h₁
  rw [e] at h₂
  have h₃ : (x * n)^2 * (n^2)⁻¹ ∈ I := by
    convert I.mul_mem h₁ (normal _ h₂ _ (H.inv_mem hit)) using 1
    unfold cj m
    rw [pow_two (x * n)]
    group
  have h₄ := unsquare H I five normal (x * n) n next h₃
  rw [mul_inv_cancel_right] at h₄
  have hu := adj h₄
  have hv := H.mul_mem (H.mul_mem hit (H.inv_mem hu)) hit
  rw [recover five] at hv
  exact ⟨hu, hv⟩

#print axioms recover
#print axioms transfer
#print axioms unsquare
#print axioms endpoints

end PartnerMidpoint
