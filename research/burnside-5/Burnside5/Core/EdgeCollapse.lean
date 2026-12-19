-- burnside-5/Burnside5/Core/EdgeCollapse.lean
import Burnside5.Core.ThreeTranslates

namespace Burnside5

/-! A difference of opposite translates detects commutation in a five-cycle. -/
namespace Burnside.Fibonacci
open Subgroup
variable {G : Type*} [Group G]

private theorem fold_norm {a b c d e : G}
    (H : Commute a (b⁻¹*e)) (K : Commute d (e⁻¹*c))
    (n : (a*b⁻¹)*(e*a⁻¹)*(d*e⁻¹)*(c*d⁻¹)*(b*c⁻¹) = 1) :
    Commute b c := by
  have P : (a*b⁻¹)*(e*a⁻¹) = b⁻¹*e := by
    calc
      _ = a*(b⁻¹*e)*a⁻¹ := by group
      _ = _ := by rw [H.eq,mul_inv_cancel_right]
  have Q : (d*e⁻¹)*(c*d⁻¹) = e⁻¹*c := by
    calc
      _ = d*(e⁻¹*c)*d⁻¹ := by group
      _ = _ := by rw [K.eq,mul_inv_cancel_right]
  rw [P,mul_assoc (b⁻¹*e),Q,mul_assoc b⁻¹ e,mul_inv_cancel_left] at n
  have f : c*b = b*c := by
    calc
      _ = b*(b⁻¹*c*(b*c⁻¹))*c := by group
      _ = _ := by rw [n,mul_one]
  exact f.symm

theorem opposite_edge (h : Five G) (a t : G) (H : Commute a ((cj a t)⁻¹ * cj a t⁻¹)) :
    Commute a (cj a t) := by
  let b := cj a t
  let c := cj a (t^2)
  let d := cj a (t^2)⁻¹
  let e := cj a t⁻¹
  have hf : t^3 = (t^2)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [←pow_add]; exact h t)
  have he : t^4 = t⁻¹ := eq_inv_of_mul_eq_one_left (by rw [←pow_succ]; exact h t)
  have q2 : t ^ (2:ℤ) = t*t := by rw [zpow_ofNat,pow_two]
  have q3 : t ^ (3:ℤ) = t*t*t := by rw [zpow_ofNat,pow_succ,pow_two]
  have K : Commute d (e⁻¹*c) := by
    have g := Triangle.cj_comm H (t^3)
    rw [show cj ((cj a t)⁻¹ * cj a t⁻¹) (t^3) =
        (cj a (t^4))⁻¹ * cj a (t^2) by
          unfold cj; simp only [pow_succ,pow_zero,one_mul]; group; simp only [q2,mul_assoc], he,hf] at g
    exact g
  let u := a*b⁻¹
  have norm : u * cj u t⁻¹ * cj u (t^2)⁻¹ * cj u (t^2) * cj u t = 1 := by
    have q : u * cj u t⁻¹ * cj u (t^2)⁻¹ * cj u (t^3)⁻¹ * cj u (t^4)⁻¹ = 1 := by
      calc
        _ = (u*t)^5*(t^5)⁻¹ := by
          unfold cj; simp only [pow_succ,pow_zero,one_mul]; group
        _ = 1 := by rw [h,h,inv_one,one_mul]
    rwa [hf,he,inv_inv,inv_inv] at q
  have v1 : cj u t⁻¹ = e*a⁻¹ := by unfold u e b cj; group
  have v2 : cj u (t^2)⁻¹ = d*e⁻¹ := by unfold u b d e cj; rw [pow_two]; group
  have v3 : cj u (t^2) = c*d⁻¹ := by
    unfold u b c d
    conv => rhs; rhs; rw [← hf]
    unfold cj
    simp only [pow_succ,pow_zero,one_mul]
    group
    simp only [q3,mul_assoc]
  have v4 : cj u t = b*c⁻¹ := by unfold u b c cj; rw [pow_two]; group; simp only [q2,mul_assoc]
  rw [v1,v2,v3,v4] at norm
  have R := Triangle.cj_comm (fold_norm H K norm) t⁻¹
  change Commute (cj (cj a t) t⁻¹) (cj (cj a (t^2)) t⁻¹) at R
  rwa [show cj (cj a t) t⁻¹ = a by unfold cj; group,
       show cj (cj a (t^2)) t⁻¹ = cj a t by unfold cj; rw [pow_two]; group] at R

private theorem row_abelian (h : Five G) {a t u v : G} (H : Commute a (cj a t))
    (hu : u ∈ Normalizer.N t a) (hv : v ∈ Normalizer.N t a) : Commute u v := by
  let M := Normalizer.N t a
  let : CommGroup M := Group.commGroupOfCenterEqTop
    (center_eq_top_iff.mpr (commuting_row h H))
  exact congrArg Subtype.val (mul_comm (⟨u,hu⟩ : M) (⟨v,hv⟩ : M))


private theorem mod_power (h : Five G) (t : G) (n : ℕ) : t^(n%5) = t^n := by
  calc
    _ = t^(n%5) * (t^5)^(n/5) := by rw [h,one_pow,mul_one]
    _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

private theorem between (h : Five G) {a t : G} (H : Commute a (cj a t)) (k : ℕ) :
    Commute a (cj a (t^k)) := by
  apply row_abelian h H (subset_closure (by simp))
  rw [← mod_power h t k]
  have hk := Nat.mod_lt k (by decide : 0 < 5)
  generalize k % 5 = j at *
  apply subset_closure
  interval_cases j <;> simp [Normalizer.b,Normalizer.c,Normalizer.f,Normalizer.e,cj]

private theorem primitive (h : Five G) {a t : G} (i : ℕ) (nz : i%5 ≠ 0)
    (H : Commute a (cj a (t^i))) : Commute a (cj a t) := by
  have inv : ∀ u : Fin 5, u.val ≠ 0 → ∃ j : Fin 5, u.val * j.val % 5 = 1 := by decide
  obtain ⟨j,hj⟩ := inv ⟨i%5,Nat.mod_lt _ (by decide)⟩ nz
  change i%5 * j.val % 5 = 1 at hj
  rw [← mod_power h t i] at H
  have g := between h H j.val
  rwa [← pow_mul,← mod_power h t,hj,pow_one] at g

private theorem forward (h : Five G) (a t : G) (i j : ℕ) (nz : i%5 ≠ 0)
    (casework : j%5 = 0 ∨ (i+j)%5 = 0 ∨ j%5 = i*2%5)
    (H : Commute a ((cj a (t^i))⁻¹ * cj a (t^j))) : Commute a (cj a t) := by
  apply primitive h i nz
  rcases casework with k|k|k
  · rw [← mod_power h t j,k,pow_zero,show cj a 1 = a by simp [cj]] at H
    simpa only [mul_inv_cancel_right,inv_inv] using (H.mul_right (Commute.refl a).inv_right).inv_right
  · have e : t^j = (t^i)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← pow_add,← mod_power h t,k,pow_zero]
    rw [e] at H
    exact opposite_edge h a _ H
  · rw [← mod_power h t j,k,mod_power h, pow_mul] at H
    exact primitive h 2 (by decide) (Orbit.consecutive_edge h a (t^i) H)

/-- Coincidence between any two translates acting by left conjugation on their seed. -/
theorem difference_iff (h : Five G) (a t : G) (i j : ℕ) (ne : i%5 ≠ j%5) :
    Commute a ((cj a (t^i))⁻¹ * cj a (t^j)) ↔ Commute a (cj a t) := by
  refine ⟨fun H => ?_,fun H => (between h H i).inv_right.mul_right (between h H j)⟩
  have f : (i%5 ≠ 0 ∧ (j%5 = 0 ∨ (i+j)%5 = 0 ∨ j%5 = i*2%5)) ∨
      (j%5 ≠ 0 ∧ (i%5 = 0 ∨ (j+i)%5 = 0 ∨ i%5 = j*2%5)) := by
    have chk : ∀ i j : Fin 5, i.val ≠ j.val →
        (i.val ≠ 0 ∧ (j.val = 0 ∨ (i.val+j.val)%5 = 0 ∨ j.val = i.val*2%5)) ∨
        (j.val ≠ 0 ∧ (i.val = 0 ∨ (j.val+i.val)%5 = 0 ∨ i.val = j.val*2%5)) := by decide
    have e := chk ⟨i%5,Nat.mod_lt _ (by decide)⟩ ⟨j%5,Nat.mod_lt _ (by decide)⟩ ne
    simpa only [← Nat.add_mod, Nat.mod_mul_mod] using e
  rcases f with ⟨p,q⟩|⟨p,q⟩
  · exact forward h a t i j p q H
  · exact forward h a t j i p q (by simpa only [mul_inv_rev,inv_inv] using H.inv_right)

theorem shifted_edge_iff (h : Five G) (a t : G) (i : ℕ) :
    Commute a (cj (cm a t) (t^i)) ↔ Commute a (cj a t) := by
  have E : cj (cm a t) (t^i) = (cj a (t^i))⁻¹ * cj a (t^(i+1)) := by
    rw [pow_succ',cm]
    unfold cj
    group
  rw [E]
  exact difference_iff h a t i (i+1) (by omega)

end Burnside.Fibonacci
end Burnside5
