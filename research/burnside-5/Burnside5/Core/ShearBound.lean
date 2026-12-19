-- burnside-5/Burnside5/Core/ShearBound.lean
import Burnside5.Core.OuterShear

namespace Burnside5

/-! A shear realized by conjugation forces at most four independent
base-five coordinates in the marked subgroup. -/
namespace Burnside.ShearRestriction
open Subgroup
set_option maxHeartbeats 1500000
variable {G : Type} [Group G] {a b : G}

private theorem row_difference {M : Type} [CommGroup M] (p q r u v : M)
    (norm : p*q*r*u*v = 1) (hu : u^5 = 1) :
    v⁻¹*u = (q⁻¹*p) * (r⁻¹*q)^2 * (u⁻¹*r)^3 := by
  have E : v⁻¹ = p*q*r*u := (eq_inv_of_mul_eq_one_left norm).symm
  have U : (u⁻¹)^3 = u*u := by
    rw [inv_pow,inv_eq_iff_mul_eq_one,← pow_two,← pow_add]
    exact hu
  calc
    v⁻¹*u = p*q*r*(u⁻¹)^3 := by rw [U,E,mul_assoc (p*q*r)]
    _ = p*q*r*(u⁻¹)^3 * (q⁻¹*q) * (r⁻¹*r) * (r⁻¹*r) := by simp
    _ = _ := by simp only [pow_succ,pow_zero,one_mul]; ac_rfl

private theorem normal_forms {M : Type} [CommGroup M] (h : Five G)
    (a : G) (f : M →* G) (B C D : M)
    (e1 : cj (f B) a = f C) (e2 : cj (f C) a = f D)
    (e3 : cj (f D) a = f (B*C^2*D^3)) :
    Nat.card (closure ({a,f B} : Set G)) ≤ 5^4 := by
  let P (x : G) := ∃ i j k l : ℕ, x = a^i * f (B^j * C^k * D^l)
  let A := (MulAut.conj a⁻¹).toMonoidHom.comp f
  have E (w : M) : A w = cj (f w) a := by simp [A,cj]
  have step (x z : G) (hz : z ∈ ({a,f B} : Set G)) (hx : P x) : P (x*z) := by
    obtain ⟨i,j,k,l,rfl⟩ := hx
    rcases (show z = a ∨ z = f B by simpa using hz) with hz1|hz1 <;> subst z
    · refine ⟨i+1,l,j+2*l,k+3*l,?_⟩
      calc
        _ = a^(i+1) * A (B^j * C^k * D^l) := by rw [E,pow_succ]; unfold cj; group
        _ = a^(i+1) * f (C^j * D^k * (B*C^2*D^3)^l) := by
          simp only [map_mul A,map_pow A,E,e1,e2,e3,map_mul f,map_pow f]
        _ = _ := by
          rw [pow_add C,pow_add D,pow_mul C,pow_mul D,mul_pow,mul_pow]
          apply congrArg (fun w => a^(i+1) * f w)
          simp only [mul_assoc,mul_left_comm]
    · refine ⟨i,j+1,k,l,?_⟩
      rw [mul_assoc,← map_mul,pow_succ]
      ac_rfl
  have forms (x : G) (hx : x ∈ closure ({a,f B} : Set G)) : P x := by
    induction hx using Subgroup.closure_induction_right with
    | one => exact ⟨0,0,0,0,by simp⟩
    | mul_right x _ z hz ih => exact step x z hz ih
    | mul_inv_cancel x _ z hz ih =>
      have q : z⁻¹ = z^4 := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ,h])).symm
      rw [q,show x*z^4=x*z*z*z*z by simp only [pow_succ,pow_zero,one_mul,mul_assoc]]
      exact step _ _ hz (step _ _ hz (step _ _ hz (step _ _ hz ih)))
  let R (t : Fin 5 × Fin 5 × Fin 5 × Fin 5) : G :=
    a^t.1.val * f (B^t.2.1.val * C^t.2.2.1.val * D^t.2.2.2.val)
  have reduce (g : G) (i : ℕ) : g^(i%5) = g^i := by
    calc
      _ = g^(i%5+5*(i/5)) := by rw [pow_add,pow_mul,h,one_pow,mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  have incl : (closure ({a,f B} : Set G) : Set G) ⊆ Set.range R := by
    intro x hx
    obtain ⟨i,j,k,l,rfl⟩ := forms x hx
    let r (n : ℕ) : Fin 5 := ⟨n%5,Nat.mod_lt _ (by decide)⟩
    exact ⟨(r i,r j,r k,r l),by simp only [R,r,map_mul,map_pow,reduce]⟩
  let : Finite (Set.range R) := Set.finite_range R
  have t := Nat.card_le_card_of_injective (Set.inclusion incl) (Set.inclusion_injective incl)
  have s := Nat.card_le_card_of_surjective (Set.rangeFactorization R) Set.rangeFactorization_surjective
  apply t.trans
  simp only [Nat.card_prod,Nat.card_fin] at s
  exact s.trans (by decide)

theorem card_of_inner (h : Five G) (s : G) (ha : cj a s = a*b) (hb : cj b s = b) :
    Nat.card (closure ({a,b} : Set G)) ≤ 5^4 := by
  have E : cj s a = s*b⁻¹ := by
    have e : b = a⁻¹ * cj a s := by rw [ha]; group
    rw [e,cj,cj]
    group
  have e : Commute s b := by
    change s * b = b * s
    calc
      _ = s * cj b s := congrArg (s * ·) hb.symm
      _ = _ := by unfold cj; group
  let M := Normalizer.N a s
  have ab : IsMulCommutative M := Fibonacci.commuting_row h (x := a) (y := s)
    (by rw [E]; exact (Commute.refl s).mul_right e.inv_right)
  let : CommGroup M := Group.commGroupOfCenterEqTop (center_eq_top_iff.mpr ab)
  let p : M := ⟨s,subset_closure (by simp)⟩
  let q : M := ⟨Normalizer.b a s,subset_closure (by simp)⟩
  let r : M := ⟨Normalizer.c a s,subset_closure (by simp)⟩
  let u : M := ⟨Normalizer.f a s,subset_closure (by simp)⟩
  let v : M := ⟨Normalizer.e a s,subset_closure (by simp)⟩
  have n : p*q*r*u*v = 1 := by
    apply Subtype.ext
    change s * cj s a * cj s (a^2) * cj s (a^3) * cj s (a^4) = 1
    calc
      _ = (s*a⁻¹)^5*a^5 := by unfold cj; simp only [pow_succ,pow_zero,one_mul]; group
      _ = 1 := by rw [h,h,one_mul]
  have base : b = M.subtype (q⁻¹*p) := by
    change b = (cj s a)⁻¹*s
    rw [E]; group
  rw [base]
  apply normal_forms h a M.subtype (q⁻¹*p) (r⁻¹*q) (u⁻¹*r)
  · change cj ((cj s a)⁻¹*s) a = (cj s (a^2))⁻¹*cj s a
    unfold cj; simp only [pow_succ,pow_zero,one_mul]; group
  · change cj ((cj s (a^2))⁻¹*cj s a) a = (cj s (a^3))⁻¹*cj s (a^2)
    unfold cj; simp only [pow_succ,pow_zero,one_mul]; group
  · rw [← row_difference p q r u v n (Subtype.ext (h u.val))]
    change cj ((cj s (a^3))⁻¹*cj s (a^2)) a = (cj s (a^4))⁻¹*cj s (a^3)
    unfold cj; simp only [pow_succ,pow_zero,one_mul]; group

end Burnside.ShearRestriction

end Burnside5
