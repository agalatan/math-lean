-- Burnside5/Core/OldTable.lean
import Burnside5.Core.OldOrbit
import Burnside5.Core.Normalizer
import Burnside5.Core.SquareIndex

namespace Burnside5

/-!
Right-coset certificate for the older orbit subgroup. Every edge below is a proof
of membership in H, and all input words follow from the five-power law
and the four stated families. No decision procedure is trusted.
-/
namespace Burnside.Old
namespace Raw
open Burnside.Square.Certificate Subgroup
variable {G : Type*} [Group G]

private theorem recover {H : Subgroup G} {a b u v : G} (h : Edge H a u b)
    (k : u * v = 1) : Edge H b v a := by
  rw [eq_inv_of_mul_eq_one_right k]
  exact h.back

private theorem cover (five : Five G) (H : Subgroup G) (a b c f e : G)
    (r : Fin 25 → G) (base : r 0 = 1)
    (step : ∀ i, ∃ j k l m n, Edge H (r i) a (r j) ∧ Edge H (r i) b (r k) ∧
      Edge H (r i) c (r l) ∧ Edge H (r i) f (r m) ∧ Edge H (r i) e (r n)) :
    H.IsFiniteRelIndex (closure ({a,b,c,f,e} : Set G)) ∧
      H.relIndex (closure ({a,b,c,f,e} : Set G)) ≤ 25 := by
  let B := closure ({a,b,c,f,e} : Set G)
  have hm (g : G) (hg : g ∈ B) : Moves H r g := by
    induction hg using Subgroup.closure_induction with
    | mem z hz =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      intro i
      obtain ⟨j,k,l,m,n,hj,hk,hl,hm,hn⟩ := step i
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact ⟨j,hj⟩
      · exact ⟨k,hk⟩
      · exact ⟨l,hl⟩
      · exact ⟨m,hm⟩
      · exact ⟨n,hn⟩
    | one => exact fun i => ⟨i,Edge.same _ _⟩
    | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂
    | inv t _ ht =>
      have he : t⁻¹ = t*t*t*t := inv_eq_of_mul_eq_one_left (by
        simpa only [pow_succ, pow_zero, one_mul] using five t)
      rw [he]
      exact ((ht.mul ht).mul ht).mul ht
  rw [isFiniteRelIndex_iff_finiteIndex, finiteIndex_iff_finite_quotient]
  let Q := B ⧸ H.subgroupOf B
  have witness (q : Q) : ∃ i, (↑(r i)⁻¹ : G ⧸ H) = ↑((Quotient.out q : B).val) := by
    obtain ⟨i, hi⟩ := hm _ (B.inv_mem (Quotient.out q).property) 0
    rw [base] at hi
    exact ⟨i, by simpa only [inv_inv] using hi.done⟩
  let rep (q : Q) := Classical.choose (witness q)
  have key (q : Q) : (↑(r (rep q))⁻¹ : G ⧸ H) = ↑((Quotient.out q : B).val) :=
    Classical.choose_spec (witness q)
  have inj : Function.Injective rep := by
    intro u v huv
    have hu := key u
    rw [huv] at hu
    have eq : (↑(Quotient.out u : B) : Q) = ↑(Quotient.out v : B) := by
      apply QuotientGroup.eq.mpr
      have hv := hu.symm.trans (key v)
      rw [QuotientGroup.eq] at hv
      exact hv
    exact (Quotient.out_eq u).symm.trans (eq.trans (Quotient.out_eq v))
  have : Finite Q := Finite.of_injective rep inj
  refine ⟨this, ?_⟩
  simpa only [relIndex, index_eq_card, Nat.card_fin] using Nat.card_le_card_of_injective rep inj

private theorem norm (five : Five G) (a y : G) :
    a * cj a y * cj (cj a y) y * cj (cj (cj a y) y) y *
      cj (cj (cj (cj a y) y) y) y = 1 := by
  calc
    _ = (a*y⁻¹)^5*y^5 := by
      unfold cj; simp only [pow_succ, pow_zero, one_mul]; group
    _ = _ := by rw [five, five, one_mul]

private theorem cjpower0 (a y : G) : cj a (y^0) = a := by simp [cj]
private theorem cjpower1 (a y : G) : cj a (y^1) = cj a y := by rw [pow_one]
private theorem cjpower2 (a y : G) : cj a (y^2) = cj (cj a y) y := by unfold cj; simp only [pow_succ, pow_zero, one_mul]; group
private theorem cjpower3 (a y : G) : cj a (y^3) = cj (cj (cj a y) y) y := by unfold cj; simp only [pow_succ, pow_zero, one_mul]; group
private theorem cjpower4 (a y : G) : cj a (y^4) = cj (cj (cj (cj a y) y) y) y := by unfold cj; simp only [pow_succ, pow_zero, one_mul]; group

private theorem cjMul (a b y : G) : cj (a*b) y = cj a y * cj b y := by unfold cj; group
private theorem cjInv (a y : G) : cj a⁻¹ y = (cj a y)⁻¹ := by unfold cj; group

theorem powFour (five : Five G) (u : G) : u^4 = u⁻¹ := by
  apply eq_inv_of_mul_eq_one_left; rw [← pow_succ]; exact five u

private theorem powThree (five : Five G) (u : G) : u^3 = (u^2)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left; rw [← pow_add]; exact five u


def D (a b : G) := cj (a⁻¹*b) a
def K (a b : G) := a^2 * (a⁻¹*b) * D a b
def base (a b c : G) (m : ℕ) := b⁻¹ * cj c (b^m) * b⁻¹ * a
def ref (a b e : G) (m : ℕ) := cj (a⁻¹ * cj e (a^m)⁻¹ * a⁻¹ * b) (D a b)

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 8192 in
set_option linter.unusedSimpArgs false in
theorem table (five : Five G) (H : Subgroup G) (a b c f e y : G)
    (ha : cj a y=b) (hb : cj b y=c) (hc : cj c y=f) (hf : cj f y=e) (he : cj e y=a)
    (st : cm (a⁻¹*b) (D a b) ∈ H)
    (sa : ∀ m : ℕ, base a b c m ∈ H)
    (sb : ∀ m : ℕ, cj (base a⁻¹ b⁻¹ c⁻¹ m) (K a b) ∈ H)
    (sc : ∀ m : ℕ, ref a b e m ∈ H)
    (sd : ∀ m : ℕ, cj (ref a⁻¹ b⁻¹ e⁻¹ m) (K a b) ∈ H) :
    H.IsFiniteRelIndex (closure ({a,b,c,f,e} : Set G)) ∧
      H.relIndex (closure ({a,b,c,f,e} : Set G)) ≤ 25 := by
  have n0 : e⁻¹*a⁻¹*b⁻¹*c⁻¹*f⁻¹ = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e⁻¹) (y^(1:ℕ))
  have n1 : c⁻¹*b⁻¹*a⁻¹*e⁻¹*f⁻¹ = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c⁻¹) (y^(4:ℕ))
  have n2 : b⁻¹*b⁻¹*b⁻¹*b⁻¹*b⁻¹ = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b⁻¹) (y^(0:ℕ))
  have n3 : b*b*b*b*b = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b) (y^(0:ℕ))
  have n4 : c*b*a*e*f = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c) (y^(4:ℕ))
  have n5 : a⁻¹*a⁻¹*a⁻¹*a⁻¹*a⁻¹ = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a⁻¹) (y^(0:ℕ))
  have n6 : a⁻¹*c⁻¹*e⁻¹*b⁻¹*f⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a⁻¹) (y^(2:ℕ))
  have n7 : a*a*a*a*a = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a) (y^(0:ℕ))
  have n8 : e*a*b*c*f = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e) (y^(1:ℕ))
  have n9 : a*c*e*b*f = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a) (y^(2:ℕ))
  have n10 : e*c*a*f*b = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e) (y^(3:ℕ))
  have n11 : c⁻¹*c⁻¹*b⁻¹*b⁻¹*a⁻¹*a⁻¹*e⁻¹*e⁻¹*f⁻¹*f⁻¹ = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c⁻¹*c⁻¹) (y^(4:ℕ))
  have n12 : a⁻¹*f⁻¹*b⁻¹*e⁻¹*c⁻¹ = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a⁻¹) (y^(3:ℕ))
  have n13 : c*c*b*b*a*a*e*e*f*f = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c*c) (y^(4:ℕ))
  have n14 : e⁻¹*c⁻¹*a⁻¹*f⁻¹*b⁻¹ = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e⁻¹) (y^(3:ℕ))
  have n15 : a*f*b*e*c = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a) (y^(3:ℕ))
  have n16 : b⁻¹*f⁻¹*a⁻¹*c⁻¹*e⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b⁻¹) (y^(2:ℕ))
  have n17 : b*a*e*f*c = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b) (y^(4:ℕ))
  have n18 : c*e*b*f*a = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c) (y^(2:ℕ))
  have n19 : f*f*f*f*f = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f) (y^(0:ℕ))
  have n20 : c⁻¹*e⁻¹*b⁻¹*f⁻¹*a⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c⁻¹) (y^(2:ℕ))
  have n21 : f⁻¹*f⁻¹*f⁻¹*f⁻¹*f⁻¹ = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f⁻¹) (y^(0:ℕ))
  have n22 : a⁻¹*b⁻¹*c⁻¹*f⁻¹*e⁻¹ = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a⁻¹) (y^(1:ℕ))
  have n23 : b*f*a*c*e = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b) (y^(2:ℕ))
  have n24 : a*b*c*f*e = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a) (y^(1:ℕ))
  have n25 : b⁻¹*a⁻¹*e⁻¹*f⁻¹*c⁻¹ = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b⁻¹) (y^(4:ℕ))
  have n26 : f*c*b*a*e = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f) (y^(4:ℕ))
  have n27 : c*f*a*b*f*e*b*c*e*a = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c*f) (y^(3:ℕ))
  have n28 : f⁻¹*c⁻¹*b⁻¹*a⁻¹*e⁻¹ = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f⁻¹) (y^(4:ℕ))
  have n29 : c⁻¹*c⁻¹*c⁻¹*c⁻¹*c⁻¹ = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c⁻¹) (y^(0:ℕ))
  have n30 : c⁻¹*f⁻¹*a⁻¹*b⁻¹*f⁻¹*e⁻¹*b⁻¹*c⁻¹*e⁻¹*a⁻¹ = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c⁻¹*f⁻¹) (y^(3:ℕ))
  have n31 : a⁻¹*f*a⁻¹*f*a⁻¹*f*a⁻¹*f*a⁻¹*f = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a⁻¹*f) (y^(0:ℕ))
  have n32 : a*e*f*c*b = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a) (y^(4:ℕ))
  have n33 : c*f*e*a*b = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c) (y^(1:ℕ))
  have n34 : f*e*a*b*c = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f) (y^(1:ℕ))
  have n35 : e*f*b*a*f*c*a*e*c*b = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e*f) (y^(2:ℕ))
  have n36 : f⁻¹*e⁻¹*a⁻¹*b⁻¹*c⁻¹ = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f⁻¹) (y^(1:ℕ))
  have n37 : e⁻¹*f⁻¹*b⁻¹*a⁻¹*f⁻¹*c⁻¹*a⁻¹*e⁻¹*c⁻¹*b⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e⁻¹*f⁻¹) (y^(2:ℕ))
  have n38 : e⁻¹*e⁻¹*e⁻¹*e⁻¹*e⁻¹ = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e⁻¹) (y^(0:ℕ))
  have n39 : e⁻¹*b*c⁻¹*e*a⁻¹*c*f⁻¹*a*b⁻¹*f = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e⁻¹*b) (y^(3:ℕ))
  have n40 : f*b*e*c*a = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f) (y^(3:ℕ))
  have n41 : a*f*e*c*f*b*c*a*b*e = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a*f) (y^(4:ℕ))
  have n42 : f*a*c*e*b = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f) (y^(2:ℕ))
  have n43 : e*e*e*e*e = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e) (y^(0:ℕ))
  have n44 : f*c*c*b*b*a*a*e*e*f = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f*c) (y^(4:ℕ))
  have n46 : f⁻¹*b⁻¹*e⁻¹*c⁻¹*a⁻¹ = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f⁻¹) (y^(3:ℕ))
  have n47 : a⁻¹*f⁻¹*e⁻¹*c⁻¹*f⁻¹*b⁻¹*c⁻¹*a⁻¹*b⁻¹*e⁻¹ = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a⁻¹*f⁻¹) (y^(4:ℕ))
  have n48 : c⁻¹*f⁻¹*e⁻¹*a⁻¹*b⁻¹ = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c⁻¹) (y^(1:ℕ))
  have n49 : f⁻¹*a⁻¹*c⁻¹*e⁻¹*b⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f⁻¹) (y^(2:ℕ))
  have n50 : f⁻¹*c⁻¹*c⁻¹*b⁻¹*b⁻¹*a⁻¹*a⁻¹*e⁻¹*e⁻¹*f⁻¹ = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f⁻¹*c⁻¹) (y^(4:ℕ))
  have n51 : c⁻¹*a*e⁻¹*c*b⁻¹*e*f⁻¹*b*a⁻¹*f = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c⁻¹*a) (y^(2:ℕ))
  have n52 : c*c*c*c*c = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c) (y^(0:ℕ))
  have n53 : f*e*e*a*a*b*b*c*c*f = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f*e) (y^(1:ℕ))
  have n54 : b*e*c*a*f = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b) (y^(3:ℕ))
  have n55 : a*f⁻¹*b*e⁻¹*c*a⁻¹*f*b⁻¹*e*c⁻¹ = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a*f⁻¹) (y^(1:ℕ))
  have n56 : e*c⁻¹*b*e⁻¹*f*b⁻¹*a*f⁻¹*c*a⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e*c⁻¹) (y^(2:ℕ))
  have n57 : b*c⁻¹*f*e⁻¹*a*b⁻¹*c*f⁻¹*e*a⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b*c⁻¹) (y^(2:ℕ))
  have n59 : a⁻¹*c⁻¹*c⁻¹*e⁻¹*e⁻¹*b⁻¹*b⁻¹*f⁻¹*f⁻¹*a⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a⁻¹*c⁻¹) (y^(2:ℕ))
  have n60 : a⁻¹*e⁻¹*f⁻¹*c⁻¹*b⁻¹ = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a⁻¹) (y^(4:ℕ))
  have n61 : b⁻¹*c⁻¹*f⁻¹*e⁻¹*a⁻¹ = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b⁻¹) (y^(1:ℕ))
  have n62 : e⁻¹*a*e⁻¹*a*e⁻¹*a*e⁻¹*a*e⁻¹*a = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e⁻¹*a) (y^(0:ℕ))
  have n63 : f*f*a*a*c*c*e*e*b*b = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f*f) (y^(2:ℕ))
  have n64 : e⁻¹*b*f⁻¹*a*c⁻¹*e*b⁻¹*f*a⁻¹*c = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e⁻¹*b) (y^(4:ℕ))
  have n65 : a*e*e*f*f*c*c*b*b*a = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a*e) (y^(4:ℕ))
  have n66 : e*b*b*f*f*a*a*c*c*e = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e*b) (y^(2:ℕ))
  have n67 : a*e*c*b*e*f*b*a*f*c = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a*e) (y^(2:ℕ))
  have n68 : c*a*c*a*c*a*c*a*c*a = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c*a) (y^(0:ℕ))
  have n69 : a*c*f*a*b*f*e*b*c*e = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a*c) (y^(3:ℕ))
  have n70 : e⁻¹*e⁻¹*b⁻¹*b⁻¹*f⁻¹*f⁻¹*a⁻¹*a⁻¹*c⁻¹*c⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e⁻¹*e⁻¹) (y^(2:ℕ))
  have n71 : b⁻¹*a⁻¹*f⁻¹*c⁻¹*a⁻¹*e⁻¹*c⁻¹*b⁻¹*e⁻¹*f⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b⁻¹*a⁻¹) (y^(2:ℕ))
  have n73 : b⁻¹*e⁻¹*e⁻¹*c⁻¹*c⁻¹*a⁻¹*a⁻¹*f⁻¹*f⁻¹*b⁻¹ = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b⁻¹*e⁻¹) (y^(3:ℕ))
  have n74 : b⁻¹*c⁻¹*a⁻¹*b⁻¹*e⁻¹*a⁻¹*f⁻¹*e⁻¹*c⁻¹*f⁻¹ = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b⁻¹*c⁻¹) (y^(4:ℕ))
  have n75 : f*e⁻¹*a*b⁻¹*c*f⁻¹*e*a⁻¹*b*c⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f*e⁻¹) (y^(2:ℕ))
  have n76 : c*a⁻¹*b*e⁻¹*a*f⁻¹*e*c⁻¹*f*b⁻¹ = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c*a⁻¹) (y^(4:ℕ))
  have s0 : b⁻¹*b⁻¹*a*b*a⁻¹*a⁻¹*b*a ∈ H := by
    have h := st
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
  have s1 : b⁻¹*c*b⁻¹*a ∈ H := by
    have h := sa 0
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
  have s2 : a⁻¹*b⁻¹*a*a*b⁻¹*a⁻¹*b*c⁻¹*b*b*a⁻¹*a⁻¹*b*a ∈ H := by
    have h := sb 0
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
    simp only [zpow_ofNat, pow_succ, pow_zero, one_mul, mul_assoc]
  have s3 : a⁻¹*b⁻¹*a*e*a⁻¹*b*a⁻¹*a⁻¹*b*a ∈ H := by
    have h := sc 0
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
  have s4 : a⁻¹*b⁻¹*a*e⁻¹*a*a ∈ H := by
    have h := sd 0
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
  have s5 : b⁻¹*b⁻¹*c*a ∈ H := by
    have h := sa 1
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
  have s6 : a⁻¹*b⁻¹*a*a*b⁻¹*a⁻¹*b*b*c⁻¹*b*a⁻¹*a⁻¹*b*a ∈ H := by
    have h := sb 1
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
    simp only [zpow_ofNat, pow_succ, pow_zero, one_mul, mul_assoc]
  have s7 : a⁻¹*b⁻¹*a*a*e*a⁻¹*a⁻¹*b*a⁻¹*a⁻¹*b*a ∈ H := by
    have h := sc 1
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
    simp only [zpow_ofNat, pow_succ, pow_zero, one_mul, mul_assoc]
  have s8 : a⁻¹*b⁻¹*e⁻¹*a*a*a ∈ H := by
    have h := sd 1
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
  have s9 : c*b⁻¹*b⁻¹*a ∈ H := by
    have h := sa 4
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
  have s10 : a⁻¹*b⁻¹*a*a*b⁻¹*a⁻¹*c⁻¹*b*b*b*a⁻¹*a⁻¹*b*a ∈ H := by
    have h := sb 4
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
    simp only [zpow_ofNat, pow_succ, pow_zero, one_mul, mul_assoc]
  have s11 : a⁻¹*b⁻¹*e*b*a⁻¹*a⁻¹*b*a ∈ H := by
    have h := sc 4
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
  have s12 : a⁻¹*b⁻¹*a*a*e⁻¹*a ∈ H := by
    have h := sd 4
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
    simp only [zpow_ofNat, pow_succ, pow_zero, one_mul, mul_assoc]
  have s13 : b⁻¹*b⁻¹*b⁻¹*c*b*a ∈ H := by
    have h := sa 2
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
  have s14 : a⁻¹*b⁻¹*a*a*b⁻¹*a⁻¹*b*b*b*c⁻¹*a⁻¹*a⁻¹*b*a ∈ H := by
    have h := sb 2
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
    simp only [zpow_ofNat, pow_succ, pow_zero, one_mul, mul_assoc]
  have s15 : a⁻¹*b⁻¹*a*a*a*e*a⁻¹*a⁻¹*a⁻¹*b*a⁻¹*a⁻¹*b*a ∈ H := by
    have h := sc 2
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
    simp only [zpow_ofNat, pow_succ, pow_zero, one_mul, mul_assoc]
  have s16 : a⁻¹*b⁻¹*a⁻¹*e⁻¹*a*a*a*a ∈ H := by
    have h := sd 2
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
    simp only [zpow_ofNat, pow_succ, pow_zero, one_mul, mul_assoc]
  have s17 : b*c*b⁻¹*b⁻¹*b⁻¹*a ∈ H := by
    have h := sa 3
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
  have s18 : a⁻¹*b⁻¹*a*a*b⁻¹*a⁻¹*b⁻¹*c⁻¹*b*b*b*b*a⁻¹*a⁻¹*b*a ∈ H := by
    have h := sb 3
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
    simp only [zpow_ofNat, pow_succ, pow_zero, one_mul, mul_assoc]
  have s19 : a⁻¹*b⁻¹*a⁻¹*e*a*b*a⁻¹*a⁻¹*b*a ∈ H := by
    have h := sc 3
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
  have s20 : a⁻¹*b⁻¹*a*a*a*e⁻¹ ∈ H := by
    have h := sd 3
    simp only [base, ref, powFour five, powThree five, pow_two, pow_one, pow_zero] at h
    convert h using 1
    simp only [ref, base, K, D, cm, cj, pow_two]
    group
    simp only [zpow_ofNat, pow_succ, pow_zero, one_mul, mul_assoc]
  let r1 := (1:G)
  let r2 := r1 * b⁻¹
  have z1 : Edge H r1 b⁻¹ r2 := Edge.lift H r1 b⁻¹
  let r3 := r2 * b⁻¹
  have z2 : Edge H r2 b⁻¹ r3 := Edge.lift H r2 b⁻¹
  let r4 := r3 * a
  have z3 : Edge H r3 a r4 := Edge.lift H r3 a
  let r5 := r4 * b
  have z4 : Edge H r4 b r5 := Edge.lift H r4 b
  let r6 := r5 * a⁻¹
  have z5 : Edge H r5 a⁻¹ r6 := Edge.lift H r5 a⁻¹
  let r7 := r6 * a⁻¹
  have z6 : Edge H r6 a⁻¹ r7 := Edge.lift H r6 a⁻¹
  let r8 := r7 * b
  have z7 : Edge H r7 b r8 := Edge.lift H r7 b
  have z8 : Edge H r8 a r1 := ((((((z1.tr z2).tr z3).tr z4).tr z5).tr z6).tr z7).seed s0
  let r9 := r2 * c
  have z9 : Edge H r2 c r9 := Edge.lift H r2 c
  let r10 := r9 * b⁻¹
  have z10 : Edge H r9 b⁻¹ r10 := Edge.lift H r9 b⁻¹
  have z11 : Edge H r10 a r1 := ((z1.tr z9).tr z10).seed s1
  have z12 : Edge H r10 1 r8 := (z8.back.join z11.back).sym
  have z13 : Edge H r8 b r9 := (z12.left z10.forward)
  let r11 := r2 * c⁻¹
  have z14 : Edge H r2 c⁻¹ r11 := Edge.lift H r2 c⁻¹
  let r12 := r11 * b
  have z15 : Edge H r11 b r12 := Edge.lift H r11 b
  let r13 := r12 * b
  have z16 : Edge H r12 b r13 := Edge.lift H r12 b
  let r14 := r13 * a⁻¹
  have z17 : Edge H r13 a⁻¹ r14 := Edge.lift H r13 a⁻¹
  let r15 := r14 * a⁻¹
  have z18 : Edge H r14 a⁻¹ r15 := Edge.lift H r14 a⁻¹
  let r16 := r15 * b
  have z19 : Edge H r15 b r16 := Edge.lift H r15 b
  have z20 : Edge H r16 a r1 := ((((((((((((z8.back.tr z7.back).tr z6.forward).tr z5.forward).tr z4.back).tr z3.back).tr z2.forward).tr z14).tr z15).tr z16).tr z17).tr z18).tr z19).seed s2
  have z21 : Edge H r16 1 r8 := (z8.back.join z20.back).sym
  have z22 : Edge H r8 b⁻¹ r15 := (z21.left z19.back)
  have z23 : Edge H r15 1 r7 := (z7.back.join z22).sym
  have z24 : Edge H r7 a r14 := (z23.left z18.forward)
  have z25 : Edge H r14 1 r6 := (z6.forward.join z24).sym
  have z26 : Edge H r6 a r13 := (z25.left z17.forward)
  have z27 : Edge H r13 1 r5 := (z5.forward.join z26).sym
  have z28 : Edge H r5 b⁻¹ r12 := (z27.left z16.back)
  have z29 : Edge H r12 1 r4 := (z4.back.join z28).sym
  have z30 : Edge H r4 b⁻¹ r11 := (z29.left z15.back)
  let r17 := r6 * e
  have z31 : Edge H r6 e r17 := Edge.lift H r6 e
  let r18 := r17 * a⁻¹
  have z32 : Edge H r17 a⁻¹ r18 := Edge.lift H r17 a⁻¹
  let r19 := r18 * b
  have z33 : Edge H r18 b r19 := Edge.lift H r18 b
  let r20 := r19 * a⁻¹
  have z34 : Edge H r19 a⁻¹ r20 := Edge.lift H r19 a⁻¹
  let r21 := r20 * a⁻¹
  have z35 : Edge H r20 a⁻¹ r21 := Edge.lift H r20 a⁻¹
  let r22 := r21 * b
  have z36 : Edge H r21 b r22 := Edge.lift H r21 b
  have z37 : Edge H r22 a r1 := ((((((((z8.back.tr z7.back).tr z6.forward).tr z31).tr z32).tr z33).tr z34).tr z35).tr z36).seed s3
  have z38 : Edge H r22 1 r8 := (z8.back.join z37.back).sym
  have z39 : Edge H r8 b⁻¹ r21 := (z38.left z36.back)
  have z40 : Edge H r21 1 r7 := (z7.back.join z39).sym
  have z41 : Edge H r7 a r20 := (z40.left z35.forward)
  have z42 : Edge H r20 1 r6 := (z6.forward.join z41).sym
  have z43 : Edge H r6 a r19 := (z42.left z34.forward)
  have z44 : Edge H r19 1 r5 := (z5.forward.join z43).sym
  have z45 : Edge H r5 b⁻¹ r18 := (z44.left z33.back)
  have z46 : Edge H r18 1 r4 := (z4.back.join z45).sym
  have z47 : Edge H r4 a r17 := (z46.left z32.forward)
  let r23 := r6 * e⁻¹
  have z48 : Edge H r6 e⁻¹ r23 := Edge.lift H r6 e⁻¹
  let r24 := r23 * a
  have z49 : Edge H r23 a r24 := Edge.lift H r23 a
  have z50 : Edge H r24 a r1 := ((((z8.back.tr z7.back).tr z6.forward).tr z48).tr z49).seed s4
  have z51 : Edge H r24 1 r8 := (z8.back.join z50.back).sym
  have z52 : Edge H r8 a⁻¹ r23 := (z51.left z49.back)
  let r25 := r3 * c
  have z53 : Edge H r3 c r25 := Edge.lift H r3 c
  have z54 : Edge H r25 a r1 := ((z1.tr z2).tr z53).seed s5
  have z55 : Edge H r25 1 r8 := (z8.back.join z54.back).sym
  have z56 : Edge H r8 c⁻¹ r3 := (z55.left z53.back)
  let r26 := r1 * c⁻¹
  have z57 : Edge H r1 c⁻¹ r26 := Edge.lift H r1 c⁻¹
  let r27 := r26 * b
  have z58 : Edge H r26 b r27 := Edge.lift H r26 b
  let r28 := r27 * a⁻¹
  have z59 : Edge H r27 a⁻¹ r28 := Edge.lift H r27 a⁻¹
  let r29 := r28 * a⁻¹
  have z60 : Edge H r28 a⁻¹ r29 := Edge.lift H r28 a⁻¹
  let r30 := r29 * b
  have z61 : Edge H r29 b r30 := Edge.lift H r29 b
  have z62 : Edge H r30 a r1 := ((((((((((((z8.back.tr z7.back).tr z6.forward).tr z5.forward).tr z4.back).tr z3.back).tr z2.forward).tr z1.forward).tr z57).tr z58).tr z59).tr z60).tr z61).seed s6
  have z63 : Edge H r30 1 r8 := (z8.back.join z62.back).sym
  have z64 : Edge H r8 b⁻¹ r29 := (z63.left z61.back)
  have z65 : Edge H r29 1 r7 := (z7.back.join z64).sym
  have z66 : Edge H r7 a r28 := (z65.left z60.forward)
  have z67 : Edge H r28 1 r6 := (z6.forward.join z66).sym
  have z68 : Edge H r6 a r27 := (z67.left z59.forward)
  have z69 : Edge H r27 1 r5 := (z5.forward.join z68).sym
  have z70 : Edge H r5 b⁻¹ r26 := (z69.left z58.back)
  have z71 : Edge H r26 1 r4 := (z4.back.join z70).sym
  have z72 : Edge H r4 c r1 := (z71.left z57.forward)
  let r31 := r5 * e
  have z73 : Edge H r5 e r31 := Edge.lift H r5 e
  let r32 := r31 * a⁻¹
  have z74 : Edge H r31 a⁻¹ r32 := Edge.lift H r31 a⁻¹
  let r33 := r32 * a⁻¹
  have z75 : Edge H r32 a⁻¹ r33 := Edge.lift H r32 a⁻¹
  let r34 := r33 * b
  have z76 : Edge H r33 b r34 := Edge.lift H r33 b
  let r35 := r34 * a⁻¹
  have z77 : Edge H r34 a⁻¹ r35 := Edge.lift H r34 a⁻¹
  let r36 := r35 * a⁻¹
  have z78 : Edge H r35 a⁻¹ r36 := Edge.lift H r35 a⁻¹
  let r37 := r36 * b
  have z79 : Edge H r36 b r37 := Edge.lift H r36 b
  have z80 : Edge H r37 a r1 := ((((((((((z8.back.tr z7.back).tr z6.forward).tr z5.forward).tr z73).tr z74).tr z75).tr z76).tr z77).tr z78).tr z79).seed s7
  have z81 : Edge H r37 1 r8 := (z8.back.join z80.back).sym
  have z82 : Edge H r8 b⁻¹ r36 := (z81.left z79.back)
  have z83 : Edge H r36 1 r7 := (z7.back.join z82).sym
  have z84 : Edge H r7 a r35 := (z83.left z78.forward)
  have z85 : Edge H r35 1 r6 := (z6.forward.join z84).sym
  have z86 : Edge H r6 a r34 := (z85.left z77.forward)
  have z87 : Edge H r34 1 r5 := (z5.forward.join z86).sym
  have z88 : Edge H r5 b⁻¹ r33 := (z87.left z76.back)
  have z89 : Edge H r33 1 r4 := (z4.back.join z88).sym
  have z90 : Edge H r4 a r32 := (z89.left z75.forward)
  have z91 : Edge H r32 1 r17 := (z47.join z90).sym
  have z92 : Edge H r17 a r31 := (z91.left z74.forward)
  let r38 := r7 * e⁻¹
  have z93 : Edge H r7 e⁻¹ r38 := Edge.lift H r7 e⁻¹
  let r39 := r38 * a
  have z94 : Edge H r38 a r39 := Edge.lift H r38 a
  let r40 := r39 * a
  have z95 : Edge H r39 a r40 := Edge.lift H r39 a
  have z96 : Edge H r40 a r1 := ((((z8.back.tr z7.back).tr z93).tr z94).tr z95).seed s8
  have z97 : Edge H r40 1 r8 := (z8.back.join z96.back).sym
  have z98 : Edge H r8 a⁻¹ r39 := (z97.left z95.back)
  have z99 : Edge H r39 1 r23 := (z52.join z98).sym
  have z100 : Edge H r23 a⁻¹ r38 := (z99.left z94.back)
  let r41 := r1 * c
  have z101 : Edge H r1 c r41 := Edge.lift H r1 c
  let r42 := r41 * b⁻¹
  have z102 : Edge H r41 b⁻¹ r42 := Edge.lift H r41 b⁻¹
  let r43 := r42 * b⁻¹
  have z103 : Edge H r42 b⁻¹ r43 := Edge.lift H r42 b⁻¹
  have z104 : Edge H r43 a r1 := ((z101.tr z102).tr z103).seed s9
  have z105 : Edge H r43 1 r8 := (z8.back.join z104.back).sym
  have z106 : Edge H r8 b r42 := (z105.left z103.forward)
  have z107 : Edge H r42 1 r9 := (z13.join z106).sym
  have z108 : Edge H r9 b r41 := (z107.left z102.forward)
  let r44 := r3 * c⁻¹
  have z109 : Edge H r3 c⁻¹ r44 := Edge.lift H r3 c⁻¹
  let r45 := r44 * b
  have z110 : Edge H r44 b r45 := Edge.lift H r44 b
  let r46 := r45 * b
  have z111 : Edge H r45 b r46 := Edge.lift H r45 b
  let r47 := r46 * b
  have z112 : Edge H r46 b r47 := Edge.lift H r46 b
  let r48 := r47 * a⁻¹
  have z113 : Edge H r47 a⁻¹ r48 := Edge.lift H r47 a⁻¹
  let r49 := r48 * a⁻¹
  have z114 : Edge H r48 a⁻¹ r49 := Edge.lift H r48 a⁻¹
  let r50 := r49 * b
  have z115 : Edge H r49 b r50 := Edge.lift H r49 b
  have z116 : Edge H r50 a r1 := ((((((((((((z8.back.tr z7.back).tr z6.forward).tr z5.forward).tr z4.back).tr z3.back).tr z109).tr z110).tr z111).tr z112).tr z113).tr z114).tr z115).seed s10
  have z117 : Edge H r50 1 r8 := (z8.back.join z116.back).sym
  have z118 : Edge H r8 b⁻¹ r49 := (z117.left z115.back)
  have z119 : Edge H r49 1 r7 := (z7.back.join z118).sym
  have z120 : Edge H r7 a r48 := (z119.left z114.forward)
  have z121 : Edge H r48 1 r6 := (z6.forward.join z120).sym
  have z122 : Edge H r6 a r47 := (z121.left z113.forward)
  have z123 : Edge H r47 1 r5 := (z5.forward.join z122).sym
  have z124 : Edge H r5 b⁻¹ r46 := (z123.left z112.back)
  have z125 : Edge H r46 1 r4 := (z4.back.join z124).sym
  have z126 : Edge H r4 b⁻¹ r45 := (z125.left z111.back)
  have z127 : Edge H r45 1 r11 := (z30.join z126).sym
  have z128 : Edge H r11 b⁻¹ r44 := (z127.left z110.back)
  let r51 := r7 * e
  have z129 : Edge H r7 e r51 := Edge.lift H r7 e
  let r52 := r51 * b
  have z130 : Edge H r51 b r52 := Edge.lift H r51 b
  let r53 := r52 * a⁻¹
  have z131 : Edge H r52 a⁻¹ r53 := Edge.lift H r52 a⁻¹
  let r54 := r53 * a⁻¹
  have z132 : Edge H r53 a⁻¹ r54 := Edge.lift H r53 a⁻¹
  let r55 := r54 * b
  have z133 : Edge H r54 b r55 := Edge.lift H r54 b
  have z134 : Edge H r55 a r1 := ((((((z8.back.tr z7.back).tr z129).tr z130).tr z131).tr z132).tr z133).seed s11
  have z135 : Edge H r55 1 r8 := (z8.back.join z134.back).sym
  have z136 : Edge H r8 b⁻¹ r54 := (z135.left z133.back)
  have z137 : Edge H r54 1 r7 := (z7.back.join z136).sym
  have z138 : Edge H r7 a r53 := (z137.left z132.forward)
  have z139 : Edge H r53 1 r6 := (z6.forward.join z138).sym
  have z140 : Edge H r6 a r52 := (z139.left z131.forward)
  have z141 : Edge H r52 1 r5 := (z5.forward.join z140).sym
  have z142 : Edge H r5 b⁻¹ r51 := (z141.left z130.back)
  have z143 : Edge H r51 1 r4 := (z4.back.join z142).sym
  have z144 : Edge H r4 e⁻¹ r7 := (z143.left z129.back)
  let r56 := r5 * e⁻¹
  have z145 : Edge H r5 e⁻¹ r56 := Edge.lift H r5 e⁻¹
  have z146 : Edge H r56 a r1 := ((((z8.back.tr z7.back).tr z6.forward).tr z5.forward).tr z145).seed s12
  have z147 : Edge H r56 1 r8 := (z8.back.join z146.back).sym
  have z148 : Edge H r8 e r5 := (z147.left z145.forward)
  let r57 := r3 * b⁻¹
  have z149 : Edge H r3 b⁻¹ r57 := Edge.lift H r3 b⁻¹
  let r58 := r57 * c
  have z150 : Edge H r57 c r58 := Edge.lift H r57 c
  let r59 := r58 * b
  have z151 : Edge H r58 b r59 := Edge.lift H r58 b
  have z152 : Edge H r59 a r1 := ((((z1.tr z2).tr z149).tr z150).tr z151).seed s13
  have z153 : Edge H r59 1 r8 := (z8.back.join z152.back).sym
  have z154 : Edge H r8 b⁻¹ r58 := (z153.left z151.back)
  have z155 : Edge H r58 1 r7 := (z7.back.join z154).sym
  have z156 : Edge H r7 c⁻¹ r57 := (z155.left z150.back)
  let r60 := r1 * b
  have z157 : Edge H r1 b r60 := Edge.lift H r1 b
  let r61 := r60 * c⁻¹
  have z158 : Edge H r60 c⁻¹ r61 := Edge.lift H r60 c⁻¹
  let r62 := r61 * a⁻¹
  have z159 : Edge H r61 a⁻¹ r62 := Edge.lift H r61 a⁻¹
  let r63 := r62 * a⁻¹
  have z160 : Edge H r62 a⁻¹ r63 := Edge.lift H r62 a⁻¹
  let r64 := r63 * b
  have z161 : Edge H r63 b r64 := Edge.lift H r63 b
  have z162 : Edge H r64 a r1 := ((((((((((((z8.back.tr z7.back).tr z6.forward).tr z5.forward).tr z4.back).tr z3.back).tr z2.forward).tr z1.forward).tr z157).tr z158).tr z159).tr z160).tr z161).seed s14
  have z163 : Edge H r64 1 r8 := (z8.back.join z162.back).sym
  have z164 : Edge H r8 b⁻¹ r63 := (z163.left z161.back)
  have z165 : Edge H r63 1 r7 := (z7.back.join z164).sym
  have z166 : Edge H r7 a r62 := (z165.left z160.forward)
  have z167 : Edge H r62 1 r6 := (z6.forward.join z166).sym
  have z168 : Edge H r6 a r61 := (z167.left z159.forward)
  have z169 : Edge H r61 1 r5 := (z5.forward.join z168).sym
  have z170 : Edge H r5 c r60 := (z169.left z158.forward)
  let r65 := r5 * a
  have z171 : Edge H r5 a r65 := Edge.lift H r5 a
  let r66 := r65 * e
  have z172 : Edge H r65 e r66 := Edge.lift H r65 e
  let r67 := r66 * a⁻¹
  have z173 : Edge H r66 a⁻¹ r67 := Edge.lift H r66 a⁻¹
  let r68 := r67 * a⁻¹
  have z174 : Edge H r67 a⁻¹ r68 := Edge.lift H r67 a⁻¹
  let r69 := r68 * a⁻¹
  have z175 : Edge H r68 a⁻¹ r69 := Edge.lift H r68 a⁻¹
  let r70 := r69 * b
  have z176 : Edge H r69 b r70 := Edge.lift H r69 b
  let r71 := r70 * a⁻¹
  have z177 : Edge H r70 a⁻¹ r71 := Edge.lift H r70 a⁻¹
  let r72 := r71 * a⁻¹
  have z178 : Edge H r71 a⁻¹ r72 := Edge.lift H r71 a⁻¹
  let r73 := r72 * b
  have z179 : Edge H r72 b r73 := Edge.lift H r72 b
  have z180 : Edge H r73 a r1 := ((((((((((((z8.back.tr z7.back).tr z6.forward).tr z5.forward).tr z171).tr z172).tr z173).tr z174).tr z175).tr z176).tr z177).tr z178).tr z179).seed s15
  have z181 : Edge H r73 1 r8 := (z8.back.join z180.back).sym
  have z182 : Edge H r8 b⁻¹ r72 := (z181.left z179.back)
  have z183 : Edge H r72 1 r7 := (z7.back.join z182).sym
  have z184 : Edge H r7 a r71 := (z183.left z178.forward)
  have z185 : Edge H r71 1 r6 := (z6.forward.join z184).sym
  have z186 : Edge H r6 a r70 := (z185.left z177.forward)
  have z187 : Edge H r70 1 r5 := (z5.forward.join z186).sym
  have z188 : Edge H r5 b⁻¹ r69 := (z187.left z176.back)
  have z189 : Edge H r69 1 r4 := (z4.back.join z188).sym
  have z190 : Edge H r4 a r68 := (z189.left z175.forward)
  have z191 : Edge H r68 1 r17 := (z47.join z190).sym
  have z192 : Edge H r17 a r67 := (z191.left z174.forward)
  have z193 : Edge H r67 1 r31 := (z92.join z192).sym
  have z194 : Edge H r31 a r66 := (z193.left z173.forward)
  let r74 := r7 * a⁻¹
  have z195 : Edge H r7 a⁻¹ r74 := Edge.lift H r7 a⁻¹
  let r75 := r74 * e⁻¹
  have z196 : Edge H r74 e⁻¹ r75 := Edge.lift H r74 e⁻¹
  let r76 := r75 * a
  have z197 : Edge H r75 a r76 := Edge.lift H r75 a
  let r77 := r76 * a
  have z198 : Edge H r76 a r77 := Edge.lift H r76 a
  let r78 := r77 * a
  have z199 : Edge H r77 a r78 := Edge.lift H r77 a
  have z200 : Edge H r78 a r1 := ((((((z8.back.tr z7.back).tr z195).tr z196).tr z197).tr z198).tr z199).seed s16
  have z201 : Edge H r78 1 r8 := (z8.back.join z200.back).sym
  have z202 : Edge H r8 a⁻¹ r77 := (z201.left z199.back)
  have z203 : Edge H r77 1 r23 := (z52.join z202).sym
  have z204 : Edge H r23 a⁻¹ r76 := (z203.left z198.back)
  have z205 : Edge H r76 1 r38 := (z100.join z204).sym
  have z206 : Edge H r38 a⁻¹ r75 := (z205.left z197.back)
  let r79 := r60 * c
  have z207 : Edge H r60 c r79 := Edge.lift H r60 c
  let r80 := r79 * b⁻¹
  have z208 : Edge H r79 b⁻¹ r80 := Edge.lift H r79 b⁻¹
  let r81 := r80 * b⁻¹
  have z209 : Edge H r80 b⁻¹ r81 := Edge.lift H r80 b⁻¹
  let r82 := r81 * b⁻¹
  have z210 : Edge H r81 b⁻¹ r82 := Edge.lift H r81 b⁻¹
  have z211 : Edge H r82 a r1 := ((((z157.tr z207).tr z208).tr z209).tr z210).seed s17
  have z212 : Edge H r82 1 r8 := (z8.back.join z211.back).sym
  have z213 : Edge H r8 b r81 := (z212.left z210.forward)
  have z214 : Edge H r81 1 r9 := (z13.join z213).sym
  have z215 : Edge H r9 b r80 := (z214.left z209.forward)
  have z216 : Edge H r80 1 r41 := (z108.join z215).sym
  have z217 : Edge H r41 b r79 := (z216.left z208.forward)
  let r83 := r57 * c⁻¹
  have z218 : Edge H r57 c⁻¹ r83 := Edge.lift H r57 c⁻¹
  let r84 := r83 * b
  have z219 : Edge H r83 b r84 := Edge.lift H r83 b
  let r85 := r84 * b
  have z220 : Edge H r84 b r85 := Edge.lift H r84 b
  let r86 := r85 * b
  have z221 : Edge H r85 b r86 := Edge.lift H r85 b
  let r87 := r86 * b
  have z222 : Edge H r86 b r87 := Edge.lift H r86 b
  let r88 := r87 * a⁻¹
  have z223 : Edge H r87 a⁻¹ r88 := Edge.lift H r87 a⁻¹
  let r89 := r88 * a⁻¹
  have z224 : Edge H r88 a⁻¹ r89 := Edge.lift H r88 a⁻¹
  let r90 := r89 * b
  have z225 : Edge H r89 b r90 := Edge.lift H r89 b
  have z226 : Edge H r90 a r1 := ((((((((((((((z8.back.tr z7.back).tr z6.forward).tr z5.forward).tr z4.back).tr z3.back).tr z149).tr z218).tr z219).tr z220).tr z221).tr z222).tr z223).tr z224).tr z225).seed s18
  have z227 : Edge H r90 1 r8 := (z8.back.join z226.back).sym
  have z228 : Edge H r8 b⁻¹ r89 := (z227.left z225.back)
  have z229 : Edge H r89 1 r7 := (z7.back.join z228).sym
  have z230 : Edge H r7 a r88 := (z229.left z224.forward)
  have z231 : Edge H r88 1 r6 := (z6.forward.join z230).sym
  have z232 : Edge H r6 a r87 := (z231.left z223.forward)
  have z233 : Edge H r87 1 r5 := (z5.forward.join z232).sym
  have z234 : Edge H r5 b⁻¹ r86 := (z233.left z222.back)
  have z235 : Edge H r86 1 r4 := (z4.back.join z234).sym
  have z236 : Edge H r4 b⁻¹ r85 := (z235.left z221.back)
  have z237 : Edge H r85 1 r11 := (z30.join z236).sym
  have z238 : Edge H r11 b⁻¹ r84 := (z237.left z220.back)
  have z239 : Edge H r84 1 r44 := (z128.join z238).sym
  have z240 : Edge H r44 b⁻¹ r83 := (z239.left z219.back)
  let r91 := r74 * e
  have z241 : Edge H r74 e r91 := Edge.lift H r74 e
  let r92 := r91 * a
  have z242 : Edge H r91 a r92 := Edge.lift H r91 a
  let r93 := r92 * b
  have z243 : Edge H r92 b r93 := Edge.lift H r92 b
  let r94 := r93 * a⁻¹
  have z244 : Edge H r93 a⁻¹ r94 := Edge.lift H r93 a⁻¹
  let r95 := r94 * a⁻¹
  have z245 : Edge H r94 a⁻¹ r95 := Edge.lift H r94 a⁻¹
  let r96 := r95 * b
  have z246 : Edge H r95 b r96 := Edge.lift H r95 b
  have z247 : Edge H r96 a r1 := ((((((((z8.back.tr z7.back).tr z195).tr z241).tr z242).tr z243).tr z244).tr z245).tr z246).seed s19
  have z248 : Edge H r96 1 r8 := (z8.back.join z247.back).sym
  have z249 : Edge H r8 b⁻¹ r95 := (z248.left z246.back)
  have z250 : Edge H r95 1 r7 := (z7.back.join z249).sym
  have z251 : Edge H r7 a r94 := (z250.left z245.forward)
  have z252 : Edge H r94 1 r6 := (z6.forward.join z251).sym
  have z253 : Edge H r6 a r93 := (z252.left z244.forward)
  have z254 : Edge H r93 1 r5 := (z5.forward.join z253).sym
  have z255 : Edge H r5 b⁻¹ r92 := (z254.left z243.back)
  have z256 : Edge H r92 1 r4 := (z4.back.join z255).sym
  have z257 : Edge H r4 a⁻¹ r91 := (z256.left z242.back)
  have z258 : Edge H r91 1 r3 := (z3.back.join z257).sym
  have z259 : Edge H r3 e⁻¹ r74 := (z258.left z241.back)
  have z260 : Edge H r65 e⁻¹ r1 := ((((z8.back.tr z7.back).tr z6.forward).tr z5.forward).tr z171).seed s20
  have z261 : Edge H r57 f⁻¹ r65 := recover (((z260.tr z8.back).tr z7.back).tr z156) n0
  have z262 : Edge H r74 f⁻¹ r60 := recover (((z170.back.tr z4.back).tr z3.back).tr z259) n1
  have z263 : Edge H r83 b⁻¹ r5 := recover (((z4.back.tr z30).tr z128).tr z240) n2
  have z264 : Edge H r23 f⁻¹ r57 := recover (((z218.tr z263).tr z5).tr z48) n1
  have z265 : Edge H r79 b r7 := recover (((z7.tr z13).tr z108).tr z217) n3
  have z266 : Edge H r17 f r60 := recover (((z207.tr z265).tr z6.forward).tr z31) n4
  have z267 : Edge H r75 a⁻¹ r1 := recover (((z8.back.tr z52).tr z100).tr z206) n5
  have z268 : Edge H r11 f⁻¹ r74 := recover (((z196.tr z267).tr z1).tr z14) n0
  have z269 : Edge H r79 f⁻¹ r75 := recover (((z267.tr z72.back).tr z144).tr z265.back) n6
  have z270 : Edge H r74 a⁻¹ r65 := recover (((z171.back.tr z5).tr z6).tr z195) n5
  have z271 : Edge H r66 a r3 := recover (((z3.tr z47).tr z92).tr z194) n7
  have z272 : Edge H r9 f r65 := recover (((z172.tr z271).tr z2.forward).tr z9) n8
  have z273 : Edge H r83 f r66 := recover (((z271.tr z56.forward).tr z148).tr z263.forward) n9
  have z274 : Edge H r60 b r57 := recover (((z149.forward.tr z2.forward).tr z1.forward).tr z157) n3
  let r97 := r1 * f
  have z275 : Edge H r1 f r97 := Edge.lift H r1 f
  have z276 : Edge H r97 b r74 := recover (((z259.forward.tr z56.forward).tr z8).tr z275) n10
  let r98 := r1 * f⁻¹
  have z277 : Edge H r1 f⁻¹ r98 := Edge.lift H r1 f⁻¹
  have z278 : Edge H r98 f⁻¹ r7 := recover ((((((((z156.tr z218).tr z263).tr z4.back).tr z3.back).tr z271.back).tr z172.back).tr z260).tr z277) n11
  let r99 := r1 * e⁻¹
  have z279 : Edge H r1 e⁻¹ r99 := Edge.lift H r1 e⁻¹
  have z280 : Edge H r99 c⁻¹ r7 := recover (((z195.tr z262).tr z157.back).tr z279) n12
  let r100 := r2 * a
  have z281 : Edge H r2 a r100 := Edge.lift H r2 a
  let r101 := r2 * a⁻¹
  have z282 : Edge H r2 a⁻¹ r101 := Edge.lift H r2 a⁻¹
  let r102 := r2 * f
  have z283 : Edge H r2 f r102 := Edge.lift H r2 f
  let r103 := r2 * f⁻¹
  have z284 : Edge H r2 f⁻¹ r103 := Edge.lift H r2 f⁻¹
  let r104 := r2 * e
  have z285 : Edge H r2 e r104 := Edge.lift H r2 e
  let r105 := r2 * e⁻¹
  have z286 : Edge H r2 e⁻¹ r105 := Edge.lift H r2 e⁻¹
  let r106 := r3 * f
  have z287 : Edge H r3 f r106 := Edge.lift H r3 f
  have z288 : Edge H r106 f r5 := recover ((((((((z170.tr z207).tr z265).tr z7).tr z8).tr z267.forward).tr z196.forward).tr z259.forward).tr z287) n13
  let r107 := r3 * f⁻¹
  have z289 : Edge H r3 f⁻¹ r107 := Edge.lift H r3 f⁻¹
  have z290 : Edge H r107 b⁻¹ r65 := recover (((z260.tr z72.back).tr z3.back).tr z289) n14
  let r108 := r3 * e
  have z291 : Edge H r3 e r108 := Edge.lift H r3 e
  have z292 : Edge H r108 c r5 := recover (((z171.tr z261.forward).tr z149.forward).tr z291) n15
  let r109 := r4 * c⁻¹
  have z293 : Edge H r4 c⁻¹ r109 := Edge.lift H r4 c⁻¹
  have z294 : Edge H r109 e⁻¹ r57 := recover (((z274.back.tr z266.back).tr z47.back).tr z293) n16
  have z295 : Edge H r109 f⁻¹ r66 := recover (((z172.back.tr z171.back).tr z4.back).tr z293) n0
  let r110 := r4 * f
  have z296 : Edge H r4 f r110 := Edge.lift H r4 f
  have z297 : Edge H r110 c r97 := recover (((z276.tr z195.forward).tr z144.forward).tr z296) n17
  let r111 := r4 * f⁻¹
  have z298 : Edge H r4 f⁻¹ r111 := Edge.lift H r4 f⁻¹
  let r112 := r4 * e
  have z299 : Edge H r4 e r112 := Edge.lift H r4 e
  have z300 : Edge H r112 c r65 := recover (((z270.forward.tr z268.forward).tr z30.forward).tr z299) n15
  have z301 : Edge H r112 f r83 := recover (((z218.forward.tr z149.forward).tr z3).tr z299) n4
  let r113 := r5 * f
  have z302 : Edge H r5 f r113 := Edge.lift H r5 f
  have z303 : Edge H r113 a r57 := recover (((z156.forward.tr z144.forward).tr z4).tr z302) n18
  have z304 : Edge H r113 f r107 := recover (((z289.forward.tr z287).tr z288).tr z302) n19
  let r116 := r6 * c
  have z307 : Edge H r6 c r116 := Edge.lift H r6 c
  let r117 := r6 * c⁻¹
  have z308 : Edge H r6 c⁻¹ r117 := Edge.lift H r6 c⁻¹
  let r118 := r6 * f
  have z309 : Edge H r6 f r118 := Edge.lift H r6 f
  let r119 := r6 * f⁻¹
  have z310 : Edge H r6 f⁻¹ r119 := Edge.lift H r6 f⁻¹
  let r120 := r7 * f⁻¹
  have z311 : Edge H r7 f⁻¹ r120 := Edge.lift H r7 f⁻¹
  have z312 : Edge H r120 a⁻¹ r60 := recover (((z170.back.tr z148.back).tr z7.back).tr z311) n20
  have z313 : Edge H r120 f⁻¹ r97 := recover (((z275.back.tr z277).tr z278).tr z311) n21
  have z314 : Edge H r111 e⁻¹ r120 := recover (((z312.tr z157.back).tr z72.back).tr z298) n22
  let r121 := r8 * c
  have z315 : Edge H r8 c r121 := Edge.lift H r8 c
  have z316 : Edge H r121 e r60 := recover (((z274.tr z264.forward).tr z52.forward).tr z315) n23
  have z317 : Edge H r121 f r75 := recover (((z196.forward.tr z195.forward).tr z7).tr z315) n8
  let r122 := r8 * f
  have z318 : Edge H r8 f r122 := Edge.lift H r8 f
  have z319 : Edge H r122 e r113 := recover (((z303.tr z149.forward).tr z56.forward).tr z318) n24
  let r123 := r8 * f⁻¹
  have z320 : Edge H r8 f⁻¹ r123 := Edge.lift H r8 f⁻¹
  have z321 : Edge H r123 c⁻¹ r107 := recover (((z290.tr z171.back).tr z148.back).tr z320) n25
  let r124 := r8 * e⁻¹
  have z322 : Edge H r8 e⁻¹ r124 := Edge.lift H r8 e⁻¹
  have z323 : Edge H r124 c⁻¹ r74 := recover (((z270.tr z272.back).tr z13.back).tr z322) n12
  have z324 : Edge H r124 f⁻¹ r79 := recover (((z207.back.tr z157.back).tr z8.back).tr z322) n1
  let r125 := r9 * a
  have z325 : Edge H r9 a r125 := Edge.lift H r9 a
  have z326 : Edge H r125 e r107 := recover (((z289.forward.tr z56.forward).tr z13).tr z325) n26
  let r126 := r9 * a⁻¹
  have z327 : Edge H r9 a⁻¹ r126 := Edge.lift H r9 a⁻¹
  let r127 := r9 * c
  have z328 : Edge H r9 c r127 := Edge.lift H r9 c
  let r128 := r9 * f⁻¹
  have z329 : Edge H r9 f⁻¹ r128 := Edge.lift H r9 f⁻¹
  have z330 : Edge H r128 f⁻¹ r23 := recover (((z264.tr z261).tr z272.back).tr z329) n21
  let r129 := r9 * e
  have z331 : Edge H r9 e r129 := Edge.lift H r9 e
  have z332 : Edge H r129 a r107 := recover ((((((((z321.forward.tr z320.forward).tr z8).tr z157).tr z262.forward).tr z259.forward).tr z2.forward).tr z9).tr z331) n27
  have z333 : Edge H r104 c r129 := recover (((z332.tr z289.forward).tr z2.forward).tr z285) n15
  let r130 := r9 * e⁻¹
  have z334 : Edge H r9 e⁻¹ r130 := Edge.lift H r9 e⁻¹
  let r131 := r11 * a
  have z335 : Edge H r11 a r131 := Edge.lift H r11 a
  let r132 := r11 * a⁻¹
  have z336 : Edge H r11 a⁻¹ r132 := Edge.lift H r11 a⁻¹
  have z337 : Edge H r132 e⁻¹ r97 := recover (((z275.back.tr z72.back).tr z30).tr z336) n28
  let r133 := r11 * c⁻¹
  have z338 : Edge H r11 c⁻¹ r133 := Edge.lift H r11 c⁻¹
  have z339 : Edge H r133 c⁻¹ r127 := recover (((z328.back.tr z9.back).tr z14).tr z338) n29
  let r134 := r11 * f
  have z340 : Edge H r11 f r134 := Edge.lift H r11 f
  have z341 : Edge H r134 f r17 := recover (((z266.tr z262.forward).tr z268.forward).tr z340) n19
  let r135 := r11 * e
  have z342 : Edge H r11 e r135 := Edge.lift H r11 e
  let r136 := r11 * e⁻¹
  have z343 : Edge H r11 e⁻¹ r136 := Edge.lift H r11 e⁻¹
  have z344 : Edge H r136 a⁻¹ r97 := recover ((((((((z297.back.tr z296.back).tr z3.back).tr z149).tr z261).tr z260).tr z1).tr z14).tr z343) n30
  have z345 : Edge H r105 c⁻¹ r136 := recover (((z344.tr z275.back).tr z1).tr z286) n12
  have z346 : Edge H r129 f r136 := recover ((((((((z344.tr z313.forward).tr z312).tr z262.forward).tr z270).tr z261.forward).tr z303.back).tr z304).tr z332.back) n31
  have z347 : Edge H r105 b r126 := recover (((z327.forward.tr z331).tr z346).tr z345.forward) n32
  have z348 : Edge H r131 b r104 := recover (((z333.tr z346).tr z343.forward).tr z335) n33
  let r137 := r17 * b
  have z349 : Edge H r17 b r137 := Edge.lift H r17 b
  have z350 : Edge H r137 c r120 := recover (((z311.forward.tr z144.forward).tr z47).tr z349) n34
  let r138 := r17 * b⁻¹
  have z351 : Edge H r17 b⁻¹ r138 := Edge.lift H r17 b⁻¹
  let r139 := r17 * c
  have z352 : Edge H r17 c r139 := Edge.lift H r17 c
  have z353 : Edge H r139 b r120 := recover ((((((((z314.forward.tr z298.forward).tr z4).tr z171).tr z261.forward).tr z156.forward).tr z6.forward).tr z31).tr z352) n35
  have z354 : Edge H r116 e r139 := recover (((z353.tr z311.forward).tr z6.forward).tr z307) n23
  let r140 := r17 * c⁻¹
  have z355 : Edge H r17 c⁻¹ r140 := Edge.lift H r17 c⁻¹
  let r141 := r17 * e
  have z356 : Edge H r17 e r141 := Edge.lift H r17 e
  have z357 : Edge H r141 f r133 := recover (((z338.forward.tr z30.forward).tr z47).tr z356) n4
  let r142 := r23 * b
  have z358 : Edge H r23 b r142 := Edge.lift H r23 b
  let r143 := r23 * b⁻¹
  have z359 : Edge H r23 b⁻¹ r143 := Edge.lift H r23 b⁻¹
  have z360 : Edge H r143 c⁻¹ r113 := recover (((z302.back.tr z148.back).tr z52).tr z359) n36
  let r144 := r23 * c
  have z361 : Edge H r23 c r144 := Edge.lift H r23 c
  let r145 := r23 * c⁻¹
  have z362 : Edge H r23 c⁻¹ r145 := Edge.lift H r23 c⁻¹
  have z363 : Edge H r145 b⁻¹ r113 := recover ((((((((z319.back.tr z318.back).tr z7.back).tr z195).tr z262).tr z170.back).tr z5).tr z48).tr z362) n37
  have z364 : Edge H r117 e⁻¹ r145 := recover (((z363.tr z302.back).tr z5).tr z308) n16
  let r146 := r23 * e⁻¹
  have z365 : Edge H r23 e⁻¹ r146 := Edge.lift H r23 e⁻¹
  have z367 : Edge H r146 f⁻¹ r127 := recover (((z328.back.tr z13.back).tr z52).tr z365) n1
  let r147 := r31 * b
  have z368 : Edge H r31 b r147 := Edge.lift H r31 b
  have z369 : Edge H r147 c r119 := recover (((z310.forward.tr z31).tr z92).tr z368) n34
  let r148 := r31 * b⁻¹
  have z370 : Edge H r31 b⁻¹ r148 := Edge.lift H r31 b⁻¹
  have z371 : Edge H r148 f r129 := recover ((((((((z331.back.tr z108).tr z101.back).tr z260.forward).tr z171.back).tr z170).tr z266.back).tr z92).tr z370) n39
  let r149 := r31 * c
  have z372 : Edge H r31 c r149 := Edge.lift H r31 c
  have z373 : Edge H r149 a r111 := recover (((z298.forward.tr z4).tr z73).tr z372) n40
  have z374 : Edge H r60 e r149 := recover ((((((((z373.tr z298.forward).tr z299).tr z300).tr z261.forward).tr z149.forward).tr z56.forward).tr z8).tr z157) n41
  have z375 : Edge H r111 b r140 := recover (((z355.forward.tr z266).tr z374).tr z373) n33
  have z376 : Edge H r149 b r119 := recover (((z310.forward.tr z5.forward).tr z170).tr z374) n42
  let r150 := r31 * c⁻¹
  have z377 : Edge H r31 c⁻¹ r150 := Edge.lift H r31 c⁻¹
  let r151 := r31 * f
  have z378 : Edge H r31 f r151 := Edge.lift H r31 f
  let r152 := r31 * f⁻¹
  have z380 : Edge H r31 f⁻¹ r152 := Edge.lift H r31 f⁻¹
  let r153 := r31 * e
  have z381 : Edge H r31 e r153 := Edge.lift H r31 e
  have z382 : Edge H r153 e r124 := recover (((z322.forward.tr z148).tr z73).tr z381) n43
  have z383 : Edge H r153 f r111 := recover ((((((((z298.forward.tr z72).tr z101).tr z217).tr z265).tr z6.forward).tr z5.forward).tr z73).tr z381) n44
  have z384 : Edge H r111 c r138 := recover (((z351.forward.tr z92).tr z381).tr z383) n17
  let r154 := r38 * b
  have z385 : Edge H r38 b r154 := Edge.lift H r38 b
  let r155 := r38 * b⁻¹
  have z387 : Edge H r38 b⁻¹ r155 := Edge.lift H r38 b⁻¹
  have z388 : Edge H r155 c⁻¹ r118 := recover (((z309.back.tr z48).tr z100).tr z387) n36
  let r156 := r38 * c
  have z389 : Edge H r38 c r156 := Edge.lift H r38 c
  let r157 := r38 * c⁻¹
  have z390 : Edge H r38 c⁻¹ r157 := Edge.lift H r38 c⁻¹
  have z391 : Edge H r157 a⁻¹ r122 := recover (((z318.back.tr z7.back).tr z93).tr z390) n46
  have z392 : Edge H r57 e⁻¹ r157 := recover ((((((((z391.tr z318.back).tr z322).tr z323).tr z262).tr z157.back).tr z72.back).tr z3.back).tr z149) n47
  have z394 : Edge H r157 b⁻¹ r118 := recover (((z309.back.tr z6).tr z156).tr z392) n49
  let r158 := r38 * f
  have z395 : Edge H r38 f r158 := Edge.lift H r38 f
  let r159 := r38 * f⁻¹
  have z396 : Edge H r38 f⁻¹ r159 := Edge.lift H r38 f⁻¹
  let r160 := r38 * e⁻¹
  have z398 : Edge H r38 e⁻¹ r160 := Edge.lift H r38 e⁻¹
  have z399 : Edge H r160 e⁻¹ r112 := recover (((z299.back.tr z144).tr z93).tr z398) n38
  have z400 : Edge H r160 f⁻¹ r122 := recover ((((((((z318.back.tr z56).tr z109).tr z240).tr z263).tr z5).tr z6).tr z93).tr z398) n50
  have z401 : Edge H r122 c⁻¹ r142 := recover (((z358.back.tr z100).tr z398).tr z400) n25
  let r161 := r41 * a
  have z402 : Edge H r41 a r161 := Edge.lift H r41 a
  have z403 : Edge H r161 e r103 := recover (((z284.forward.tr z9).tr z108).tr z402) n26
  let r162 := r41 * a⁻¹
  have z404 : Edge H r41 a⁻¹ r162 := Edge.lift H r41 a⁻¹
  have z405 : Edge H r162 f r139 := recover ((((((((z352.back.tr z92).tr z73.back).tr z170).tr z157.back).tr z260.forward).tr z272.back).tr z108).tr z404) n51
  have z406 : Edge H r138 a r162 := recover (((z405.tr z353).tr z314.forward).tr z384) n40
  let r163 := r41 * c
  have z407 : Edge H r41 c r163 := Edge.lift H r41 c
  have z408 : Edge H r163 c r109 := recover (((z293.forward.tr z72).tr z101).tr z407) n52
  have z409 : Edge H r163 f r123 := recover ((((((((z320.forward.tr z148).tr z73).tr z194).tr z271).tr z2.forward).tr z1.forward).tr z101).tr z407) n53
  have z410 : Edge H r123 e r126 := recover (((z327.forward.tr z108).tr z407).tr z409) n24
  have z411 : Edge H r160 f r163 := recover (((z409.tr z320.forward).tr z318).tr z400.forward) n19
  have z412 : Edge H r126 b r148 := recover (((z371.tr z332).tr z321.forward).tr z410) n42
  have z413 : Edge H r147 b r105 := recover (((z347.tr z412).tr z370.forward).tr z368) n3
  have z414 : Edge H r125 f r147 := recover (((z413.tr z286.forward).tr z9).tr z325) n54
  let r164 := r41 * f
  have z415 : Edge H r41 f r164 := Edge.lift H r41 f
  have z416 : Edge H r164 e r101 := recover (((z282.forward.tr z1.forward).tr z101).tr z415) n24
  let r165 := r41 * f⁻¹
  have z417 : Edge H r41 f⁻¹ r165 := Edge.lift H r41 f⁻¹
  let r166 := r41 * e
  have z418 : Edge H r41 e r166 := Edge.lift H r41 e
  have z419 : Edge H r166 c⁻¹ r65 := recover ((((((((z270.forward.tr z262).tr z274).tr z392).tr z390.forward).tr z206).tr z269.forward).tr z217.back).tr z418) n55
  have z420 : Edge H r113 1 r41 := ((((((((((z418.tr z419).tr z290.forward).tr z326.back).tr z414).tr z368.back).tr z194).tr z273.back).tr z218.forward).tr z303.back).loop n56).sym
  have z421 : Edge H r41 a r57 := (z420.left z303)
  have z422 : Edge H r41 b r145 := (z420.left z363.forward)
  have z423 : Edge H r41 c r143 := (z420.left z360.forward)
  have z424 : Edge H r41 f r107 := (z420.left z304)
  have z425 : Edge H r41 f⁻¹ r5 := (z420.left z302.back)
  have z426 : Edge H r41 e⁻¹ r122 := (z420.left z319.back)
  have z427 : Edge H r165 1 r5 := (z417.join z425)
  have z428 : Edge H r5 f r41 := (z427.left z417.forward)
  have z429 : Edge H r164 1 r107 := (z415.join z424)
  have z430 : Edge H r107 f⁻¹ r41 := (z429.left z415.back)
  have z431 : Edge H r107 e r101 := (z429.left z416)
  have z432 : Edge H r163 1 r143 := (z407.join z423)
  have z433 : Edge H r143 c r109 := (z432.left z408)
  have z434 : Edge H r143 c⁻¹ r41 := (z432.left z407.back)
  have z435 : Edge H r143 f r123 := (z432.left z409)
  have z436 : Edge H r143 f⁻¹ r160 := (z432.left z411.back)
  have z437 : Edge H r145 1 r79 := (z217.join z422).sym
  have z438 : Edge H r79 c r23 := (z437.left z362.forward)
  have z439 : Edge H r79 e r117 := (z437.left z364.forward)
  have z440 : Edge H r161 1 r57 := (z402.join z421)
  have z441 : Edge H r57 a⁻¹ r41 := (z440.left z402.back)
  have z442 : Edge H r57 e r103 := (z440.left z403)
  have z443 : Edge H r109 1 r103 := (z294.forward.join z442)
  have z444 : Edge H r103 c r4 := (z443.left z293.forward)
  have z445 : Edge H r103 c⁻¹ r143 := (z443.left z433.back)
  have z446 : Edge H r103 f⁻¹ r66 := (z443.left z295)
  have z447 : Edge H r103 e⁻¹ r57 := (z443.left z294)
  have z448 : Edge H r166 b r123 := recover (((z320.forward.tr z8).tr z101).tr z418) n42
  have z449 : Edge H r103 a⁻¹ r166 := recover ((((((((z448.tr z321).tr z289.forward).tr z259).tr z195.forward).tr z265.back).tr z438).tr z264).tr z447.forward) n57
  have z451 : Edge H r106 a⁻¹ r103 := recover ((((((((z449.tr z419).tr z300.back).tr z299.back).tr z144).tr z265.back).tr z217.back).tr z428.back).tr z288.back) n59
  have z452 : Edge H r108 b⁻¹ r103 := recover (((z449.tr z418.back).tr z428.back).tr z292.back) n60
  have z453 : Edge H r112 a⁻¹ r108 := recover (((z452.tr z445).tr z436).tr z399) n61
  have z454 : Edge H r150 e⁻¹ r108 := recover (((z452.tr z446).tr z194.back).tr z377) n16
  have z456 : Edge H r75 e⁻¹ r150 := recover (((z454.tr z291.back).tr z259).tr z196) n38
  have z457 : Edge H r99 a r150 := recover ((((((((z454.tr z453.forward).tr z299.back).tr z47).tr z31.back).tr z5.forward).tr z148.back).tr z8).tr z279) n62
  have z458 : Edge H r142 1 r99 := (((((z457.tr z456.forward).tr z269.forward).tr z438).tr z358).loop n32).sym
  have z459 : Edge H r99 b⁻¹ r23 := (z458.left z358.back)
  have z460 : Edge H r99 c r122 := (z458.left z401.forward)
  have z461 : Edge H r150 f r155 := recover (((z387.forward.tr z93.forward).tr z280.forward).tr z457) n54
  have z462 : Edge H r112 1 r102 := ((((((((((z299.back.tr z4).tr z292.back).tr z454.forward).tr z457.back).tr z460).tr z318.back).tr z8).tr z1).tr z283).loop n39)
  have z463 : Edge H r102 a⁻¹ r108 := (z462.left z453)
  have z464 : Edge H r102 c r65 := (z462.left z300)
  have z465 : Edge H r102 f r83 := (z462.left z301)
  have z466 : Edge H r102 e r160 := (z462.left z399.forward)
  have z467 : Edge H r102 e⁻¹ r4 := (z462.left z299.back)
  have z468 : Edge H r122 c r83 := recover (((z218.forward.tr z156.forward).tr z280.forward).tr z460) n52
  have z469 : Edge H r124 a r99 := recover (((z460.tr z426.forward).tr z217).tr z324.forward) n18
  have z470 : Edge H r123 b r128 := recover ((((((((z329.forward.tr z272).tr z270.forward).tr z195.forward).tr z280.forward).tr z460).tr z426.forward).tr z418).tr z448) n63
  have z471 : Edge H r101 c r126 := recover ((((((((z410.back.tr z470).tr z330).tr z52.forward).tr z56).tr z291).tr z452).tr z284.forward).tr z282) n64
  have z472 : Edge H r128 a r122 := recover ((((((((z391.forward.tr z392.forward).tr z447.forward).tr z284.forward).tr z283).tr z464).tr z419.forward).tr z448).tr z470) n65
  have z473 : Edge H r156 e r99 := recover ((((((((z279.forward.tr z157).tr z274).tr z264.forward).tr z330.forward).tr z472).tr z391.forward).tr z390.forward).tr z389) n66
  have z474 : Edge H r83 e r143 := recover (((z359.forward.tr z330.forward).tr z472).tr z468) n23
  have z475 : Edge H r160 c r66 := recover ((((((((z271.tr z291).tr z292).tr z263.forward).tr z474).tr z435).tr z470).tr z472).tr z400.forward) n67
  have z476 : Edge H r116 a r160 := recover ((((((((z475.tr z271).tr z56.forward).tr z8).tr z101).tr z441.forward).tr z156.forward).tr z6.forward).tr z307) n68
  have z477 : Edge H r106 b r102 := recover (((z466.tr z475).tr z271).tr z287) n10
  have z478 : Edge H r144 e r116 := recover ((((((((z476.tr z475).tr z446.forward).tr z451.forward).tr z477).tr z465).tr z474).tr z359.forward).tr z361) n69
  have z479 : Edge H r116 b r159 := recover (((z396.forward.tr z100.forward).tr z361).tr z478) n42
  have z480 : Edge H r150 1 r116 := ((((((((((z476.tr z398.forward).tr z93.forward).tr z278.forward).tr z277.forward).tr z101).tr z434.forward).tr z359.forward).tr z459.forward).tr z457).loop n65).sym
  have z481 : Edge H r116 a⁻¹ r99 := (z480.left z457.back)
  have z482 : Edge H r116 c r31 := (z480.left z377.forward)
  have z483 : Edge H r116 f r155 := (z480.left z461)
  have z484 : Edge H r116 e r75 := (z480.left z456.forward)
  have z485 : Edge H r116 e⁻¹ r108 := (z480.left z454)
  have z486 : Edge H r144 1 r108 := (z478.back.join z485)
  have z488 : Edge H r108 c⁻¹ r23 := (z486.left z361.back)
  have z489 : Edge H r108 e r116 := (z486.left z478)
  have z490 : Edge H r139 1 r75 := (z354.join z484)
  have z491 : Edge H r75 b r120 := (z490.left z353)
  have z492 : Edge H r75 c⁻¹ r17 := (z490.left z352.back)
  have z493 : Edge H r75 f⁻¹ r162 := (z490.left z405.back)
  have z494 : Edge H r75 e⁻¹ r116 := (z490.left z354.back)
  have z495 : Edge H r162 1 r121 := (z317.back.join z493).sym
  have z496 : Edge H r121 a r41 := (z495.left z404.forward)
  have z497 : Edge H r121 a⁻¹ r138 := (z495.left z406.back)
  have z498 : Edge H r138 b⁻¹ r124 := recover (((z323.tr z262).tr z316.back).tr z497) n48
  have z499 : Edge H r111 c⁻¹ r66 := recover ((((((((z172.back.tr z260).tr z1).tr z2).tr z289).tr z430).tr z496.back).tr z497).tr z384.back) n70
  have z500 : Edge H r137 1 r65 := ((((((((((z349.back.tr z47.back).tr z298).tr z499).tr z194.back).tr z73.back).tr z292.back).tr z452).tr z447).tr z261).loop n71)
  have z501 : Edge H r65 b⁻¹ r17 := (z500.left z349.back)
  have z502 : Edge H r65 c r120 := (z500.left z350)
  have z503 : Edge H r166 1 r120 := (z419.forward.join z502)
  have z504 : Edge H r120 a r103 := (z503.left z449.forward)
  have z505 : Edge H r120 b r123 := (z503.left z448)
  have z506 : Edge H r120 c⁻¹ r65 := (z503.left z419)
  have z507 : Edge H r120 e⁻¹ r41 := (z503.left z418.back)
  have z508 : Edge H r121 b⁻¹ r99 := recover (((z280.tr z311).tr z507).tr z496.back) n48
  have z510 : Edge H r140 1 r106 := ((((((((((z375.back.tr z314).tr z507).tr z101.back).tr z72.back).tr z3.back).tr z271.back).tr z273.back).tr z465.back).tr z477.back).loop n73)
  have z512 : Edge H r106 c r17 := (z510.left z355.forward)
  have z513 : Edge H r138 1 r98 := ((((((((((z498.tr z323).tr z270).tr z501).tr z31.back).tr z6).tr z311).tr z507).tr z101.back).tr z277).loop n74)
  have z515 : Edge H r98 b r17 := (z513.left z351.forward)
  have z516 : Edge H r98 b⁻¹ r124 := (z513.left z498)
  have z518 : Edge H r107 c⁻¹ r97 := recover ((((((((z313.forward.tr z507).tr z441.forward).tr z274.back).tr z207).tr z269).tr z196.forward).tr z270).tr z290.forward) n75
  have z519 : Edge H r143 b⁻¹ r157 := recover ((((((((z390.forward.tr z206).tr z491).tr z507).tr z441.forward).tr z261).tr z172).tr z475.back).tr z436.forward) n76
  have z521 : Edge H r136 1 r79 := ((((((((((z207.back.tr z312.forward).tr z507).tr z434.forward).tr z519).tr z392.forward).tr z261).tr z290.forward).tr z332.back).tr z346).loop n51).sym
  have z527 : Edge H r79 e r11 := (z521.left z343.forward)
  have z528 : Edge H r117 1 r11 := (z439.join z527)
  have z529 : Edge H r11 c r6 := (z528.left z308.forward)
  have z530 : Edge H r11 e⁻¹ r79 := (z528.left z439.back)
  have z531 : Edge H r6 1 r2 := (z14.forward.join z529).sym
  have z532 : Edge H r2 a r5 := (z531.left z5.forward)
  have z540 : Edge H r2 e⁻¹ r23 := (z531.left z48)
  have z541 : Edge H r105 1 r23 := (z286.join z540)
  have z543 : Edge H r23 b⁻¹ r147 := (z541.left z413.back)
  have z544 : Edge H r23 e r2 := (z541.left z286.forward)
  have z545 : Edge H r147 1 r143 := (z359.join z543).sym
  have z547 : Edge H r143 c r119 := (z545.left z369)
  have z548 : Edge H r143 f⁻¹ r125 := (z545.left z414.back)
  have z549 : Edge H r160 1 r125 := (z436.join z548)
  have z554 : Edge H r125 e r38 := (z549.left z398.forward)
  have z555 : Edge H r125 e⁻¹ r102 := (z549.left z466.back)
  have z556 : Edge H r107 1 r38 := (z326.join z554)
  have z560 : Edge H r38 c⁻¹ r97 := (z556.left z518)
  have z561 : Edge H r38 f r3 := (z556.left z289.forward)
  have z563 : Edge H r38 e r101 := (z556.left z431)
  have z564 : Edge H r38 e⁻¹ r125 := (z556.left z326.back)
  have z565 : Edge H r101 1 r7 := (z93.forward.join z563).sym
  have z566 : Edge H r7 a r2 := (z565.left z282.forward)
  have z567 : Edge H r7 c r126 := (z565.left z471)
  have z568 : Edge H r126 1 r99 := (z280.forward.join z567).sym
  have z570 : Edge H r99 b r148 := (z568.left z412)
  have z571 : Edge H r99 e⁻¹ r123 := (z568.left z410.back)
  have z572 : Edge H r156 1 r123 := (z473.back.join z571)
  have z573 : Edge H r123 c⁻¹ r38 := (z572.left z389.back)
  have z574 : Edge H r123 e r99 := (z572.left z473)
  have z575 : Edge H r148 1 r121 := (z508.forward.join z570).sym
  have z577 : Edge H r121 f r129 := (z575.left z371)
  have z578 : Edge H r129 1 r75 := (z317.join z577).sym
  have z579 : Edge H r75 c⁻¹ r104 := (z578.left z333.back)
  have z580 : Edge H r75 e⁻¹ r9 := (z578.left z331.back)
  have z581 : Edge H r116 1 r9 := (z494.join z580)
  have z582 : Edge H r9 a⁻¹ r99 := (z581.left z481)
  have z583 : Edge H r9 b r159 := (z581.left z479)
  have z584 : Edge H r9 c r31 := (z581.left z482)
  have z585 : Edge H r9 f r155 := (z581.left z483)
  have z586 : Edge H r9 e r75 := (z581.left z494.forward)
  have z587 : Edge H r9 e⁻¹ r108 := (z581.left z489.back)
  have z588 : Edge H r130 1 r108 := (z334.join z587)
  have z590 : Edge H r108 e r9 := (z588.left z334.forward)
  have z591 : Edge H r155 1 r65 := (z272.join z585).sym
  have z592 : Edge H r65 b r38 := (z591.left z387.forward)
  have z593 : Edge H r65 c⁻¹ r118 := (z591.left z388)
  have z594 : Edge H r118 1 r102 := (z464.back.join z593).sym
  have z595 : Edge H r102 b r157 := (z594.left z394.forward)
  have z596 : Edge H r127 1 r31 := (z328.join z584)
  have z597 : Edge H r31 c r133 := (z596.left z339.forward)
  have z598 : Edge H r31 c⁻¹ r9 := (z596.left z328.back)
  have z599 : Edge H r31 f r146 := (z596.left z367.forward)
  have z600 : Edge H r151 1 r146 := (z378.join z599)
  have z602 : Edge H r146 f⁻¹ r31 := (z600.left z378.back)
  have z603 : Edge H r149 1 r133 := (z372.join z597)
  have z606 : Edge H r133 b r119 := (z603.left z376)
  have z608 : Edge H r133 e⁻¹ r60 := (z603.left z374.back)
  have z609 : Edge H r159 1 r41 := (z108.join z583).sym
  have z611 : Edge H r41 f r38 := (z609.left z396.forward)
  have z613 : Edge H r104 1 r17 := (z492.join z579).sym
  have z614 : Edge H r17 b⁻¹ r131 := (z613.left z348.back)
  have z615 : Edge H r17 e⁻¹ r2 := (z613.left z285.back)
  have z616 : Edge H r131 1 r98 := (z515.back.join z614).sym
  have z617 : Edge H r98 a⁻¹ r11 := (z616.left z335.back)
  have z618 : Edge H r158 1 r3 := (z395.join z561)
  have z619 : Edge H r3 f⁻¹ r38 := (z618.left z395.back)
  have z620 : Edge H r157 1 r97 := (z390.join z560)
  have z622 : Edge H r97 b r143 := (z620.left z519.forward)
  have z623 : Edge H r97 b⁻¹ r102 := (z620.left z595.back)
  have z624 : Edge H r97 c r38 := (z620.left z390.forward)
  have z625 : Edge H r97 e r57 := (z620.left z392.forward)
  have z626 : Edge H r132 1 r57 := (z337.forward.join z625)
  have z627 : Edge H r57 a r11 := (z626.left z336.forward)
  have z628 : Edge H r57 e⁻¹ r97 := (z626.left z337)
  have z629 : Edge H r143 1 r74 := (z276.join z622).sym
  have z630 : Edge H r74 b r23 := (z629.left z359.forward)
  have z632 : Edge H r74 c⁻¹ r41 := (z629.left z434)
  have z635 : Edge H r74 e⁻¹ r83 := (z629.left z474.back)
  have z636 : Edge H r83 1 r75 := (z196.join z635).sym
  have z639 : Edge H r75 b⁻¹ r5 := (z636.left z263)
  have z640 : Edge H r75 c r57 := (z636.left z218.forward)
  have z643 : Edge H r75 f⁻¹ r102 := (z636.left z465.back)
  have z644 : Edge H r121 1 r102 := (z317.back.join z643)
  have z645 : Edge H r102 a r41 := (z644.left z496)
  have z649 : Edge H r102 c⁻¹ r8 := (z644.left z315.back)
  have z650 : Edge H r102 f r75 := (z644.left z317)
  have z651 : Edge H r102 e r60 := (z644.left z316)
  have z652 : Edge H r125 1 r60 := (z555.forward.join z651)
  have z653 : Edge H r60 a⁻¹ r9 := (z652.left z325.back)
  have z656 : Edge H r60 e r38 := (z652.left z564.forward)
  have z657 : Edge H r60 e⁻¹ r102 := (z652.left z555)
  have z658 : Edge H r133 1 r38 := (z608.forward.join z656)
  have z660 : Edge H r38 b r119 := (z658.left z606)
  have z663 : Edge H r38 f⁻¹ r141 := (z658.left z357.back)
  have z664 : Edge H r38 e⁻¹ r60 := (z658.left z608)
  have z665 : Edge H r141 1 r41 := (z611.back.join z663).sym
  have z667 : Edge H r41 e⁻¹ r17 := (z665.left z356.back)
  have z668 : Edge H r122 1 r17 := (z426.join z667)
  have z673 : Edge H r17 f⁻¹ r8 := (z668.left z318.back)
  have z674 : Edge H r17 e r41 := (z668.left z426.forward)
  have z675 : Edge H r134 1 r8 := (z341.back.join z673)
  have z677 : Edge H r8 f r17 := (z675.left z341)
  have z678 : Edge H r8 f⁻¹ r11 := (z675.left z340.back)
  have z679 : Edge H r123 1 r11 := (z320.join z678)
  have z681 : Edge H r11 b r128 := (z679.left z470)
  have z682 : Edge H r11 b⁻¹ r120 := (z679.left z505.back)
  have z683 : Edge H r11 c⁻¹ r38 := (z679.left z573)
  have z684 : Edge H r11 f r8 := (z679.left z320.forward)
  have z685 : Edge H r11 e r99 := (z679.left z574)
  have z686 : Edge H r135 1 r99 := (z342.join z685)
  have z687 : Edge H r99 e⁻¹ r11 := (z686.left z342.back)
  have z688 : Edge H r120 1 r44 := (z128.join z682).sym
  have z689 : Edge H r44 a r103 := (z688.left z504)
  have z690 : Edge H r44 a⁻¹ r60 := (z688.left z312)
  have z691 : Edge H r44 b⁻¹ r75 := (z688.left z491.back)
  have z692 : Edge H r44 c⁻¹ r65 := (z688.left z506)
  have z693 : Edge H r44 f r7 := (z688.left z311.forward)
  have z694 : Edge H r44 f⁻¹ r97 := (z688.left z313)
  have z695 : Edge H r44 e r111 := (z688.left z314.forward)
  have z696 : Edge H r44 e⁻¹ r41 := (z688.left z507)
  have z697 : Edge H r128 1 r4 := (z30.forward.join z681).sym
  have z699 : Edge H r4 f⁻¹ r23 := (z697.left z330)
  have z700 : Edge H r111 1 r23 := (z298.join z699)
  have z704 : Edge H r23 f r4 := (z700.left z298.forward)
  have z706 : Edge H r23 e⁻¹ r44 := (z700.left z695.back)
  have z707 : Edge H r146 1 r44 := (z365.join z706)
  have z709 : Edge H r44 f⁻¹ r31 := (z707.left z602)
  have z710 : Edge H r44 e r23 := (z707.left z365.forward)
  have z711 : Edge H r97 1 r31 := (z694.join z709)
  have z713 : Edge H r31 b r74 := (z711.left z276)
  have z714 : Edge H r31 b⁻¹ r102 := (z711.left z623)
  have z715 : Edge H r31 c r38 := (z711.left z624)
  have z716 : Edge H r31 c⁻¹ r110 := (z711.left z297.back)
  have z717 : Edge H r31 f r44 := (z711.left z694.forward)
  have z718 : Edge H r31 f⁻¹ r1 := (z711.left z275.back)
  have z719 : Edge H r31 e r57 := (z711.left z628.forward)
  have z720 : Edge H r153 1 r57 := (z381.join z719)
  have z721 : Edge H r57 e r124 := (z720.left z382)
  have z722 : Edge H r57 e⁻¹ r31 := (z720.left z381.back)
  have z723 : Edge H r124 1 r103 := (z447.forward.join z721).sym
  have z724 : Edge H r103 a r99 := (z723.left z469)
  have z725 : Edge H r103 b r98 := (z723.left z516.forward)
  have z726 : Edge H r103 c⁻¹ r74 := (z723.left z323)
  have z727 : Edge H r103 f⁻¹ r79 := (z723.left z324)
  have z728 : Edge H r103 e r8 := (z723.left z322.forward)
  have z729 : Edge H r79 1 r66 := (z446.join z727).sym
  have z730 : Edge H r66 b r7 := (z729.left z265)
  have z731 : Edge H r66 b⁻¹ r41 := (z729.left z217.back)
  have z732 : Edge H r66 c r23 := (z729.left z438)
  have z733 : Edge H r66 c⁻¹ r60 := (z729.left z207.back)
  have z734 : Edge H r66 f⁻¹ r75 := (z729.left z269)
  have z735 : Edge H r66 e r11 := (z729.left z530.forward)
  have z736 : Edge H r108 1 r98 := (z452.forward.join z725)
  have z737 : Edge H r98 a r102 := (z736.left z463.forward)
  have z738 : Edge H r98 b⁻¹ r103 := (z736.left z452)
  have z739 : Edge H r98 c r5 := (z736.left z292)
  have z740 : Edge H r98 c⁻¹ r23 := (z736.left z488)
  have z741 : Edge H r98 e r9 := (z736.left z590)
  have z742 : Edge H r98 e⁻¹ r3 := (z736.left z291.back)
  have z743 : Edge H r106 1 r99 := (z451.forward.join z724)
  have z744 : Edge H r99 a⁻¹ r103 := (z743.left z451)
  have z745 : Edge H r99 b r102 := (z743.left z477)
  have z746 : Edge H r99 c r17 := (z743.left z512)
  have z747 : Edge H r99 f r5 := (z743.left z288)
  have z748 : Edge H r99 f⁻¹ r3 := (z743.left z287.back)
  have z749 : Edge H r152 1 r1 := (z380.join z718)
  have z750 : Edge H r1 f r31 := (z749.left z380.forward)
  have z751 : Edge H r110 1 r9 := (z598.join z716).sym
  have z752 : Edge H r9 f⁻¹ r4 := (z751.left z296.back)
  have z754 : Edge H r154 1 r119 := (z385.join z660)
  have z755 : Edge H r119 b⁻¹ r38 := (z754.left z385.back)
  have z756 : Edge H r119 1 r103 := (z445.forward.join z547).sym
  have z757 : Edge H r103 b⁻¹ r38 := (z756.left z755)
  have z758 : Edge H r100 1 r5 := (z281.join z532)
  have z759 : Edge H r5 a⁻¹ r2 := (z758.left z281.back)
  let R : Fin 25 → G := ![r1,r2,r3,r4,r5,r7,r8,r9,r11,r17,r23,r31,r38,r41,r44,r57,r60,r65,r66,r74,r75,r98,r99,r102,r103]
  apply cover five H a b c f e R rfl
  intro i
  fin_cases i
  · exact ⟨20,16,13,11,17,z267.forward,z157,z101,z750,z260.forward⟩
  · exact ⟨4,0,7,23,9,z759.forward,z1.forward,z9,z283,z615.forward⟩
  · exact ⟨3,1,6,22,21,z3,z2.forward,z56.forward,z748.forward,z742.forward⟩
  · exact ⟨9,4,0,7,23,z47,z4,z72,z752.forward,z467.forward⟩
  · exact ⟨17,20,16,13,11,z171,z639.forward,z170,z428,z73⟩
  · exact ⟨1,6,22,21,3,z566,z7,z280.forward,z278.forward,z144.forward⟩
  · exact ⟨0,7,23,9,4,z8,z13,z649.forward,z677,z148⟩
  · exact ⟨16,13,11,17,20,z653.forward,z108,z598.forward,z272,z586⟩
  · exact ⟨21,3,1,6,22,z617.forward,z30.forward,z14.forward,z684,z687.forward⟩
  · exact ⟨11,17,20,16,13,z92,z501.forward,z492.forward,z266,z674⟩
  · exact ⟨6,22,21,3,1,z52.forward,z459.forward,z740.forward,z704,z544⟩
  · exact ⟨18,19,12,14,15,z194,z713,z715,z717,z722.forward⟩
  · exact ⟨10,24,8,2,5,z100.forward,z757.forward,z683.forward,z619.forward,z93.forward⟩
  · exact ⟨15,18,19,12,14,z441.forward,z731.forward,z632.forward,z611,z696.forward⟩
  · exact ⟨24,8,2,5,10,z689,z128.forward,z109.forward,z693,z710⟩
  · exact ⟨8,2,5,10,24,z627,z149.forward,z156.forward,z264.forward,z447.forward⟩
  · exact ⟨14,15,18,19,12,z690.forward,z274,z733.forward,z262.forward,z664.forward⟩
  · exact ⟨19,12,14,15,18,z270.forward,z592,z692.forward,z261.forward,z172⟩
  · exact ⟨2,5,10,24,8,z271,z730,z732,z446.forward,z735⟩
  · exact ⟨5,10,24,8,2,z195.forward,z630,z726.forward,z268.forward,z259.forward⟩
  · exact ⟨12,14,15,18,19,z206.forward,z691.forward,z640,z734.forward,z196.forward⟩
  · exact ⟨23,9,4,0,7,z737,z515,z739,z277.forward,z741⟩
  · exact ⟨7,23,9,4,0,z582.forward,z745,z746,z747,z279.forward⟩
  · exact ⟨13,11,17,20,16,z645,z714.forward,z464,z650,z657.forward⟩
  · exact ⟨22,21,3,1,6,z744.forward,z738.forward,z444,z284.forward,z728⟩
end Raw

open Subgroup
variable {G : Type*} [Group G]

private theorem shear_one (x y : G) (m : ℕ) :
    cj x (x^m*y) = cj x y := by
  have hh : cj x (x^m) = x := by
    unfold cj
    rw [mul_assoc, ((Commute.refl x).pow_right m).eq, inv_mul_cancel_left]
  rw [show cj x (x^m*y) = cj (cj x (x^m)) y by unfold cj; group, hh]

private theorem shear_two (x y : G) (m : ℕ) :
    cj x ((x^m*y)^2) = cj (cj x (y^2)) ((cj x y)^m) := by
  have pow : (cj x y)^m = cj (x^m) y := by
    simpa [MulAut.conj_apply, cj] using (map_pow (MulAut.conj y⁻¹) x m).symm
  rw [pow, show cj x ((x^m*y)^2) = cj (cj x (x^m*y)) (x^m*y) by
    rw [pow_two]; unfold cj; group, shear_one]
  rw [pow_two]
  unfold cj; group

private theorem inv_cj (x y : G) : cj x⁻¹ y = (cj x y)⁻¹ := by
  unfold cj; group

private theorem shifted_reflected (five : Five G) (x y : G) (m : ℕ) :
    shifted x y m true = Raw.ref x (cj x y) (cj x (y^4)) m := by
  have raw (a b : G) : g (cj a b) b⁻¹ = a⁻¹ * cj a b⁻¹ * a⁻¹ * cj a b := by
    unfold g Words.c cm cj; group
  simp only [shifted, reflected, ite_true, raw]
  simp only [Words.D, Words.c, cm, shear_one,
    Raw.ref, Raw.D, Raw.powFour five]
  unfold cj; group

private theorem shifted_plain (x y : G) (m : ℕ) :
    shifted x y m false = Raw.base x (cj x y) (cj x (y^2)) m := by
  have raw (a b : G) : g a b = (cj a b)⁻¹ * cj a (b^2) * (cj a b)⁻¹ * a := by
    unfold g Words.c cm cj; group
  simp only [shifted,reflected,Bool.false_eq_true,ite_false,raw,shear_one,shear_two,Raw.base]

/-- At most 25 relative cosets in the normal closure of x. -/
theorem relative {x y : G} (h : Five G) (H : Subgroup G)
    (hT : Words.T x y ∈ H) (ho : ∀ (m : ℕ) (e r : Bool), orbit x y m e r ∈ H) :
    H.IsFiniteRelIndex (Normalizer.N y x) ∧ H.relIndex (Normalizer.N y x) ≤ 25 := by
  have link (k : ℕ) : cj (cj x (y^k)) y = cj x (y^(k+1)) := by
    rw [pow_succ]; unfold cj; group
  unfold Normalizer.N Normalizer.b Normalizer.c Normalizer.f Normalizer.e
  refine Raw.table h H x (cj x y) (cj x (y^2)) (cj x (y^3)) (cj x (y^4))
    y rfl ?_ (link 2) (link 3) ?_ hT ?_ ?_ ?_ ?_
  · simpa only [pow_one] using link 1
  · rw [link 4, h]; simp [cj]
  · intro m
    simpa only [orbit,Bool.false_eq_true,ite_false,shifted_plain] using ho m false false
  · intro m
    simpa only [orbit, ite_true, shifted_plain, inv_cj, Raw.K, Raw.D, Words.D, Words.c, cm] using ho m true false
  · intro m
    simpa only [orbit,Bool.false_eq_true,ite_false,shifted_reflected h] using ho m false true
  · intro m
    simpa only [orbit, ite_true, shifted_reflected h, inv_cj, Raw.K, Raw.D, Words.D, Words.c, cm] using ho m true true

theorem table {x y : G} (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (H : Subgroup G) (hT : Words.T x y ∈ H)
    (ho : ∀ (m : ℕ) (e r : Bool), orbit x y m e r ∈ H) : H.FiniteIndex := by
  have hyx : closure ({y,x} : Set G) = ⊤ := by rw [Set.pair_comm, gen]
  have hi := isFiniteRelIndex_top_iff.mpr (Normalizer.finiteN h y x hyx)
  exact isFiniteRelIndex_top_iff.mp ((relative h H hT ho).1.trans hi)

end Burnside.Old

end Burnside5
