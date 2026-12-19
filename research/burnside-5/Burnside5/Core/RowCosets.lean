-- Burnside5/Core/RowCosets.lean
import Burnside5.Core.Row
import Burnside5.Core.Normalizer
import Burnside5.Core.SquareIndex

namespace Burnside5

/-!
Right-coset certificate for the row subgroup. Every edge below is a proof
of membership in H, and all input words follow from the five-power law
and the three stated families. No decision procedure is trusted.
-/
namespace Burnside.Row
namespace Table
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
    H.IsFiniteRelIndex (closure ({a,b,c,f,e} : Set G)) := by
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
  apply Finite.of_injective rep
  intro u v huv
  have hu := key u
  rw [huv] at hu
  have eq : (↑(Quotient.out u : B) : Q) = ↑(Quotient.out v : B) := by
    apply QuotientGroup.eq.mpr
    have hv := hu.symm.trans (key v)
    rw [QuotientGroup.eq] at hv
    exact hv
  exact (Quotient.out_eq u).symm.trans (eq.trans (Quotient.out_eq v))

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

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 8192 in
set_option linter.unusedSimpArgs false in
theorem table (five : Five G) (H : Subgroup G) (a b c f e y : G)
    (ha : cj a y=b) (hb : cj b y=c) (hc : cj c y=f) (hf : cj f y=e) (he : cj e y=a)
    (sa : ∀ m : ℕ, cj (a⁻¹*b) (a^m) ∈ H)
    (sb : ∀ m : ℕ, (cj c (b^m))⁻¹ * cj e (a^m)⁻¹ ∈ H)
    (sc : ∀ m : ℕ, cj ((cj c (b^m))⁻¹ * cj e (a^m)⁻¹) (cj c (b^m)) ∈ H) :
    H.IsFiniteRelIndex (closure ({a,b,c,f,e} : Set G)) := by
  have n0 : b⁻¹*b⁻¹*b⁻¹*b⁻¹*b⁻¹ = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b⁻¹) (y^(0:ℕ))
  have n1 : c⁻¹*b⁻¹*a⁻¹*e⁻¹*f⁻¹ = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c⁻¹) (y^(4:ℕ))
  have n2 : f⁻¹*a⁻¹*c⁻¹*e⁻¹*b⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f⁻¹) (y^(2:ℕ))
  have n3 : a⁻¹*f⁻¹*b⁻¹*e⁻¹*c⁻¹ = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a⁻¹) (y^(3:ℕ))
  have n4 : f⁻¹*e⁻¹*a⁻¹*b⁻¹*c⁻¹ = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f⁻¹) (y^(1:ℕ))
  have n5 : e*a*b*c*f = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e) (y^(1:ℕ))
  have n6 : c*b*a*e*f = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c) (y^(4:ℕ))
  have n7 : b⁻¹*a⁻¹*e⁻¹*f⁻¹*c⁻¹ = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b⁻¹) (y^(4:ℕ))
  have n8 : f⁻¹*f⁻¹*c⁻¹*c⁻¹*b⁻¹*b⁻¹*a⁻¹*a⁻¹*e⁻¹*e⁻¹ = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f⁻¹*f⁻¹) (y^(4:ℕ))
  have n9 : a⁻¹*b⁻¹*c⁻¹*f⁻¹*e⁻¹ = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a⁻¹) (y^(1:ℕ))
  have n10 : f⁻¹*f⁻¹*e⁻¹*e⁻¹*a⁻¹*a⁻¹*b⁻¹*b⁻¹*c⁻¹*c⁻¹ = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f⁻¹*f⁻¹) (y^(1:ℕ))
  have n11 : b⁻¹*c⁻¹*f⁻¹*e⁻¹*a⁻¹ = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b⁻¹) (y^(1:ℕ))
  have n12 : a⁻¹*e⁻¹*f⁻¹*c⁻¹*b⁻¹ = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a⁻¹) (y^(4:ℕ))
  have n13 : b*b*b*b*b = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b) (y^(0:ℕ))
  have n14 : a⁻¹*a⁻¹*a⁻¹*a⁻¹*a⁻¹ = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a⁻¹) (y^(0:ℕ))
  have n15 : c⁻¹*c⁻¹*c⁻¹*c⁻¹*c⁻¹ = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c⁻¹) (y^(0:ℕ))
  have n16 : e⁻¹*e⁻¹*e⁻¹*e⁻¹*e⁻¹ = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e⁻¹) (y^(0:ℕ))
  have n17 : c*c*c*c*c = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c) (y^(0:ℕ))
  have n18 : f*e*e*a*a*b*b*c*c*f = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f*e) (y^(1:ℕ))
  have n19 : b*f*f*a*a*c*c*e*e*b = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b*f) (y^(2:ℕ))
  have n20 : f*f*f*f*f = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f) (y^(0:ℕ))
  have n21 : c*b⁻¹*e*f⁻¹*b*a⁻¹*f*c⁻¹*a*e⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c*b⁻¹) (y^(2:ℕ))
  have n22 : a⁻¹*a⁻¹*c⁻¹*c⁻¹*e⁻¹*e⁻¹*b⁻¹*b⁻¹*f⁻¹*f⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a⁻¹*a⁻¹) (y^(2:ℕ))
  have n23 : c⁻¹*e⁻¹*b⁻¹*f⁻¹*a⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c⁻¹) (y^(2:ℕ))
  have n24 : a⁻¹*c*b⁻¹*f*c⁻¹*e*f⁻¹*a*e⁻¹*b = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a⁻¹*c) (y^(1:ℕ))
  have n26 : e*e*e*e*e = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e) (y^(0:ℕ))
  have n27 : f*f*b*b*e*e*c*c*a*a = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f*f) (y^(3:ℕ))
  have n28 : a*a*a*a*a = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a) (y^(0:ℕ))
  have n29 : f*f*a*a*c*c*e*e*b*b = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f*f) (y^(2:ℕ))
  have n30 : a*e⁻¹*f*c⁻¹*b*a⁻¹*e*f⁻¹*c*b⁻¹ = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a*e⁻¹) (y^(3:ℕ))
  have n31 : e⁻¹*a⁻¹*b⁻¹*c⁻¹*f⁻¹ = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e⁻¹) (y^(1:ℕ))
  have n32 : e⁻¹*b*f⁻¹*a*c⁻¹*e*b⁻¹*f*a⁻¹*c = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e⁻¹*b) (y^(4:ℕ))
  have n33 : e*b*f*a*c = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e) (y^(2:ℕ))
  have n34 : c*a*f*b*e = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c) (y^(3:ℕ))
  have n35 : c*c*b*b*a*a*e*e*f*f = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c*c) (y^(4:ℕ))
  have n36 : e*e*a*a*b*b*c*c*f*f = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e*e) (y^(1:ℕ))
  have n37 : f⁻¹*e⁻¹*e⁻¹*a⁻¹*a⁻¹*b⁻¹*b⁻¹*c⁻¹*c⁻¹*f⁻¹ = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f⁻¹*e⁻¹) (y^(1:ℕ))
  have n38 : b⁻¹*a⁻¹*f⁻¹*c⁻¹*a⁻¹*e⁻¹*c⁻¹*b⁻¹*e⁻¹*f⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b⁻¹*a⁻¹) (y^(2:ℕ))
  have n39 : f⁻¹*b⁻¹*e⁻¹*c⁻¹*a⁻¹ = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f⁻¹) (y^(3:ℕ))
  have n40 : f⁻¹*f⁻¹*b⁻¹*b⁻¹*e⁻¹*e⁻¹*c⁻¹*c⁻¹*a⁻¹*a⁻¹ = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f⁻¹*f⁻¹) (y^(3:ℕ))
  have n41 : c⁻¹*b*e⁻¹*f*b⁻¹*a*f⁻¹*c*a⁻¹*e = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c⁻¹*b) (y^(2:ℕ))
  have n42 : f⁻¹*a⁻¹*a⁻¹*c⁻¹*c⁻¹*e⁻¹*e⁻¹*b⁻¹*b⁻¹*f⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f⁻¹*a⁻¹) (y^(2:ℕ))
  have n43 : b⁻¹*e⁻¹*f⁻¹*b⁻¹*a⁻¹*f⁻¹*c⁻¹*a⁻¹*e⁻¹*c⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b⁻¹*e⁻¹) (y^(2:ℕ))
  have n44 : c⁻¹*a⁻¹*c⁻¹*a⁻¹*c⁻¹*a⁻¹*c⁻¹*a⁻¹*c⁻¹*a⁻¹ = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c⁻¹*a⁻¹) (y^(0:ℕ))
  have n45 : a⁻¹*b⁻¹*f⁻¹*e⁻¹*b⁻¹*c⁻¹*e⁻¹*a⁻¹*c⁻¹*f⁻¹ = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a⁻¹*b⁻¹) (y^(3:ℕ))
  have n46 : b⁻¹*c*e⁻¹*a*c⁻¹*f*a⁻¹*b*f⁻¹*e = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b⁻¹*c) (y^(3:ℕ))
  have n47 : e⁻¹*a*f⁻¹*e*c⁻¹*f*b⁻¹*c*a⁻¹*b = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e⁻¹*a) (y^(4:ℕ))
  have n48 : c*a*e*c*b*e*f*b*a*f = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c*a) (y^(2:ℕ))
  have n49 : f⁻¹*a⁻¹*e⁻¹*b⁻¹*a⁻¹*c⁻¹*b⁻¹*f⁻¹*c⁻¹*e⁻¹ = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f⁻¹*a⁻¹) (y^(1:ℕ))
  have n50 : f⁻¹*f⁻¹*f⁻¹*f⁻¹*f⁻¹ = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f⁻¹) (y^(0:ℕ))
  have n51 : e⁻¹*f⁻¹*c⁻¹*b⁻¹*a⁻¹ = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e⁻¹) (y^(4:ℕ))
  have n52 : f⁻¹*f⁻¹*a⁻¹*a⁻¹*c⁻¹*c⁻¹*e⁻¹*e⁻¹*b⁻¹*b⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f⁻¹*f⁻¹) (y^(2:ℕ))
  have n53 : f⁻¹*a⁻¹*f⁻¹*a⁻¹*f⁻¹*a⁻¹*f⁻¹*a⁻¹*f⁻¹*a⁻¹ = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f⁻¹*a⁻¹) (y^(0:ℕ))
  have n54 : f*a⁻¹*f*a⁻¹*f*a⁻¹*f*a⁻¹*f*a⁻¹ = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f*a⁻¹) (y^(0:ℕ))
  have n55 : e⁻¹*b⁻¹*f⁻¹*a⁻¹*c⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e⁻¹) (y^(2:ℕ))
  have n56 : a⁻¹*f⁻¹*a⁻¹*f⁻¹*a⁻¹*f⁻¹*a⁻¹*f⁻¹*a⁻¹*f⁻¹ = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a⁻¹*f⁻¹) (y^(0:ℕ))
  have n57 : c⁻¹*f*e⁻¹*a*b⁻¹*c*f⁻¹*e*a⁻¹*b = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c⁻¹*f) (y^(2:ℕ))
  have n58 : a⁻¹*c*a⁻¹*c*a⁻¹*c*a⁻¹*c*a⁻¹*c = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a⁻¹*c) (y^(0:ℕ))
  have n59 : b*a⁻¹*c*b⁻¹*f*c⁻¹*e*f⁻¹*a*e⁻¹ = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b*a⁻¹) (y^(1:ℕ))
  have n60 : b⁻¹*f⁻¹*f⁻¹*a⁻¹*a⁻¹*c⁻¹*c⁻¹*e⁻¹*e⁻¹*b⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b⁻¹*f⁻¹) (y^(2:ℕ))
  have n61 : c⁻¹*c⁻¹*a⁻¹*a⁻¹*f⁻¹*f⁻¹*b⁻¹*b⁻¹*e⁻¹*e⁻¹ = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (c⁻¹*c⁻¹) (y^(3:ℕ))
  have n62 : b⁻¹*f⁻¹*e⁻¹*b⁻¹*c⁻¹*e⁻¹*a⁻¹*c⁻¹*f⁻¹*a⁻¹ = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (b⁻¹*f⁻¹) (y^(3:ℕ))
  have n63 : a⁻¹*f⁻¹*c⁻¹*a⁻¹*e⁻¹*c⁻¹*b⁻¹*e⁻¹*f⁻¹*b⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a⁻¹*f⁻¹) (y^(2:ℕ))
  have n64 : f⁻¹*a*f⁻¹*a*f⁻¹*a*f⁻¹*a*f⁻¹*a = 1 := by
    simpa only [cjpower0, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f⁻¹*a) (y^(0:ℕ))
  have n65 : a⁻¹*f*c⁻¹*a*e⁻¹*c*b⁻¹*e*f⁻¹*b = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a⁻¹*f) (y^(2:ℕ))
  have n66 : f*b*c*a*b*e*a*f*e*c = 1 := by
    simpa only [cjpower4, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f*b) (y^(4:ℕ))
  have n67 : a*c*f*a*b*f*e*b*c*e = 1 := by
    simpa only [cjpower3, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a*c) (y^(3:ℕ))
  have n68 : a*f⁻¹*c*a⁻¹*e*c⁻¹*b*e⁻¹*f*b⁻¹ = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a*f⁻¹) (y^(2:ℕ))
  have n69 : a*c*c*e*e*b*b*f*f*a = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a*c) (y^(2:ℕ))
  have n70 : a*f*c*a*e*c*b*e*f*b = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a*f) (y^(2:ℕ))
  have n71 : a*e*c*b*e*f*b*a*f*c = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a*e) (y^(2:ℕ))
  have n72 : a*b*c*f*e = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (a) (y^(1:ℕ))
  have n73 : e*e*b*b*f*f*a*a*c*c = 1 := by
    simpa only [cjpower2, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (e*e) (y^(2:ℕ))
  have n74 : f*a*e*b*a*c*b*f*c*e = 1 := by
    simpa only [cjpower1, cjMul, cjInv, ha, hb, hc, hf, he, mul_assoc] using norm five (f*a) (y^(1:ℕ))
  have s0 : a⁻¹*b ∈ H := by
    simpa only [powFour five, powThree five, pow_two, pow_one, pow_zero, cj, mul_inv_rev, inv_one, inv_inv, one_mul, mul_one, mul_assoc] using sa 0
  have s1 : c⁻¹*e ∈ H := by
    simpa only [powFour five, powThree five, pow_two, pow_one, pow_zero, cj, mul_inv_rev, inv_one, inv_inv, one_mul, mul_one, mul_assoc] using sb 0
  have s2 : c⁻¹*c⁻¹*e*c ∈ H := by
    simpa only [powFour five, powThree five, pow_two, pow_one, pow_zero, cj, mul_inv_rev, inv_one, inv_inv, one_mul, mul_one, mul_assoc] using sc 0
  have s3 : a⁻¹*a⁻¹*b*a ∈ H := by
    simpa only [powFour five, powThree five, pow_two, pow_one, pow_zero, cj, mul_inv_rev, inv_one, inv_inv, one_mul, mul_one, mul_assoc] using sa 1
  have s4 : b⁻¹*c⁻¹*b*a*e*a⁻¹ ∈ H := by
    simpa only [powFour five, powThree five, pow_two, pow_one, pow_zero, cj, mul_inv_rev, inv_one, inv_inv, one_mul, mul_one, mul_assoc] using sb 1
  have s5 : b⁻¹*c⁻¹*b*b⁻¹*c⁻¹*b*a*e*a⁻¹*b⁻¹*c*b ∈ H := by
    simpa only [powFour five, powThree five, pow_two, pow_one, pow_zero, cj, mul_inv_rev, inv_one, inv_inv, one_mul, mul_one, mul_assoc] using sc 1
  have s6 : a*a⁻¹*b*a⁻¹ ∈ H := by
    simpa only [powFour five, powThree five, pow_two, pow_one, pow_zero, cj, mul_inv_rev, inv_one, inv_inv, one_mul, mul_one, mul_assoc] using sa 4
  have s7 : b*c⁻¹*b⁻¹*a⁻¹*e*a ∈ H := by
    simpa only [powFour five, powThree five, pow_two, pow_one, pow_zero, cj, mul_inv_rev, inv_one, inv_inv, one_mul, mul_one, mul_assoc] using sb 4
  have s8 : b*c⁻¹*b⁻¹*b*c⁻¹*b⁻¹*a⁻¹*e*a*b*c*b⁻¹ ∈ H := by
    simpa only [powFour five, powThree five, pow_two, pow_one, pow_zero, cj, mul_inv_rev, inv_one, inv_inv, one_mul, mul_one, mul_assoc] using sc 4
  have s9 : a⁻¹*a⁻¹*a⁻¹*b*a*a ∈ H := by
    simpa only [powFour five, powThree five, pow_two, pow_one, pow_zero, cj, mul_inv_rev, inv_one, inv_inv, one_mul, mul_one, mul_assoc] using sa 2
  have s10 : b⁻¹*b⁻¹*c⁻¹*b*b*a*a*e*a⁻¹*a⁻¹ ∈ H := by
    simpa only [powFour five, powThree five, pow_two, pow_one, pow_zero, cj, mul_inv_rev, inv_one, inv_inv, one_mul, mul_one, mul_assoc] using sb 2
  have s11 : b⁻¹*b⁻¹*c⁻¹*b*b*b⁻¹*b⁻¹*c⁻¹*b*b*a*a*e*a⁻¹*a⁻¹*b⁻¹*b⁻¹*c*b*b ∈ H := by
    simpa only [powFour five, powThree five, pow_two, pow_one, pow_zero, cj, mul_inv_rev, inv_one, inv_inv, one_mul, mul_one, mul_assoc] using sc 2
  have s12 : a*a*a⁻¹*b*a⁻¹*a⁻¹ ∈ H := by
    simpa only [powFour five, powThree five, pow_two, pow_one, pow_zero, cj, mul_inv_rev, inv_one, inv_inv, one_mul, mul_one, mul_assoc] using sa 3
  have s13 : b*b*c⁻¹*b⁻¹*b⁻¹*a⁻¹*a⁻¹*e*a*a ∈ H := by
    simpa only [powFour five, powThree five, pow_two, pow_one, pow_zero, cj, mul_inv_rev, inv_one, inv_inv, one_mul, mul_one, mul_assoc] using sb 3
  have s14 : b*b*c⁻¹*b⁻¹*b⁻¹*b*b*c⁻¹*b⁻¹*b⁻¹*a⁻¹*a⁻¹*e*a*a*b*b*c*b⁻¹*b⁻¹ ∈ H := by
    simpa only [powFour five, powThree five, pow_two, pow_one, pow_zero, cj, mul_inv_rev, inv_one, inv_inv, one_mul, mul_one, mul_assoc] using sc 3
  let r1 := (1:G)
  let r2 := r1 * a⁻¹
  have z1 : Edge H r1 a⁻¹ r2 := Edge.lift H r1 a⁻¹
  have z2 : Edge H r2 b r1 := z1.seed s0
  let r3 := r1 * c⁻¹
  have z3 : Edge H r1 c⁻¹ r3 := Edge.lift H r1 c⁻¹
  have z4 : Edge H r3 e r1 := z3.seed s1
  let r4 := r3 * c⁻¹
  have z5 : Edge H r3 c⁻¹ r4 := Edge.lift H r3 c⁻¹
  let r5 := r4 * e
  have z6 : Edge H r4 e r5 := Edge.lift H r4 e
  have z7 : Edge H r5 c r1 := ((z3.tr z5).tr z6).seed s2
  have z8 : Edge H r5 1 r3 := (z3.join z7.back).sym
  have z9 : Edge H r3 e⁻¹ r4 := (z8.left z6.back)
  let r6 := r2 * a⁻¹
  have z10 : Edge H r2 a⁻¹ r6 := Edge.lift H r2 a⁻¹
  let r7 := r6 * b
  have z11 : Edge H r6 b r7 := Edge.lift H r6 b
  have z12 : Edge H r7 a r1 := ((z1.tr z10).tr z11).seed s3
  have z13 : Edge H r7 1 r2 := (z1.join z12.back).sym
  have z14 : Edge H r2 b⁻¹ r6 := (z13.left z11.back)
  let r8 := r2 * c⁻¹
  have z15 : Edge H r2 c⁻¹ r8 := Edge.lift H r2 c⁻¹
  let r9 := r8 * b
  have z16 : Edge H r8 b r9 := Edge.lift H r8 b
  let r10 := r9 * a
  have z17 : Edge H r9 a r10 := Edge.lift H r9 a
  let r11 := r10 * e
  have z18 : Edge H r10 e r11 := Edge.lift H r10 e
  have z19 : Edge H r11 a⁻¹ r1 := ((((z2.back.tr z15).tr z16).tr z17).tr z18).seed s4
  let r12 := r8 * c⁻¹
  have z20 : Edge H r8 c⁻¹ r12 := Edge.lift H r8 c⁻¹
  let r13 := r12 * b
  have z21 : Edge H r12 b r13 := Edge.lift H r12 b
  let r14 := r13 * a
  have z22 : Edge H r13 a r14 := Edge.lift H r13 a
  let r15 := r14 * e
  have z23 : Edge H r14 e r15 := Edge.lift H r14 e
  let r16 := r15 * a⁻¹
  have z24 : Edge H r15 a⁻¹ r16 := Edge.lift H r15 a⁻¹
  let r17 := r16 * b⁻¹
  have z25 : Edge H r16 b⁻¹ r17 := Edge.lift H r16 b⁻¹
  let r18 := r17 * c
  have z26 : Edge H r17 c r18 := Edge.lift H r17 c
  have z27 : Edge H r18 b r1 := ((((((((((z2.back.tr z15).tr z16).tr z16.back).tr z20).tr z21).tr z22).tr z23).tr z24).tr z25).tr z26).seed s5
  have z28 : Edge H r18 1 r2 := (z2.back.join z27.back).sym
  have z29 : Edge H r2 c⁻¹ r17 := (z28.left z26.back)
  have z30 : Edge H r17 1 r8 := (z15.join z29).sym
  have z31 : Edge H r8 b r16 := (z30.left z25.forward)
  have z32 : Edge H r16 1 r9 := (z16.join z31).sym
  have z33 : Edge H r9 a r15 := (z32.left z24.forward)
  have z34 : Edge H r15 1 r10 := (z17.join z33).sym
  have z35 : Edge H r10 e⁻¹ r14 := (z34.left z23.back)
  let r19 := r1 * b
  have z36 : Edge H r1 b r19 := Edge.lift H r1 b
  have z37 : Edge H r19 a⁻¹ r1 := ((z19.forward.tr z19).tr z36).seed s6
  have z38 : Edge H r19 1 r11 := (z19.forward.join z37.forward).sym
  have z39 : Edge H r11 b⁻¹ r1 := (z38.left z36.back)
  let r20 := r11 * c⁻¹
  have z40 : Edge H r11 c⁻¹ r20 := Edge.lift H r11 c⁻¹
  let r21 := r20 * b⁻¹
  have z41 : Edge H r20 b⁻¹ r21 := Edge.lift H r20 b⁻¹
  let r22 := r21 * a⁻¹
  have z42 : Edge H r21 a⁻¹ r22 := Edge.lift H r21 a⁻¹
  let r23 := r22 * e
  have z43 : Edge H r22 e r23 := Edge.lift H r22 e
  have z44 : Edge H r23 a r1 := ((((z39.forward.tr z40).tr z41).tr z42).tr z43).seed s7
  have z45 : Edge H r23 1 r2 := (z1.join z44.back).sym
  have z46 : Edge H r2 e⁻¹ r22 := (z45.left z43.back)
  let r24 := r20 * c⁻¹
  have z47 : Edge H r20 c⁻¹ r24 := Edge.lift H r20 c⁻¹
  let r25 := r24 * b⁻¹
  have z48 : Edge H r24 b⁻¹ r25 := Edge.lift H r24 b⁻¹
  let r26 := r25 * a⁻¹
  have z49 : Edge H r25 a⁻¹ r26 := Edge.lift H r25 a⁻¹
  let r27 := r26 * e
  have z50 : Edge H r26 e r27 := Edge.lift H r26 e
  let r28 := r27 * a
  have z51 : Edge H r27 a r28 := Edge.lift H r27 a
  let r29 := r28 * b
  have z52 : Edge H r28 b r29 := Edge.lift H r28 b
  let r30 := r29 * c
  have z53 : Edge H r29 c r30 := Edge.lift H r29 c
  have z54 : Edge H r30 b⁻¹ r1 := ((((((((((z39.forward.tr z40).tr z41).tr z41.forward).tr z47).tr z48).tr z49).tr z50).tr z51).tr z52).tr z53).seed s8
  have z55 : Edge H r30 1 r11 := (z39.forward.join z54.forward).sym
  have z56 : Edge H r11 c⁻¹ r29 := (z55.left z53.back)
  have z57 : Edge H r29 1 r20 := (z40.join z56).sym
  have z58 : Edge H r20 b⁻¹ r28 := (z57.left z52.back)
  have z59 : Edge H r28 1 r21 := (z41.join z58).sym
  have z60 : Edge H r21 a⁻¹ r27 := (z59.left z51.back)
  have z61 : Edge H r27 1 r22 := (z42.join z60).sym
  have z62 : Edge H r22 e⁻¹ r26 := (z61.left z50.back)
  let r31 := r6 * a⁻¹
  have z63 : Edge H r6 a⁻¹ r31 := Edge.lift H r6 a⁻¹
  let r32 := r31 * b
  have z64 : Edge H r31 b r32 := Edge.lift H r31 b
  let r33 := r32 * a
  have z65 : Edge H r32 a r33 := Edge.lift H r32 a
  have z66 : Edge H r33 a r1 := ((((z1.tr z10).tr z63).tr z64).tr z65).seed s9
  have z67 : Edge H r33 1 r2 := (z1.join z66.back).sym
  have z68 : Edge H r2 a⁻¹ r32 := (z67.left z65.back)
  have z69 : Edge H r32 1 r6 := (z10.join z68).sym
  have z70 : Edge H r6 b⁻¹ r31 := (z69.left z64.back)
  let r34 := r6 * c⁻¹
  have z71 : Edge H r6 c⁻¹ r34 := Edge.lift H r6 c⁻¹
  let r35 := r34 * b
  have z72 : Edge H r34 b r35 := Edge.lift H r34 b
  let r36 := r35 * b
  have z73 : Edge H r35 b r36 := Edge.lift H r35 b
  let r37 := r36 * a
  have z74 : Edge H r36 a r37 := Edge.lift H r36 a
  let r38 := r37 * a
  have z75 : Edge H r37 a r38 := Edge.lift H r37 a
  let r39 := r38 * e
  have z76 : Edge H r38 e r39 := Edge.lift H r38 e
  let r40 := r39 * a⁻¹
  have z77 : Edge H r39 a⁻¹ r40 := Edge.lift H r39 a⁻¹
  have z78 : Edge H r40 a⁻¹ r1 := ((((((((z2.back.tr z14).tr z71).tr z72).tr z73).tr z74).tr z75).tr z76).tr z77).seed s10
  have z79 : Edge H r40 1 r11 := (z19.forward.join z78.forward).sym
  have z80 : Edge H r11 a r39 := (z79.left z77.forward)
  let r41 := r34 * c⁻¹
  have z81 : Edge H r34 c⁻¹ r41 := Edge.lift H r34 c⁻¹
  let r42 := r41 * b
  have z82 : Edge H r41 b r42 := Edge.lift H r41 b
  let r43 := r42 * b
  have z83 : Edge H r42 b r43 := Edge.lift H r42 b
  let r44 := r43 * a
  have z84 : Edge H r43 a r44 := Edge.lift H r43 a
  let r45 := r44 * a
  have z85 : Edge H r44 a r45 := Edge.lift H r44 a
  let r46 := r45 * e
  have z86 : Edge H r45 e r46 := Edge.lift H r45 e
  let r47 := r46 * a⁻¹
  have z87 : Edge H r46 a⁻¹ r47 := Edge.lift H r46 a⁻¹
  let r48 := r47 * a⁻¹
  have z88 : Edge H r47 a⁻¹ r48 := Edge.lift H r47 a⁻¹
  let r49 := r48 * b⁻¹
  have z89 : Edge H r48 b⁻¹ r49 := Edge.lift H r48 b⁻¹
  let r50 := r49 * b⁻¹
  have z90 : Edge H r49 b⁻¹ r50 := Edge.lift H r49 b⁻¹
  let r51 := r50 * c
  have z91 : Edge H r50 c r51 := Edge.lift H r50 c
  let r52 := r51 * b
  have z92 : Edge H r51 b r52 := Edge.lift H r51 b
  have z93 : Edge H r52 b r1 := ((((((((((((((((((z2.back.tr z14).tr z71).tr z72).tr z73).tr z73.back).tr z72.back).tr z81).tr z82).tr z83).tr z84).tr z85).tr z86).tr z87).tr z88).tr z89).tr z90).tr z91).tr z92).seed s11
  have z94 : Edge H r52 1 r2 := (z2.back.join z93.back).sym
  have z95 : Edge H r2 b⁻¹ r51 := (z94.left z92.back)
  have z96 : Edge H r51 1 r6 := (z14.join z95).sym
  have z97 : Edge H r6 c⁻¹ r50 := (z96.left z91.back)
  have z98 : Edge H r50 1 r34 := (z71.join z97).sym
  have z99 : Edge H r34 b r49 := (z98.left z90.forward)
  have z100 : Edge H r49 1 r35 := (z72.join z99).sym
  have z101 : Edge H r35 b r48 := (z100.left z89.forward)
  have z102 : Edge H r48 1 r36 := (z73.join z101).sym
  have z103 : Edge H r36 a r47 := (z102.left z88.forward)
  have z104 : Edge H r47 1 r37 := (z74.join z103).sym
  have z105 : Edge H r37 a r46 := (z104.left z87.forward)
  have z106 : Edge H r46 1 r38 := (z75.join z105).sym
  have z107 : Edge H r38 e⁻¹ r45 := (z106.left z86.back)
  let r53 := r11 * b
  have z108 : Edge H r11 b r53 := Edge.lift H r11 b
  let r54 := r53 * a⁻¹
  have z109 : Edge H r53 a⁻¹ r54 := Edge.lift H r53 a⁻¹
  have z110 : Edge H r54 a⁻¹ r1 := ((((z19.forward.tr z80).tr z80.back).tr z108).tr z109).seed s12
  have z111 : Edge H r54 1 r11 := (z19.forward.join z110.forward).sym
  have z112 : Edge H r11 a r53 := (z111.left z109.forward)
  have z113 : Edge H r53 1 r39 := (z80.join z112).sym
  have z114 : Edge H r39 b⁻¹ r11 := (z113.left z108.back)
  let r55 := r39 * c⁻¹
  have z115 : Edge H r39 c⁻¹ r55 := Edge.lift H r39 c⁻¹
  let r56 := r55 * b⁻¹
  have z116 : Edge H r55 b⁻¹ r56 := Edge.lift H r55 b⁻¹
  let r57 := r56 * b⁻¹
  have z117 : Edge H r56 b⁻¹ r57 := Edge.lift H r56 b⁻¹
  let r58 := r57 * a⁻¹
  have z118 : Edge H r57 a⁻¹ r58 := Edge.lift H r57 a⁻¹
  let r59 := r58 * a⁻¹
  have z119 : Edge H r58 a⁻¹ r59 := Edge.lift H r58 a⁻¹
  let r60 := r59 * e
  have z120 : Edge H r59 e r60 := Edge.lift H r59 e
  let r61 := r60 * a
  have z121 : Edge H r60 a r61 := Edge.lift H r60 a
  have z122 : Edge H r61 a r1 := ((((((((z39.forward.tr z114.forward).tr z115).tr z116).tr z117).tr z118).tr z119).tr z120).tr z121).seed s13
  have z123 : Edge H r61 1 r2 := (z1.join z122.back).sym
  have z124 : Edge H r2 a⁻¹ r60 := (z123.left z121.back)
  have z125 : Edge H r60 1 r6 := (z10.join z124).sym
  have z126 : Edge H r6 e⁻¹ r59 := (z125.left z120.back)
  let r62 := r55 * c⁻¹
  have z127 : Edge H r55 c⁻¹ r62 := Edge.lift H r55 c⁻¹
  let r63 := r62 * b⁻¹
  have z128 : Edge H r62 b⁻¹ r63 := Edge.lift H r62 b⁻¹
  let r64 := r63 * b⁻¹
  have z129 : Edge H r63 b⁻¹ r64 := Edge.lift H r63 b⁻¹
  let r65 := r64 * a⁻¹
  have z130 : Edge H r64 a⁻¹ r65 := Edge.lift H r64 a⁻¹
  let r66 := r65 * a⁻¹
  have z131 : Edge H r65 a⁻¹ r66 := Edge.lift H r65 a⁻¹
  let r67 := r66 * e
  have z132 : Edge H r66 e r67 := Edge.lift H r66 e
  let r68 := r67 * a
  have z133 : Edge H r67 a r68 := Edge.lift H r67 a
  let r69 := r68 * a
  have z134 : Edge H r68 a r69 := Edge.lift H r68 a
  let r70 := r69 * b
  have z135 : Edge H r69 b r70 := Edge.lift H r69 b
  let r71 := r70 * b
  have z136 : Edge H r70 b r71 := Edge.lift H r70 b
  let r72 := r71 * c
  have z137 : Edge H r71 c r72 := Edge.lift H r71 c
  let r73 := r72 * b⁻¹
  have z138 : Edge H r72 b⁻¹ r73 := Edge.lift H r72 b⁻¹
  have z139 : Edge H r73 b⁻¹ r1 := ((((((((((((((((((z39.forward.tr z114.forward).tr z115).tr z116).tr z117).tr z117.forward).tr z116.forward).tr z127).tr z128).tr z129).tr z130).tr z131).tr z132).tr z133).tr z134).tr z135).tr z136).tr z137).tr z138).seed s14
  have z140 : Edge H r73 1 r11 := (z39.forward.join z139.forward).sym
  have z141 : Edge H r11 b r72 := (z140.left z138.forward)
  have z142 : Edge H r72 1 r39 := (z114.forward.join z141).sym
  have z143 : Edge H r39 c⁻¹ r71 := (z142.left z137.back)
  have z144 : Edge H r71 1 r55 := (z115.join z143).sym
  have z145 : Edge H r55 b⁻¹ r70 := (z144.left z136.back)
  have z146 : Edge H r70 1 r56 := (z116.join z145).sym
  have z147 : Edge H r56 b⁻¹ r69 := (z146.left z135.back)
  have z148 : Edge H r69 1 r57 := (z117.join z147).sym
  have z149 : Edge H r57 a⁻¹ r68 := (z148.left z134.back)
  have z150 : Edge H r68 1 r58 := (z118.join z149).sym
  have z151 : Edge H r58 a⁻¹ r67 := (z150.left z133.back)
  have z152 : Edge H r67 1 r59 := (z119.join z151).sym
  have z153 : Edge H r59 e⁻¹ r66 := (z152.left z132.back)
  have z154 : Edge H r39 1 r31 := (((((z114.tr z39).tr z2.back).tr z14).tr z70).loop n0)
  have z155 : Edge H r31 a⁻¹ r11 := (z154.left z80.back)
  have z156 : Edge H r31 b⁻¹ r11 := (z154.left z114)
  have z157 : Edge H r31 c⁻¹ r55 := (z154.left z115)
  have z158 : Edge H r31 e⁻¹ r38 := (z154.left z76.back)
  have z159 : Edge H r26 f⁻¹ r11 := recover (((z40.tr z41).tr z42).tr z62) n1
  have z160 : Edge H r4 b⁻¹ r26 := recover (((z159.tr z19).tr z3).tr z9) n2
  have z161 : Edge H r25 1 r4 := (((((z49.tr z159).tr z39).tr z4.back).tr z5).loop n3)
  have z162 : Edge H r4 a⁻¹ r26 := (z161.left z49)
  have z163 : Edge H r4 b r24 := (z161.left z48.forward)
  have z164 : Edge H r26 1 r12 := (((((z159.tr z18.back).tr z17.back).tr z16.back).tr z20).loop n4)
  have z165 : Edge H r12 a r4 := (z164.left z162.forward)
  have z166 : Edge H r12 b r4 := (z164.left z160.forward)
  have z167 : Edge H r12 f⁻¹ r11 := (z164.left z159)
  have z168 : Edge H r12 e r22 := (z164.left z62.forward)
  have z169 : Edge H r13 1 r4 := (z21.join z166)
  have z170 : Edge H r4 a r14 := (z169.left z22)
  have z171 : Edge H r4 b⁻¹ r12 := (z169.left z21.back)
  let r74 := r1 * c
  have z172 : Edge H r1 c r74 := Edge.lift H r1 c
  have z173 : Edge H r74 f r59 := recover (((z126.forward.tr z10.forward).tr z2).tr z172) n5
  let r75 := r1 * f
  have z174 : Edge H r1 f r75 := Edge.lift H r1 f
  let r76 := r1 * f⁻¹
  have z175 : Edge H r1 f⁻¹ r76 := Edge.lift H r1 f⁻¹
  let r77 := r1 * e
  have z176 : Edge H r1 e r77 := Edge.lift H r1 e
  have z177 : Edge H r77 f r34 := recover (((z71.forward.tr z14.forward).tr z1.forward).tr z176) n6
  let r78 := r2 * c
  have z178 : Edge H r2 c r78 := Edge.lift H r2 c
  have z179 : Edge H r78 f r38 := recover (((z158.forward.tr z63.forward).tr z14.forward).tr z178) n5
  let r79 := r2 * f
  have z180 : Edge H r2 f r79 := Edge.lift H r2 f
  let r80 := r2 * f⁻¹
  have z181 : Edge H r2 f⁻¹ r80 := Edge.lift H r2 f⁻¹
  let r81 := r2 * e
  have z182 : Edge H r2 e r81 := Edge.lift H r2 e
  have z183 : Edge H r81 f r55 := recover (((z157.forward.tr z70.forward).tr z10.forward).tr z182) n6
  let r82 := r3 * a
  have z184 : Edge H r3 a r82 := Edge.lift H r3 a
  let r83 := r3 * a⁻¹
  have z185 : Edge H r3 a⁻¹ r83 := Edge.lift H r3 a⁻¹
  let r84 := r3 * b
  have z186 : Edge H r3 b r84 := Edge.lift H r3 b
  let r85 := r3 * b⁻¹
  have z187 : Edge H r3 b⁻¹ r85 := Edge.lift H r3 b⁻¹
  let r86 := r3 * f
  have z188 : Edge H r3 f r86 := Edge.lift H r3 f
  let r87 := r3 * f⁻¹
  have z189 : Edge H r3 f⁻¹ r87 := Edge.lift H r3 f⁻¹
  have z190 : Edge H r87 c⁻¹ r31 := recover (((z156.tr z19).tr z4.back).tr z189) n7
  have z191 : Edge H r66 e⁻¹ r86 := recover ((((((((z188.back.tr z189).tr z190).tr z157).tr z116).tr z117).tr z118).tr z119).tr z153) n8
  have z192 : Edge H r87 e⁻¹ r31 := recover (((z155.tr z39).tr z3).tr z189) n9
  have z193 : Edge H r41 c⁻¹ r86 := recover ((((((((z188.back.tr z189).tr z192).tr z158).tr z75.back).tr z74.back).tr z73.back).tr z72.back).tr z81) n10
  have z194 : Edge H r42 1 r12 := (((((z82.back.tr z193).tr z188.back).tr z9).tr z165.back).loop n11)
  have z195 : Edge H r12 b r43 := (z194.left z83)
  have z196 : Edge H r12 b⁻¹ r41 := (z194.left z82.back)
  have z197 : Edge H r43 1 r4 := (z171.forward.join z195).sym
  have z198 : Edge H r4 a r44 := (z197.left z84)
  have z199 : Edge H r44 1 r14 := (z170.join z198).sym
  have z200 : Edge H r14 a r45 := (z199.left z85)
  have z201 : Edge H r65 1 r12 := (((((z131.tr z191).tr z188.back).tr z5).tr z171).loop n12)
  have z202 : Edge H r12 a r64 := (z201.left z130.forward)
  have z203 : Edge H r12 a⁻¹ r66 := (z201.left z131)
  have z204 : Edge H r64 1 r4 := (z165.join z202).sym
  have z205 : Edge H r4 b r63 := (z204.left z129.forward)
  have z206 : Edge H r63 1 r24 := (z163.join z205).sym
  have z207 : Edge H r24 b r62 := (z206.left z128.forward)
  have z208 : Edge H r62 b r41 := recover (((z196.forward.tr z171.forward).tr z163).tr z207) n13
  have z209 : Edge H r66 a⁻¹ r45 := recover (((z200.back.tr z170.back).tr z165.back).tr z203) n14
  let r88 := r4 * c⁻¹
  have z210 : Edge H r4 c⁻¹ r88 := Edge.lift H r4 c⁻¹
  have z211 : Edge H r88 c⁻¹ r74 := recover (((z172.back.tr z3).tr z5).tr z210) n15
  let r89 := r4 * f
  have z212 : Edge H r4 f r89 := Edge.lift H r4 f
  let r90 := r4 * f⁻¹
  have z213 : Edge H r4 f⁻¹ r90 := Edge.lift H r4 f⁻¹
  let r91 := r4 * e⁻¹
  have z214 : Edge H r4 e⁻¹ r91 := Edge.lift H r4 e⁻¹
  have z215 : Edge H r91 e⁻¹ r77 := recover (((z176.back.tr z4.back).tr z9).tr z214) n16
  let r92 := r6 * c
  have z216 : Edge H r6 c r92 := Edge.lift H r6 c
  have z217 : Edge H r92 c r86 := recover (((z193.forward.tr z81.forward).tr z71.forward).tr z216) n17
  have z218 : Edge H r86 f r11 := recover ((((((((z167.forward.tr z168).tr z46.forward).tr z1.forward).tr z19.forward).tr z156.forward).tr z70.forward).tr z216).tr z217) n18
  have z219 : Edge H r92 f r10 := recover (((z18.tr z155.forward).tr z70.forward).tr z216) n5
  have z220 : Edge H r59 b r85 := recover ((((((((z187.forward.tr z188).tr z218).tr z155.forward).tr z63.forward).tr z216).tr z217).tr z191.forward).tr z153.forward) n19
  have z221 : Edge H r12 f r87 := recover (((z189.forward.tr z188).tr z218).tr z167.forward) n20
  have z222 : Edge H r59 1 r34 := ((((((((((z71.forward.tr z70).tr z192.forward).tr z221.back).tr z171.forward).tr z165.back).tr z221).tr z190).tr z63.forward).tr z126).loop n21).sym
  have z223 : Edge H r34 a r58 := (z222.left z119.forward)
  have z224 : Edge H r34 b r85 := (z222.left z220)
  have z225 : Edge H r34 f⁻¹ r74 := (z222.left z173.back)
  have z226 : Edge H r34 e r6 := (z222.left z126.forward)
  have z227 : Edge H r34 e⁻¹ r66 := (z222.left z153)
  have z228 : Edge H r77 1 r74 := (z177.back.join z225)
  have z229 : Edge H r74 f r34 := (z228.left z177)
  have z230 : Edge H r74 e r91 := (z228.left z215.forward)
  have z231 : Edge H r74 e⁻¹ r1 := (z228.left z176.back)
  have z232 : Edge H r85 1 r35 := (z72.join z224).sym
  have z233 : Edge H r35 b r3 := (z232.left z187.forward)
  have z234 : Edge H r36 1 r3 := (z73.join z233)
  have z235 : Edge H r3 a r37 := (z234.left z74)
  have z236 : Edge H r3 b⁻¹ r35 := (z234.left z73.back)
  have z237 : Edge H r82 1 r37 := (z184.join z235)
  have z238 : Edge H r37 a⁻¹ r3 := (z237.left z184.back)
  have z239 : Edge H r74 f⁻¹ r45 := recover ((((((((z200.back.tr z170.back).tr z210).tr z211).tr z231).tr z4.back).tr z236).tr z72.back).tr z229.back) n22
  have z240 : Edge H r80 a⁻¹ r88 := recover (((z211.tr z231).tr z2.back).tr z181) n23
  have z241 : Edge H r91 b r80 := recover ((((((((z240.tr z210.forward).tr z171).tr z221).tr z190).tr z192.forward).tr z221.back).tr z165).tr z214) n24
  have z242 : Edge H r66 b⁻¹ r79 := recover (((z180.back.tr z10).tr z71).tr z227) n2
  let r93 := r6 * f
  have z244 : Edge H r6 f r93 := Edge.lift H r6 f
  let r94 := r6 * f⁻¹
  have z245 : Edge H r6 f⁻¹ r94 := Edge.lift H r6 f⁻¹
  let r95 := r6 * e
  have z246 : Edge H r6 e r95 := Edge.lift H r6 e
  have z247 : Edge H r95 e r86 := recover (((z191.forward.tr z227.forward).tr z226).tr z246) n26
  have z248 : Edge H r95 f r20 := recover (((z40.forward.tr z156.forward).tr z63.forward).tr z246) n6
  have z249 : Edge H r57 1 r3 := ((((((((((z188.tr z218).tr z156.forward).tr z70.forward).tr z246).tr z247).tr z193.forward).tr z81.forward).tr z223).tr z118.forward).loop n27).sym
  have z250 : Edge H r3 a⁻¹ r58 := (z249.left z118)
  have z251 : Edge H r3 b r56 := (z249.left z117.forward)
  have z252 : Edge H r84 1 r56 := (z186.join z251)
  have z253 : Edge H r56 b⁻¹ r3 := (z252.left z186.back)
  have z254 : Edge H r83 1 r58 := (z185.join z250)
  have z255 : Edge H r58 a r3 := (z254.left z185.forward)
  have z256 : Edge H r38 a r34 := recover (((z223.tr z255).tr z238.forward).tr z75) n28
  have z257 : Edge H r62 1 r45 := ((((((((((z239.forward.tr z229).tr z223).tr z255).tr z3.forward).tr z172).tr z230).tr z214.forward).tr z163).tr z207).loop n29).sym
  have z258 : Edge H r45 b r41 := (z257.left z208)
  have z259 : Edge H r45 b⁻¹ r24 := (z257.left z207.back)
  have z260 : Edge H r45 c r55 := (z257.left z127.forward)
  have z261 : Edge H r56 1 r37 := ((((((((((z75.tr z107).tr z239.forward).tr z172.back).tr z39.forward).tr z19).tr z231.forward).tr z239).tr z260).tr z116).loop n30).sym
  have z262 : Edge H r37 b r55 := (z261.left z116.forward)
  have z263 : Edge H r37 b⁻¹ r3 := (z261.left z253)
  have z264 : Edge H r34 b⁻¹ r55 := recover (((z262.back.tr z263).tr z236).tr z72.back) n0
  have z265 : Edge H r90 1 r31 := (((((z158.tr z75.back).tr z263).tr z5).tr z213).loop n31).sym
  have z266 : Edge H r31 f r4 := (z265.left z213.forward)
  have z267 : Edge H r22 1 r8 := ((((((((((z168.back.tr z171.forward).tr z266.back).tr z63.forward).tr z71).tr z226).tr z70).tr z266).tr z165.back).tr z20.forward).loop n32)
  have z268 : Edge H r8 a r21 := (z267.left z42.forward)
  have z269 : Edge H r8 e r2 := (z267.left z46.forward)
  have z270 : Edge H r8 e⁻¹ r12 := (z267.left z168.back)
  have z271 : Edge H r14 c r10 := recover (((z18.tr z156.forward).tr z266).tr z170) n33
  have z272 : Edge H r24 e r20 := recover (((z40.forward.tr z155.forward).tr z266).tr z163) n34
  have z273 : Edge H r92 1 r89 := ((((((((((z217.tr z193.forward).tr z196.forward).tr z171.forward).tr z170).tr z200).tr z107.forward).tr z158.forward).tr z266).tr z212).loop n35)
  have z274 : Edge H r89 c r86 := (z273.left z217)
  have z275 : Edge H r89 c⁻¹ r6 := (z273.left z216.back)
  have z276 : Edge H r89 f r10 := (z273.left z219)
  have z277 : Edge H r95 1 r89 := ((((((((((z247.tr z191.forward).tr z203.forward).tr z165).tr z163).tr z259.forward).tr z260).tr z157.forward).tr z266).tr z212).loop n36)
  have z278 : Edge H r89 f r20 := (z277.left z248)
  have z279 : Edge H r89 e r86 := (z277.left z247)
  have z280 : Edge H r89 e⁻¹ r6 := (z277.left z246.back)
  have z281 : Edge H r20 1 r10 := (z276.join z278).sym
  have z282 : Edge H r10 b⁻¹ r21 := (z281.left z41)
  have z283 : Edge H r10 c r11 := (z281.left z40.forward)
  have z285 : Edge H r10 e⁻¹ r24 := (z281.left z272.back)
  have z286 : Edge H r24 1 r14 := (z35.join z285).sym
  have z287 : Edge H r14 b r45 := (z286.left z259.forward)
  have z288 : Edge H r14 b⁻¹ r4 := (z286.left z163.back)
  have z289 : Edge H r79 1 r45 := ((((((((((z180.back.tr z269.back).tr z270).tr z203).tr z209).tr z287.back).tr z288).tr z210).tr z211).tr z239).loop n37)
  have z291 : Edge H r45 b r66 := (z289.left z242.forward)
  have z292 : Edge H r45 f⁻¹ r2 := (z289.left z180.back)
  have z293 : Edge H r66 1 r41 := (z258.join z291).sym
  have z294 : Edge H r41 a r12 := (z293.left z203.forward)
  have z295 : Edge H r41 a⁻¹ r45 := (z293.left z209)
  have z296 : Edge H r41 e r34 := (z293.left z227.forward)
  have z297 : Edge H r41 e⁻¹ r86 := (z293.left z191)
  have z298 : Edge H r88 f⁻¹ r38 := recover (((z107.tr z200.back).tr z288).tr z210) n31
  have z299 : Edge H r91 f⁻¹ r55 := recover ((((((((z262.back.tr z238).tr z189).tr z190).tr z155).tr z18.back).tr z271.back).tr z288).tr z214) n38
  have z300 : Edge H r89 a⁻¹ r87 := recover (((z221.back.tr z196).tr z297).tr z274.back) n39
  have z301 : Edge H r37 1 r10 := ((((((((((z276.back.tr z212.back).tr z171).tr z196).tr z297).tr z279.back).tr z275).tr z71).tr z256.back).tr z75.back).loop n40).sym
  have z302 : Edge H r10 a r38 := (z301.left z75)
  have z303 : Edge H r10 a⁻¹ r3 := (z301.left z238)
  have z304 : Edge H r10 b r55 := (z301.left z262)
  have z305 : Edge H r10 b⁻¹ r3 := (z301.left z263)
  have z306 : Edge H r21 1 r3 := (z282.join z305)
  have z307 : Edge H r3 a⁻¹ r8 := (z306.left z268.back)
  have z308 : Edge H r3 b r10 := (z306.left z282.forward)
  have z309 : Edge H r58 1 r8 := (z255.back.join z307)
  have z310 : Edge H r8 a r3 := (z309.left z255)
  have z311 : Edge H r8 a⁻¹ r34 := (z309.left z223.back)
  have z312 : Edge H r9 1 r3 := (z17.back.join z303)
  have z313 : Edge H r3 a r10 := (z312.left z17)
  have z314 : Edge H r3 b⁻¹ r8 := (z312.left z16.back)
  have z315 : Edge H r35 1 r8 := (z236.join z314)
  have z316 : Edge H r8 b r3 := (z315.left z236.forward)
  have z317 : Edge H r8 b⁻¹ r34 := (z315.left z72.back)
  have z318 : Edge H r55 1 r38 := ((((((((((z260.back.tr z258).tr z297).tr z218).tr z39).tr z19.forward).tr z218.back).tr z193.forward).tr z295).tr z107.forward).loop n41)
  have z319 : Edge H r38 b r34 := (z318.left z264.forward)
  have z320 : Edge H r38 b⁻¹ r10 := (z318.left z304.back)
  have z321 : Edge H r38 c r31 := (z318.left z157.forward)
  have z322 : Edge H r38 c⁻¹ r45 := (z318.left z260.back)
  have z323 : Edge H r38 f r91 := (z318.left z299.forward)
  have z324 : Edge H r38 f⁻¹ r81 := (z318.left z183.back)
  have z325 : Edge H r81 1 r78 := (z179.back.join z324).sym
  have z326 : Edge H r78 e⁻¹ r2 := (z325.left z182.back)
  have z327 : Edge H r91 1 r88 := (z298.forward.join z323).sym
  have z328 : Edge H r88 b r80 := (z327.left z241)
  have z329 : Edge H r88 e r4 := (z327.left z214.forward)
  have z330 : Edge H r88 e⁻¹ r74 := (z327.left z230.back)
  have z331 : Edge H r94 1 r88 := ((((((((((z298.tr z302.back).tr z313.back).tr z5).tr z210).tr z330).tr z231).tr z2.back).tr z14).tr z245).loop n42).sym
  have z332 : Edge H r88 f r6 := (z331.left z245.forward)
  have z333 : Edge H r14 c⁻¹ r80 := recover ((((((((z328.back.tr z330).tr z239).tr z287.back).tr z170.back).tr z266.back).tr z321.back).tr z302.back).tr z35) n43
  have z334 : Edge H r74 a⁻¹ r78 := recover ((((((((z178.back.tr z10).tr z71).tr z256.back).tr z322).tr z200.back).tr z333).tr z240).tr z211) n44
  have z335 : Edge H r80 f⁻¹ r34 := recover ((((((((z256.back.tr z320).tr z276.back).tr z280).tr z70).tr z321.back).tr z107).tr z200.back).tr z333) n45
  have z336 : Edge H r80 e r14 := recover ((((((((z288.tr z5.forward).tr z9).tr z170).tr z333).tr z181.forward).tr z10).tr z14.forward).tr z181) n46
  have z337 : Edge H r87 b r89 := recover ((((((((z280.tr z10.forward).tr z181).tr z336).tr z333).tr z181.forward).tr z14).tr z275.forward).tr z300) n47
  have z338 : Edge H r93 1 r14 := ((((((((((z271.tr z302).tr z158.forward).tr z190.forward).tr z337).tr z279).tr z218).tr z156.forward).tr z63.forward).tr z244).loop n48).sym
  have z339 : Edge H r14 f⁻¹ r6 := (z338.left z244.back)
  have z340 : Edge H r75 1 r41 := ((((((((((z174.back.tr z1).tr z269.back).tr z317).tr z256.back).tr z322).tr z287.back).tr z339).tr z71).tr z296.back).loop n49)
  have z341 : Edge H r41 f⁻¹ r1 := (z340.left z174.back)
  have z342 : Edge H r78 f⁻¹ r14 := recover (((z339.tr z332.back).tr z298).tr z179.back) n50
  have z343 : Edge H r74 b⁻¹ r78 := recover (((z342.tr z170.back).tr z210).tr z330) n2
  have z344 : Edge H r78 a⁻¹ r89 := recover (((z280.tr z332.back).tr z211).tr z343) n51
  have z345 : Edge H r78 b⁻¹ r89 := recover ((((((((z212.back.tr z266.back).tr z155).tr z19).tr z3).tr z5).tr z329.back).tr z330).tr z343) n52
  have z346 : Edge H r76 a⁻¹ r80 := recover ((((((((z335.tr z256.back).tr z179.back).tr z344).tr z212.back).tr z165.back).tr z167).tr z19).tr z175) n53
  have z347 : Edge H r86 a⁻¹ r76 := recover ((((((((z175.forward.tr z1).tr z292.forward).tr z200.back).tr z342.forward).tr z344).tr z276).tr z313.back).tr z188) n54
  have z348 : Edge H r76 c⁻¹ r87 := recover (((z192.tr z156).tr z218.back).tr z347) n55
  have z349 : Edge H r76 f⁻¹ r8 := recover ((((((((z311.tr z229.back).tr z334).tr z342).tr z170.back).tr z266.back).tr z155).tr z218.back).tr z347) n56
  have z350 : Edge H r76 b r86 := recover ((((((((z274.back.tr z276).tr z35).tr z200).tr z287.back).tr z271).tr z276.back).tr z279).tr z347) n57
  have z351 : Edge H r76 c r45 := recover ((((((((z200.back.tr z271).tr z313.back).tr z3.forward).tr z1).tr z178).tr z344).tr z274).tr z347) n58
  have z352 : Edge H r45 e⁻¹ r76 := recover ((((((((z350.tr z347).tr z351).tr z287.back).tr z342.forward).tr z178.back).tr z326.forward).tr z342).tr z200) n59
  have z353 : Edge H r76 b⁻¹ r80 := recover ((((((((z328.back.tr z298).tr z179.back).tr z344).tr z300).tr z190).tr z321.back).tr z107).tr z352) n60
  have z354 : Edge H r76 e⁻¹ r87 := recover ((((((((z190.tr z321.back).tr z302.back).tr z313.back).tr z189).tr z221.back).tr z196).tr z258.back).tr z352) n61
  let r96 := r8 * f⁻¹
  have z355 : Edge H r8 f⁻¹ r96 := Edge.lift H r8 f⁻¹
  have z356 : Edge H r96 a⁻¹ r74 := recover ((((((((z343.tr z342).tr z336.back).tr z328.back).tr z211).tr z231).tr z1).tr z15).tr z355) n62
  have z357 : Edge H r96 b⁻¹ r74 := recover ((((((((z334.tr z342).tr z333).tr z240).tr z330).tr z172.back).tr z2.back).tr z269.back).tr z355) n63
  have z358 : Edge H r96 c⁻¹ r11 := recover (((z39.tr z1).tr z269.back).tr z355) n7
  have z359 : Edge H r96 e⁻¹ r11 := recover (((z19.tr z2.back).tr z15).tr z355) n9
  have z360 : Edge H r96 f⁻¹ r41 := recover (((z341.tr z175).tr z349).tr z355) n50
  have z361 : Edge H r96 a r87 := recover ((((((((z221.back.tr z165).tr z266.back).tr z63.forward).tr z332.back).tr z240.forward).tr z335).tr z311.forward).tr z355) n64
  have z362 : Edge H r96 b r87 := recover ((((((((z361.back.tr z355.forward).tr z20).tr z165).tr z329.back).tr z210.forward).tr z171).tr z270.forward).tr z355) n65
  have z363 : Edge H r96 c r80 := recover ((((((((z181.forward.tr z2).tr z172).tr z356.forward).tr z362).tr z354.forward).tr z347.forward).tr z218).tr z359.forward) n66
  have z364 : Edge H r96 e r80 := recover ((((((((z346.forward.tr z351).tr z239.forward).tr z356.forward).tr z362).tr z189.forward).tr z4).tr z39.forward).tr z358.forward) n67
  let r97 := r10 * f
  have z365 : Edge H r10 f r97 := Edge.lift H r10 f
  have z366 : Edge H r97 a⁻¹ r86 := recover ((((((((z218.tr z19).tr z341.forward).tr z295).tr z239.forward).tr z334).tr z179).tr z302.back).tr z365) n54
  have z367 : Edge H r97 b⁻¹ r86 := recover ((((((((z366.forward.tr z365.back).tr z283).tr z19).tr z231.forward).tr z172.back).tr z39.forward).tr z18.back).tr z365) n68
  have z368 : Edge H r97 a r88 := recover ((((((((z240.forward.tr z333.forward).tr z271).tr z18).tr z359.forward).tr z362).tr z337).tr z276).tr z365) n69
  have z369 : Edge H r97 b r88 := recover ((((((((z240.forward.tr z181.forward).tr z178).tr z334.forward).tr z330.forward).tr z210.forward).tr z288.forward).tr z35.forward).tr z365) n70
  have z370 : Edge H r97 c r12 := recover ((((((((z165.tr z9.forward).tr z3.forward).tr z39.forward).tr z359.forward).tr z355.forward).tr z316).tr z313).tr z365) n71
  have z371 : Edge H r97 e r12 := recover (((z165.tr z288.forward).tr z271).tr z365) n72
  have z372 : Edge H r97 f r31 := recover ((((((((z190.forward.tr z348.forward).tr z350).tr z367.forward).tr z368).tr z240.forward).tr z336).tr z35.forward).tr z365) n35
  have z373 : Edge H r78 c r97 := recover ((((((((z371.tr z270.forward).tr z316).tr z308).tr z365).tr z372).tr z63.forward).tr z10.forward).tr z178) n73
  have z374 : Edge H r78 e r97 := recover ((((((((z372.tr z63.forward).tr z280.forward).tr z345.forward).tr z334.forward).tr z211.forward).tr z328).tr z181.forward).tr z178) n74
  let R : Fin 25 → G := ![r1,r2,r3,r4,r6,r8,r10,r11,r12,r14,r31,r34,r38,r41,r45,r74,r76,r78,r80,r86,r87,r88,r89,r96,r97]
  apply cover five H a b c f e R rfl
  intro i
  fin_cases i
  · exact ⟨7,7,15,13,15,z19.forward,z39.forward,z172,z341.forward,z231.forward⟩
  · exact ⟨0,0,17,14,17,z1.forward,z2,z178,z292.forward,z326.forward⟩
  · exact ⟨6,6,0,19,0,z313,z308,z3.forward,z188,z4⟩
  · exact ⟨9,9,2,22,2,z170,z288.forward,z5.forward,z212,z9.forward⟩
  · exact ⟨1,1,22,9,22,z10.forward,z14.forward,z275.forward,z339.forward,z280.forward⟩
  · exact ⟨2,2,1,16,1,z310,z316,z15.forward,z349.forward,z269⟩
  · exact ⟨12,12,7,24,7,z302,z320.forward,z283,z365,z18⟩
  · exact ⟨10,10,23,8,23,z155.forward,z156.forward,z358.forward,z167.forward,z359.forward⟩
  · exact ⟨3,3,5,20,5,z165,z171.forward,z20.forward,z221,z270.forward⟩
  · exact ⟨14,14,6,17,6,z200,z287,z271,z342.forward,z35.forward⟩
  · exact ⟨4,4,20,3,20,z63.forward,z70.forward,z190.forward,z266,z192.forward⟩
  · exact ⟨5,5,4,18,4,z311.forward,z317.forward,z71.forward,z335.forward,z226⟩
  · exact ⟨11,11,10,21,10,z256,z319,z321,z298.forward,z158.forward⟩
  · exact ⟨8,8,11,23,11,z294,z196.forward,z81.forward,z360.forward,z296⟩
  · exact ⟨13,13,12,15,12,z295.forward,z258,z322.forward,z239.forward,z107.forward⟩
  · exact ⟨23,23,21,11,21,z356.forward,z357.forward,z211.forward,z229,z330.forward⟩
  · exact ⟨19,19,14,0,14,z347.forward,z350,z351,z175.forward,z352.forward⟩
  · exact ⟨15,15,24,12,24,z334.forward,z343.forward,z373,z179,z374⟩
  · exact ⟨16,16,9,1,9,z346.forward,z353.forward,z333.forward,z181.forward,z336⟩
  · exact ⟨24,24,13,7,13,z366.forward,z367.forward,z193.forward,z218,z297.forward⟩
  · exact ⟨22,22,16,2,16,z300.forward,z337,z348.forward,z189.forward,z354.forward⟩
  · exact ⟨18,18,3,4,3,z240.forward,z328,z210.forward,z332,z329⟩
  · exact ⟨17,17,19,6,19,z344.forward,z345.forward,z274,z276,z279⟩
  · exact ⟨20,20,18,5,18,z361,z362,z363,z355.forward,z364⟩
  · exact ⟨21,21,8,10,8,z368,z369,z370,z372,z371⟩
end Table
end Burnside.Row

end Burnside5
