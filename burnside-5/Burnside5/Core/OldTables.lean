-- Burnside5/Core/OldTables.lean
import Burnside5.Core.SquareIndex
import Burnside5.Core.Mid

namespace Burnside5

/-!
Two right-coset certificates over the exponent-five law.
The numbered edges are proved from membership in H, multiplication,
inversion and fifth-power equations. No distinctness of cosets is assumed.
-/
namespace Burnside.Old.Tables
open Square.Certificate Subgroup
variable {G : Type*} [Group G] {H : Subgroup G}

def delta (b y x : G) : G := y⁻¹ * x⁻¹ * b⁻¹ * x⁻¹ * b * x^2 * y
def short (y x : G) : G := x⁻¹ * y⁻¹ * x * y⁻¹
def Four (H : Subgroup G) (f : G → G) (x : G) : Prop :=
  f x ∈ H ∧ f (x^2) ∈ H ∧ f x⁻¹ ∈ H ∧ f (x^2)⁻¹ ∈ H

private theorem boundFive {x y : G} (five : Five G) (gen : Subgroup.closure ({x,y} : Set G) = ⊤)
    (r : Fin 5 → G) (h₀ : r 0 = 1)
    (h : ∀ i, ∃ j k, Edge H (r i) x (r j) ∧ Edge H (r i) y (r k)) :
    H.FiniteIndex ∧ H.index ≤ 5 := by
  have hm : ∀ g, Moves H r g := by
    intro g
    have hg : g ∈ Subgroup.closure ({x,y} : Set G) := by rw [gen]; exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem z hz =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      intro i
      obtain ⟨j,k,hj,hk⟩ := h i
      rcases hz with rfl | rfl
      · exact ⟨j,hj⟩
      · exact ⟨k,hk⟩
    | one => exact fun i => ⟨i,Edge.same _ _⟩
    | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂
    | inv a _ ha =>
      have he : a⁻¹ = a*a*a*a := inv_eq_of_mul_eq_one_left (by
        simpa only [pow_succ, pow_zero, one_mul] using five a)
      rw [he]
      exact ((ha.mul ha).mul ha).mul ha
  have sur : Function.Surjective (fun i => (↑(r i)⁻¹ : G ⧸ H)) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨j,hj⟩ := hm g⁻¹ 0
    rw [h₀] at hj
    exact ⟨j, by simpa only [inv_inv] using hj.done⟩
  let : Finite (G ⧸ H) := Finite.of_surjective _ sur
  refine ⟨Subgroup.finiteIndex_of_finite_quotient, ?_⟩
  rw [Subgroup.index_eq_card]
  simpa using Nat.card_le_card_of_surjective _ sur

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem u_index {x y : G} (five : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (d0 : Four H (delta y y) x) (d1 : Four H (delta (y^2)⁻¹ y) x)
    (d2 : Four H (delta (y^2) y) x) :
    H.FiniteIndex ∧ H.index ≤ 25 := by
  let r1 := (1:G)
  have s0 : y⁻¹*x⁻¹*y⁻¹*x⁻¹*y*x*x*y ∈ H := by
    have h := d0.1
    simp only [delta] at h
    simpa only [pow_two, mul_inv_rev, inv_inv, mul_assoc] using h
  let r2 := r1 * y⁻¹
  have e1 : Edge H r1 y⁻¹ r2 := Edge.lift H r1 y⁻¹
  let r3 := r2 * x⁻¹
  have e2 : Edge H r2 x⁻¹ r3 := Edge.lift H r2 x⁻¹
  let r4 := r3 * y⁻¹
  have e3 : Edge H r3 y⁻¹ r4 := Edge.lift H r3 y⁻¹
  let r5 := r4 * x⁻¹
  have e4 : Edge H r4 x⁻¹ r5 := Edge.lift H r4 x⁻¹
  let r6 := r5 * y
  have e5 : Edge H r5 y r6 := Edge.lift H r5 y
  let r7 := r6 * x
  have e6 : Edge H r6 x r7 := Edge.lift H r6 x
  let r8 := r7 * x
  have e7 : Edge H r7 x r8 := Edge.lift H r7 x
  have e8 : Edge H r8 y r1 := ((((((e1.tr e2).tr e3).tr e4).tr e5).tr e6).tr e7).seed s0
  have e9 : Edge H r8 1 r2 := (e1.join e8.back).sym
  have e10 : Edge H r2 x⁻¹ r7 := e9.left e7.back
  have e11 : Edge H r7 1 r3 := (e2.join e10).sym
  have e12 : Edge H r3 x⁻¹ r6 := e11.left e6.back
  have s1 : y⁻¹*x⁻¹*x⁻¹*y⁻¹*x⁻¹*x⁻¹*y*x⁻¹*y ∈ H := by
    have h := d0.2.1
    simp only [delta, fourth five] at h
    simpa only [pow_two, mul_inv_rev, inv_inv, mul_assoc] using h
  let r9 := r5 * x⁻¹
  have e13 : Edge H r5 x⁻¹ r9 := Edge.lift H r5 x⁻¹
  let r10 := r9 * x⁻¹
  have e14 : Edge H r9 x⁻¹ r10 := Edge.lift H r9 x⁻¹
  let r11 := r10 * y
  have e15 : Edge H r10 y r11 := Edge.lift H r10 y
  let r12 := r11 * x⁻¹
  have e16 : Edge H r11 x⁻¹ r12 := Edge.lift H r11 x⁻¹
  have e17 : Edge H r12 y r1 := (((((((e1.tr e2).tr e12).tr e5.back).tr e13).tr e14).tr e15).tr e16).seed s1
  have e18 : Edge H r12 1 r2 := (e1.join e17.back).sym
  have e19 : Edge H r2 x r11 := e18.left e16.forward
  have s2 : y⁻¹*x*y⁻¹*x*y*x⁻¹*x⁻¹*y ∈ H := by
    have h := d0.2.2.1
    simp only [delta, inv_pow, inv_inv] at h
    simpa only [pow_two, mul_inv_rev, inv_inv, mul_assoc] using h
  let r13 := r9 * y
  have e20 : Edge H r9 y r13 := Edge.lift H r9 y
  let r14 := r13 * x⁻¹
  have e21 : Edge H r13 x⁻¹ r14 := Edge.lift H r13 x⁻¹
  let r15 := r14 * x⁻¹
  have e22 : Edge H r14 x⁻¹ r15 := Edge.lift H r14 x⁻¹
  have e23 : Edge H r15 y r1 := ((((((e1.tr e19).tr e15.back).tr e14.forward).tr e20).tr e21).tr e22).seed s2
  have e24 : Edge H r15 1 r2 := (e1.join e23.back).sym
  have e25 : Edge H r2 x r14 := e24.left e22.forward
  have e26 : Edge H r14 1 r11 := (e19.join e25).sym
  have e27 : Edge H r11 x r13 := e26.left e21.forward
  have s3 : y⁻¹*x*x*y⁻¹*x*x*y*x*y ∈ H := by
    have h := d0.2.2.2
    simp only [delta, inv_pow, fourth five, inv_inv] at h
    simpa only [pow_two, mul_inv_rev, inv_inv, mul_assoc] using h
  have s4 : y⁻¹*x⁻¹*y*y*x⁻¹*y⁻¹*y⁻¹*x*x*y ∈ H := by
    have h := d1.1
    simp only [delta, inv_inv] at h
    simpa only [pow_two, mul_inv_rev, inv_inv, mul_assoc] using h
  let r16 := r3 * y
  have e29 : Edge H r3 y r16 := Edge.lift H r3 y
  let r17 := r16 * y
  have e30 : Edge H r16 y r17 := Edge.lift H r16 y
  let r18 := r17 * x⁻¹
  have e31 : Edge H r17 x⁻¹ r18 := Edge.lift H r17 x⁻¹
  let r19 := r18 * y⁻¹
  have e32 : Edge H r18 y⁻¹ r19 := Edge.lift H r18 y⁻¹
  let r20 := r19 * y⁻¹
  have e33 : Edge H r19 y⁻¹ r20 := Edge.lift H r19 y⁻¹
  let r21 := r20 * x
  have e34 : Edge H r20 x r21 := Edge.lift H r20 x
  let r22 := r21 * x
  have e35 : Edge H r21 x r22 := Edge.lift H r21 x
  have e36 : Edge H r22 y r1 := ((((((((e1.tr e2).tr e29).tr e30).tr e31).tr e32).tr e33).tr e34).tr e35).seed s4
  have e37 : Edge H r22 1 r2 := (e1.join e36.back).sym
  have e38 : Edge H r2 x⁻¹ r21 := e37.left e35.back
  have e39 : Edge H r21 1 r3 := (e2.join e38).sym
  have e40 : Edge H r3 x⁻¹ r20 := e39.left e34.back
  have e41 : Edge H r20 1 r6 := (e12.join e40).sym
  have e42 : Edge H r6 y r19 := e41.left e33.forward
  have s5 : y⁻¹*x⁻¹*x⁻¹*y*y*x⁻¹*x⁻¹*y⁻¹*y⁻¹*x⁻¹*y ∈ H := by
    have h := d1.2.1
    simp only [delta, fourth five, inv_inv] at h
    simpa only [pow_two, mul_inv_rev, inv_inv, mul_assoc] using h
  let r23 := r18 * x⁻¹
  have e43 : Edge H r18 x⁻¹ r23 := Edge.lift H r18 x⁻¹
  let r24 := r23 * x⁻¹
  have e44 : Edge H r23 x⁻¹ r24 := Edge.lift H r23 x⁻¹
  let r25 := r24 * y⁻¹
  have e45 : Edge H r24 y⁻¹ r25 := Edge.lift H r24 y⁻¹
  let r26 := r25 * y⁻¹
  have e46 : Edge H r25 y⁻¹ r26 := Edge.lift H r25 y⁻¹
  let r27 := r26 * x⁻¹
  have e47 : Edge H r26 x⁻¹ r27 := Edge.lift H r26 x⁻¹
  have e48 : Edge H r27 y r1 := (((((((((e1.tr e2).tr e12).tr e42).tr e32.forward).tr e43).tr e44).tr e45).tr e46).tr e47).seed s5
  have e49 : Edge H r27 1 r2 := (e1.join e48.back).sym
  have e50 : Edge H r2 x r26 := e49.left e47.forward
  have e51 : Edge H r26 1 r11 := (e19.join e50).sym
  have e52 : Edge H r11 y r25 := e51.left e46.forward
  have s6 : y⁻¹*x*y*y*x*y⁻¹*y⁻¹*x⁻¹*x⁻¹*y ∈ H := by
    have h := d1.2.2.1
    simp only [delta, inv_pow, inv_inv] at h
    simpa only [pow_two, mul_inv_rev, inv_inv, mul_assoc] using h
  let r28 := r23 * y⁻¹
  have e53 : Edge H r23 y⁻¹ r28 := Edge.lift H r23 y⁻¹
  let r29 := r28 * y⁻¹
  have e54 : Edge H r28 y⁻¹ r29 := Edge.lift H r28 y⁻¹
  let r30 := r29 * x⁻¹
  have e55 : Edge H r29 x⁻¹ r30 := Edge.lift H r29 x⁻¹
  let r31 := r30 * x⁻¹
  have e56 : Edge H r30 x⁻¹ r31 := Edge.lift H r30 x⁻¹
  have e57 : Edge H r31 y r1 := ((((((((e1.tr e19).tr e52).tr e45.forward).tr e44.forward).tr e53).tr e54).tr e55).tr e56).seed s6
  have e58 : Edge H r31 1 r2 := (e1.join e57.back).sym
  have e59 : Edge H r2 x r30 := e58.left e56.forward
  have e60 : Edge H r30 1 r11 := (e19.join e59).sym
  have e61 : Edge H r11 x r29 := e60.left e55.forward
  have e62 : Edge H r29 1 r13 := (e27.join e61).sym
  have e63 : Edge H r13 y r28 := e62.left e54.forward
  have s7 : y⁻¹*x*x*y*y*x*x*y⁻¹*y⁻¹*x*y ∈ H := by
    have h := d1.2.2.2
    simp only [delta, inv_pow, fourth five, inv_inv] at h
    simpa only [pow_two, mul_inv_rev, inv_inv, mul_assoc] using h
  have s8 : y⁻¹*x⁻¹*y⁻¹*y⁻¹*x⁻¹*y*y*x*x*y ∈ H := by
    have h := d2.1
    simp only [delta] at h
    simpa only [pow_two, mul_inv_rev, inv_inv, mul_assoc] using h
  let r32 := r4 * y⁻¹
  have e65 : Edge H r4 y⁻¹ r32 := Edge.lift H r4 y⁻¹
  let r33 := r32 * x⁻¹
  have e66 : Edge H r32 x⁻¹ r33 := Edge.lift H r32 x⁻¹
  let r34 := r33 * y
  have e67 : Edge H r33 y r34 := Edge.lift H r33 y
  let r35 := r34 * y
  have e68 : Edge H r34 y r35 := Edge.lift H r34 y
  let r36 := r35 * x
  have e69 : Edge H r35 x r36 := Edge.lift H r35 x
  let r37 := r36 * x
  have e70 : Edge H r36 x r37 := Edge.lift H r36 x
  have e71 : Edge H r37 y r1 := ((((((((e1.tr e2).tr e3).tr e65).tr e66).tr e67).tr e68).tr e69).tr e70).seed s8
  have e72 : Edge H r37 1 r2 := (e1.join e71.back).sym
  have e73 : Edge H r2 x⁻¹ r36 := e72.left e70.back
  have e74 : Edge H r36 1 r3 := (e2.join e73).sym
  have e75 : Edge H r3 x⁻¹ r35 := e74.left e69.back
  have e76 : Edge H r35 1 r6 := (e12.join e75).sym
  have e77 : Edge H r6 y⁻¹ r34 := e76.left e68.back
  have e78 : Edge H r34 1 r5 := (e5.back.join e77).sym
  have e79 : Edge H r5 y⁻¹ r33 := e78.left e67.back
  have s9 : y⁻¹*x⁻¹*x⁻¹*y⁻¹*y⁻¹*x⁻¹*x⁻¹*y*y*x⁻¹*y ∈ H := by
    have h := d2.2.1
    simp only [delta, fourth five] at h
    simpa only [pow_two, mul_inv_rev, inv_inv, mul_assoc] using h
  let r38 := r33 * x⁻¹
  have e80 : Edge H r33 x⁻¹ r38 := Edge.lift H r33 x⁻¹
  let r39 := r38 * x⁻¹
  have e81 : Edge H r38 x⁻¹ r39 := Edge.lift H r38 x⁻¹
  let r40 := r39 * y
  have e82 : Edge H r39 y r40 := Edge.lift H r39 y
  let r41 := r40 * y
  have e83 : Edge H r40 y r41 := Edge.lift H r40 y
  let r42 := r41 * x⁻¹
  have e84 : Edge H r41 x⁻¹ r42 := Edge.lift H r41 x⁻¹
  have e85 : Edge H r42 y r1 := (((((((((e1.tr e2).tr e12).tr e5.back).tr e79).tr e80).tr e81).tr e82).tr e83).tr e84).seed s9
  have e86 : Edge H r42 1 r2 := (e1.join e85.back).sym
  have e87 : Edge H r2 x r41 := e86.left e84.forward
  have e88 : Edge H r41 1 r11 := (e19.join e87).sym
  have e89 : Edge H r11 y⁻¹ r40 := e88.left e83.back
  have e90 : Edge H r40 1 r10 := (e15.back.join e89).sym
  have e91 : Edge H r10 y⁻¹ r39 := e90.left e82.back
  have s10 : y⁻¹*x*y⁻¹*y⁻¹*x*y*y*x⁻¹*x⁻¹*y ∈ H := by
    have h := d2.2.2.1
    simp only [delta, inv_pow, inv_inv] at h
    simpa only [pow_two, mul_inv_rev, inv_inv, mul_assoc] using h
  let r43 := r38 * y
  have e92 : Edge H r38 y r43 := Edge.lift H r38 y
  let r44 := r43 * y
  have e93 : Edge H r43 y r44 := Edge.lift H r43 y
  let r45 := r44 * x⁻¹
  have e94 : Edge H r44 x⁻¹ r45 := Edge.lift H r44 x⁻¹
  let r46 := r45 * x⁻¹
  have e95 : Edge H r45 x⁻¹ r46 := Edge.lift H r45 x⁻¹
  have e96 : Edge H r46 y r1 := ((((((((e1.tr e19).tr e15.back).tr e91).tr e81.forward).tr e92).tr e93).tr e94).tr e95).seed s10
  have e97 : Edge H r46 1 r2 := (e1.join e96.back).sym
  have e98 : Edge H r2 x r45 := e97.left e95.forward
  have e99 : Edge H r45 1 r11 := (e19.join e98).sym
  have e100 : Edge H r11 x r44 := e99.left e94.forward
  have e101 : Edge H r44 1 r13 := (e27.join e100).sym
  have e102 : Edge H r13 y⁻¹ r43 := e101.left e93.back
  have e103 : Edge H r43 1 r9 := (e20.back.join e102).sym
  have e104 : Edge H r9 y⁻¹ r38 := e103.left e92.back
  have s11 : y⁻¹*x*x*y⁻¹*y⁻¹*x*x*y*y*x*y ∈ H := by
    have h := d2.2.2.2
    simp only [delta, inv_pow, fourth five, inv_inv] at h
    simpa only [pow_two, mul_inv_rev, inv_inv, mul_assoc] using h
  have e106 : Edge H r38 y⁻¹ r23 := e104.missing ((e53.tr e63.back).tr e20.back) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y⁻¹))
  have e107 : Edge H r25 x⁻¹ r1 := ((e106.tr e44).tr e45).missing (((((e1.tr e2).tr e3).tr e4).tr e79).tr e80) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y⁻¹*x⁻¹))
  have e108 : Edge H r39 y⁻¹ r24 := e91.missing ((e45.tr e52.back).tr e15.back) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y⁻¹))
  have e109 : Edge H r33 y⁻¹ r18 := e79.missing ((e32.tr e42.back).tr e5.back) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y⁻¹))
  have e110 : Edge H r16 x r1 := ((e109.tr e31.forward).tr e30.back).missing (((((e1.tr e19).tr e15.back).tr e14.forward).tr e104).tr e80.forward) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y⁻¹*x))
  have e111 : Edge H r32 y⁻¹ r17 := e65.missing ((e30.back.tr e29.back).tr e3) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y⁻¹))
  have e112 : Edge H r13 x r6 := e27.missing ((e12.forward.tr e2.forward).tr e19) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x))
  let r47 := r1 * y
  have e113 : Edge H r1 y r47 := Edge.lift H r1 y
  have e114 : Edge H r47 x⁻¹ r17 := e113.missing (((((((e111.forward.tr e66).tr e79.forward).tr e13).tr e20).tr e27.back).tr e52).tr e107) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y*x⁻¹))
  have e115 : Edge H r19 x⁻¹ r28 := ((((((e113.tr e114).tr e111.forward).tr e65.forward).tr e4).tr e5).tr e42).missing ((((((e53.forward.tr e106.forward).tr e81).tr e91.forward).tr e15).tr e19.back).tr e1.forward) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y*x⁻¹*y))
  have e116 : Edge H r47 x r24 := e113.missing (((((((e108.forward.tr e81.forward).tr e104.forward).tr e13.forward).tr e5).tr e12.forward).tr e29).tr e110) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y*x))
  let r48 := r2 * y⁻¹
  have e117 : Edge H r2 y⁻¹ r48 := Edge.lift H r2 y⁻¹
  have e118 : Edge H r48 x⁻¹ r4 := e117.missing ((((((((((((e65.tr e111).tr e31).tr e32).tr e42.back).tr e112.back).tr e20.back).tr e104).tr e81).tr e108).tr e45).tr e107).tr e1) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y⁻¹*x⁻¹*y⁻¹))
  have e119 : Edge H r48 x r10 := e117.missing ((((((((((((e91.tr e108).tr e44.forward).tr e53).tr e63.back).tr e112).tr e5.back).tr e79).tr e66.forward).tr e111).tr e30.back).tr e110).tr e1) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y⁻¹*x*y⁻¹))
  have e120 : Edge H r19 x r16 := ((((((e117.tr e119).tr e91).tr e81.forward).tr e106).tr e43.forward).tr e32).missing (e29.back.tr e2.forward) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y⁻¹*x))
  have e121 : Edge H r25 x r28 := (((((((((e117.tr e119).tr e14.forward).tr e104).tr e80.forward).tr e66.forward).tr e111).tr e114.forward).tr e116).tr e45).missing (((e115.forward.tr e42.back).tr e12.forward).tr e2.forward) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y⁻¹*x*x))
  let r49 := r32 * x
  have e122 : Edge H r32 x r49 := Edge.lift H r32 x
  have e123 : Edge H r49 y⁻¹ r47 := e122.missing ((((((((((((e113.back.tr e107.forward).tr e52.back).tr e15.back).tr e14.forward).tr e104).tr e106).tr e43.forward).tr e32).tr e42.back).tr e12.forward).tr e3).tr e65) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x*y⁻¹*y⁻¹))
  have e124 : Edge H r49 x r39 := e122.missing ((((((((((((e108.tr e44.forward).tr e43.forward).tr e32).tr e120).tr e110).tr e1).tr e19).tr e27).tr e20.back).tr e13.forward).tr e4.forward).tr e65) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x*x*y⁻¹))
  have e125 : Edge H r49 y r48 := e122.missing ((((((((((((e119.tr e14.forward).tr e20).tr e112).tr e12.forward).tr e29).tr e110).tr e107.forward).tr e45.forward).tr e44.forward).tr e43.forward).tr e109.forward).tr e66.forward) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x*y*x))
  let r : Fin 25 → G := ![r1,r2,r3,r4,r5,r6,r9,r10,r11,r13,r16,r17,r18,r19,r23,r24,r25,r28,r32,r33,r38,r39,r47,r48,r49]
  refine bound (H := H) five gen r rfl ?_
  intro i
  fin_cases i
  · exact ⟨16,22,e107.forward,e113⟩
  · exact ⟨8,0,e19,e1.forward⟩
  · exact ⟨1,10,e2.forward,e29⟩
  · exact ⟨23,2,e118.forward,e3.forward⟩
  · exact ⟨3,5,e4.forward,e5⟩
  · exact ⟨2,13,e12.forward,e42⟩
  · exact ⟨4,9,e13.forward,e20⟩
  · exact ⟨6,8,e14.forward,e15⟩
  · exact ⟨9,16,e27,e52⟩
  · exact ⟨5,17,e112,e63⟩
  · exact ⟨0,11,e110,e30⟩
  · exact ⟨22,18,e114.forward,e111.forward⟩
  · exact ⟨11,19,e31.forward,e109.forward⟩
  · exact ⟨10,12,e120,e32.forward⟩
  · exact ⟨12,20,e43.forward,e106.forward⟩
  · exact ⟨14,21,e44.forward,e108.forward⟩
  · exact ⟨17,15,e121,e45.forward⟩
  · exact ⟨13,14,e115.forward,e53.forward⟩
  · exact ⟨24,3,e122,e65.forward⟩
  · exact ⟨18,4,e66.forward,e79.forward⟩
  · exact ⟨19,6,e80.forward,e104.forward⟩
  · exact ⟨20,7,e81.forward,e91.forward⟩
  · exact ⟨15,24,e116,e123.forward⟩
  · exact ⟨7,1,e119,e117.forward⟩
  · exact ⟨21,23,e124,e125⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem a_index {x y : G} (five : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (d0 : Four H (short y) x) :
    H.FiniteIndex ∧ H.index ≤ 5 := by
  let r1 := (1:G)
  have s0 : x⁻¹*y⁻¹*x*y⁻¹ ∈ H := by
    have h := d0.1
    simp only [short] at h
    simpa only [pow_two, mul_inv_rev, inv_inv, mul_assoc] using h
  let r2 := r1 * x⁻¹
  have e1 : Edge H r1 x⁻¹ r2 := Edge.lift H r1 x⁻¹
  let r3 := r2 * y⁻¹
  have e2 : Edge H r2 y⁻¹ r3 := Edge.lift H r2 y⁻¹
  let r4 := r3 * x
  have e3 : Edge H r3 x r4 := Edge.lift H r3 x
  have e4 : Edge H r4 y⁻¹ r1 := ((e1.tr e2).tr e3).seed s0
  have s1 : x⁻¹*x⁻¹*y⁻¹*x*x*y⁻¹ ∈ H := by
    have h := d0.2.1
    simp only [short] at h
    simpa only [pow_two, mul_inv_rev, inv_inv, mul_assoc] using h
  let r5 := r2 * x⁻¹
  have e5 : Edge H r2 x⁻¹ r5 := Edge.lift H r2 x⁻¹
  let r6 := r5 * y⁻¹
  have e6 : Edge H r5 y⁻¹ r6 := Edge.lift H r5 y⁻¹
  let r7 := r6 * x
  have e7 : Edge H r6 x r7 := Edge.lift H r6 x
  let r8 := r7 * x
  have e8 : Edge H r7 x r8 := Edge.lift H r7 x
  have e9 : Edge H r8 y⁻¹ r1 := ((((e1.tr e5).tr e6).tr e7).tr e8).seed s1
  have e10 : Edge H r8 1 r4 := (e4.forward.join e9.forward).sym
  have e11 : Edge H r4 x⁻¹ r7 := e10.left e8.back
  have e12 : Edge H r7 1 r3 := (e3.back.join e11).sym
  have e13 : Edge H r3 x⁻¹ r6 := e12.left e7.back
  have s2 : x*y⁻¹*x⁻¹*y⁻¹ ∈ H := by
    have h := d0.2.2.1
    simp only [short, inv_inv] at h
    simpa only [pow_two, mul_inv_rev, inv_inv, mul_assoc] using h
  let r9 := r1 * x
  have e14 : Edge H r1 x r9 := Edge.lift H r1 x
  let r10 := r9 * y⁻¹
  have e15 : Edge H r9 y⁻¹ r10 := Edge.lift H r9 y⁻¹
  let r11 := r10 * x⁻¹
  have e16 : Edge H r10 x⁻¹ r11 := Edge.lift H r10 x⁻¹
  have e17 : Edge H r11 y⁻¹ r1 := ((e14.tr e15).tr e16).seed s2
  have e18 : Edge H r11 1 r4 := (e4.forward.join e17.forward).sym
  have e19 : Edge H r4 x r10 := e18.left e16.forward
  have s3 : x*x*y⁻¹*x⁻¹*x⁻¹*y⁻¹ ∈ H := by
    have h := d0.2.2.2
    simp only [short, inv_inv] at h
    simpa only [pow_two, mul_inv_rev, inv_inv, mul_assoc] using h
  let r12 := r9 * x
  have e20 : Edge H r9 x r12 := Edge.lift H r9 x
  let r13 := r12 * y⁻¹
  have e21 : Edge H r12 y⁻¹ r13 := Edge.lift H r12 y⁻¹
  let r14 := r13 * x⁻¹
  have e22 : Edge H r13 x⁻¹ r14 := Edge.lift H r13 x⁻¹
  let r15 := r14 * x⁻¹
  have e23 : Edge H r14 x⁻¹ r15 := Edge.lift H r14 x⁻¹
  have e24 : Edge H r15 y⁻¹ r1 := ((((e14.tr e20).tr e21).tr e22).tr e23).seed s3
  have e25 : Edge H r15 1 r4 := (e4.forward.join e24.forward).sym
  have e26 : Edge H r4 x r14 := e25.left e23.forward
  have e27 : Edge H r14 1 r10 := (e19.join e26).sym
  have e28 : Edge H r10 x r13 := e27.left e22.forward
  have e29 : Edge H r13 x r6 := e28.missing ((e13.forward.tr e3).tr e19) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x))
  have e30 : Edge H r12 x r5 := e20.missing ((e5.forward.tr e1.forward).tr e14) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x))
  let r16 := r1 * y⁻¹
  have e31 : Edge H r1 y⁻¹ r16 := Edge.lift H r1 y⁻¹
  let r17 := r2 * y
  have e32 : Edge H r2 y r17 := Edge.lift H r2 y
  let r18 := r3 * y⁻¹
  have e33 : Edge H r3 y⁻¹ r18 := Edge.lift H r3 y⁻¹
  let r19 := r4 * y
  let r20 := r5 * y
  have e35 : Edge H r5 y r20 := Edge.lift H r5 y
  let r21 := r6 * y⁻¹
  have e36 : Edge H r6 y⁻¹ r21 := Edge.lift H r6 y⁻¹
  let r22 := r9 * y
  have e37 : Edge H r9 y r22 := Edge.lift H r9 y
  let r23 := r10 * y⁻¹
  have e38 : Edge H r10 y⁻¹ r23 := Edge.lift H r10 y⁻¹
  let r24 := r12 * y
  have e39 : Edge H r12 y r24 := Edge.lift H r12 y
  have e40 : Edge H r24 x r21 := e39.missing (((((((e36.forward.tr e13.forward).tr e2.forward).tr e1.forward).tr e4.forward).tr e19).tr e15.forward).tr e20) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y*x))
  let r25 := r13 * y⁻¹
  have e41 : Edge H r13 y⁻¹ r25 := Edge.lift H r13 y⁻¹
  have e42 : Edge H r25 x r20 := e41.missing (((((((e35.back.tr e5.forward).tr e2).tr e3).tr e4).tr e14).tr e15).tr e28) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y⁻¹*x))
  have e43 : Edge H r25 1 r12 := (((((((((((((((((((e42.tr e35.back).tr e30.back).tr e21).tr e29).tr e36).tr e40.back).tr e39.back).tr e30).tr e6).tr e29.back).tr e41).tr e42).tr e35.back).tr e30.back).tr e21).tr e29).tr e36).tr e40.back).tr e39.back).loop (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x*y⁻¹*x⁻¹*y⁻¹))
  have e45 : Edge H r12 y r13 := e43.left e41.forward
  have e46 : Edge H r24 1 r13 := e39.join e45
  have e47 : Edge H r13 x r21 := e46.left e40
  have e48 : Edge H r13 y⁻¹ r12 := e46.left e39.back
  have e49 : Edge H r21 1 r6 := (e29.join e47).sym
  have e50 : Edge H r6 y r6 := e49.left e36.forward
  have e51 : Edge H r6 1 r5 := (e6.forward.join e50).sym
  have e53 : Edge H r5 x⁻¹ r13 := e51.left e29.back
  have e54 : Edge H r5 y r5 := e51.left e6.forward
  have e55 : Edge H r20 1 r5 := e35.join e54
  have e56 : Edge H r5 y⁻¹ r5 := e55.left e35.back
  have e57 : Edge H r13 1 r12 := (e30.back.join e53).sym
  have e58 : Edge H r12 x⁻¹ r10 := e57.left e28.back
  have e60 : Edge H r12 y⁻¹ r12 := e57.left e48
  have e61 : Edge H r10 1 r9 := (e20.back.join e58).sym
  have e62 : Edge H r9 x⁻¹ r4 := e61.left e19.back
  have e63 : Edge H r9 y r9 := e61.left e15.forward
  have e64 : Edge H r9 y⁻¹ r23 := e61.left e38
  have e65 : Edge H r22 1 r9 := e37.join e63
  have e66 : Edge H r9 y⁻¹ r9 := e65.left e37.back
  have e67 : Edge H r23 1 r9 := e64.join e66
  have e68 : Edge H r9 y r9 := e67.left e64.forward
  have e69 : Edge H r4 1 r1 := (e14.back.join e62).sym
  have e70 : Edge H r1 x⁻¹ r3 := e69.left e3.back
  have e72 : Edge H r1 y⁻¹ r1 := e69.left e4
  have e73 : Edge H r16 1 r1 := e31.join e72
  have e74 : Edge H r1 y r1 := e73.left e31.forward
  have e78 : Edge H r3 1 r2 := (e1.join e70).sym
  have e79 : Edge H r2 y r2 := e78.left e2.forward
  have e80 : Edge H r2 y⁻¹ r18 := e78.left e33
  have e81 : Edge H r17 1 r2 := e32.join e79
  have e82 : Edge H r2 y⁻¹ r2 := e81.left e32.back
  have e83 : Edge H r18 1 r2 := e80.join e82
  have e84 : Edge H r2 y r2 := e83.left e80.forward
  let r : Fin 5 → G := ![r1,r2,r5,r9,r12]
  refine boundFive (H := H) five gen r rfl ?_
  intro i
  fin_cases i
  · exact ⟨3,0,e14,e74⟩
  · exact ⟨0,1,e1.forward,e84⟩
  · exact ⟨1,2,e5.forward,e56.forward⟩
  · exact ⟨4,3,e20,e68⟩
  · exact ⟨2,4,e30,e60.forward⟩

end Burnside.Old.Tables

end Burnside5
