-- Burnside5/Core/NormTable.lean
import Burnside5.Core.SquareIndex

namespace Burnside5

/-!
Right-coset proof of the normalizer subgroup bound. Each Edge is an
actual subgroup membership proof, independently of the final table.
-/
namespace Burnside.NormTable
open Subgroup Burnside.Square.Certificate
variable {G : Type*} [Group G]

private theorem bound {H : Subgroup G} {a b c f e : G} (five : Five G)
    (r : Fin 25 → G) (h₀ : r 0 = 1)
    (h : ∀ i, ∃ j k l m n, Edge H (r i) a (r j) ∧ Edge H (r i) b (r k) ∧
       Edge H (r i) c (r l) ∧ Edge H (r i) f (r m) ∧ Edge H (r i) e (r n)) :
    H.IsFiniteRelIndex (closure ({a,b,c,f,e} : Set G)) ∧
    H.relIndex (closure ({a,b,c,f,e} : Set G)) ≤ 25 := by
  let B := closure ({a,b,c,f,e} : Set G)
  have hm : ∀ g ∈ B, Moves H r g := by
    intro g hg
    unfold B at hg
    induction hg using Subgroup.closure_induction with
    | mem z hz =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      intro i
      obtain ⟨j,k,l,m,n,hj,hk,hl,hm,hn⟩ := h i
      rcases hz with h' | h' | h' | h' | h' <;> subst z
      · exact ⟨j,hj⟩
      · exact ⟨k,hk⟩
      · exact ⟨l,hl⟩
      · exact ⟨m,hm⟩
      · exact ⟨n,hn⟩
    | one => exact fun i => ⟨i,Edge.same _ _⟩
    | mul _ _ _ _ h₁ h₂ => exact h₁.mul h₂
    | inv a _ ha =>
      have he : a⁻¹ = a*a*a*a := inv_eq_of_mul_eq_one_left (by
        simpa only [pow_succ, pow_zero, one_mul] using five a)
      rw [he]
      exact ((ha.mul ha).mul ha).mul ha
  let Q := B ⧸ H.subgroupOf B
  have witness (q : Q) : ∃ i : Fin 25, Edge H 1 ((Quotient.out q : B).val)⁻¹ (r i) := by
    obtain ⟨i,hi⟩ := hm _ (B.inv_mem (Quotient.out q).property) 0
    exact ⟨i,by rwa [h₀] at hi⟩
  let rep (q : Q) : Fin 25 := Classical.choose (witness q)
  have key (q : Q) : Edge H 1 ((Quotient.out q : B).val)⁻¹ (r (rep q)) :=
    Classical.choose_spec (witness q)
  have inj : Function.Injective rep := by
    intro u v huv
    have hu := key u
    rw [huv] at hu
    have hv := key v
    have eq : (↑(Quotient.out u : B) : Q) = ↑(Quotient.out v : B) := by
      apply QuotientGroup.eq.mpr
      rw [mem_subgroupOf]
      unfold Edge at hu hv
      change ((Quotient.out u : B).val)⁻¹ * (Quotient.out v : B).val ∈ H
      convert H.mul_mem hu (H.inv_mem hv) using 1
      group
    exact (Quotient.out_eq u).symm.trans (eq.trans (Quotient.out_eq v))
  let : Finite Q := Finite.of_injective rep inj
  refine ⟨isFiniteRelIndex_iff_finiteIndex.mpr finiteIndex_of_finite_quotient, ?_⟩
  change (H.subgroupOf B).index ≤ 25
  rw [Subgroup.index_eq_card]
  simpa [Q] using Nat.card_le_card_of_injective rep inj

private theorem next {x a b : G} (h : cj a x = b) {k : ℕ} {u : G}
    (i : cj u (x^k) = a) : cj u (x^(k+1)) = b := by
  rw [← h, ← i, pow_succ]
  unfold cj; group

private theorem shiftMul {x a b c d : G} (h : cj a x = b)
    (k : cj c x = d) : cj (a*c) x = b*d := by
  rw [← h, ← k]
  unfold cj; group

private theorem shiftInv {x a b : G} (h : cj a x = b) : cj a⁻¹ x = b⁻¹ := by
  rw [← h]
  unfold cj; group

private theorem norm (h5 : Five G) {t a b c f e : G}
    (hab : cj a t = b) (hbc : cj b t = c) (hcf : cj c t = f) (hfe : cj f t = e) :
    a * b * c * f * e = 1 := by
  calc
    _ = (a * t⁻¹)^5 * t^5 := by
      rw [← hfe, ← hcf, ← hbc, ← hab]
      unfold cj
      rw [show (a * t⁻¹)^5 = a * t⁻¹ * (a * t⁻¹) * (a * t⁻¹) * (a * t⁻¹) * (a * t⁻¹)
        by simp only [pow_succ, pow_zero, one_mul]]
      group; simp [pow_succ, mul_assoc]
    _ = 1 := by rw [h5, h5, one_mul]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem table (h5 : Five G) (H : Subgroup G) (x a b c f e : G)
    (sa : cj a x = b) (sb : cj b x = c) (sc : cj c x = f)
    (sf : cj f x = e) (se : cj e x = a)
    (hb : b ∈ H) (he : e ∈ H) (h1 : c * f⁻¹ ∈ H) (h2 : c⁻¹ * f ∈ H)
    (h3 : c * c * f⁻¹ * f⁻¹ ∈ H) (h4 : c⁻¹ * c⁻¹ * f * f ∈ H) :
    H.IsFiniteRelIndex (closure ({a,b,c,f,e} : Set G)) ∧
    H.relIndex (closure ({a,b,c,f,e} : Set G)) ≤ 25 := by
  have sa1 : cj a (x^1) = b := by simpa using sa
  have sb1 : cj b (x^1) = c := by simpa using sb
  have sc1 : cj c (x^1) = f := by simpa using sc
  have sf1 : cj f (x^1) = e := by simpa using sf
  have se1 : cj e (x^1) = a := by simpa using se
  have sa2 : cj a (x^2) = c := next (k := 1) sb sa1
  have sb2 : cj b (x^2) = f := next (k := 1) sc sb1
  have sc2 : cj c (x^2) = e := next (k := 1) sf sc1
  have sf2 : cj f (x^2) = a := next (k := 1) se sf1
  have se2 : cj e (x^2) = b := next (k := 1) sa se1
  have sa3 : cj a (x^3) = f := next (k := 2) sc sa2
  have sb3 : cj b (x^3) = e := next (k := 2) sf sb2
  have sc3 : cj c (x^3) = a := next (k := 2) se sc2
  have sf3 : cj f (x^3) = b := next (k := 2) sa sf2
  have se3 : cj e (x^3) = c := next (k := 2) sb se2
  have sa4 : cj a (x^4) = e := next (k := 3) sf sa3
  have sb4 : cj b (x^4) = a := next (k := 3) se sb3
  have sc4 : cj c (x^4) = b := next (k := 3) sa sc3
  have sf4 : cj f (x^4) = c := next (k := 3) sb sf3
  have se4 : cj e (x^4) = f := next (k := 3) sc se3
  let r1 := (1:G)
  have s0 : b ∈ H := hb
  have e1 : Edge H r1 b r1 := by simpa [Edge,r1] using s0
  have s1 : e ∈ H := he
  have e2 : Edge H r1 e r1 := by simpa [Edge,r1] using s1
  have s2 : c*f⁻¹ ∈ H := h1
  let r2 := r1 * c
  have e3 : Edge H r1 c r2 := Edge.lift H r1 c
  have e4 : Edge H r2 f⁻¹ r1 := e3.seed s2
  have s3 : c⁻¹*f ∈ H := h2
  let r3 := r1 * c⁻¹
  have e5 : Edge H r1 c⁻¹ r3 := Edge.lift H r1 c⁻¹
  have e6 : Edge H r3 f r1 := e5.seed s3
  have s4 : c*c*f⁻¹*f⁻¹ ∈ H := h3
  let r4 := r2 * c
  have e7 : Edge H r2 c r4 := Edge.lift H r2 c
  let r5 := r4 * f⁻¹
  have e8 : Edge H r4 f⁻¹ r5 := Edge.lift H r4 f⁻¹
  have e9 : Edge H r5 f⁻¹ r1 := ((e3.tr e7).tr e8).seed s4
  have e10 : Edge H r5 1 r2 := (e4.forward.join e9.forward).sym
  have e11 : Edge H r2 f r4 := e10.left e8.forward
  have s5 : c⁻¹*c⁻¹*f*f ∈ H := h4
  let r6 := r3 * c⁻¹
  have e12 : Edge H r3 c⁻¹ r6 := Edge.lift H r3 c⁻¹
  let r7 := r6 * f
  have e13 : Edge H r6 f r7 := Edge.lift H r6 f
  have e14 : Edge H r7 f r1 := ((e5.tr e12).tr e13).seed s5
  have e15 : Edge H r7 1 r3 := (e6.back.join e14.back).sym
  have e16 : Edge H r3 f⁻¹ r6 := e15.left e13.back
  have e17 : Edge H r6 f⁻¹ r4 := e16.missing ((e11.back.tr e4).tr e6.back) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using h5 (f⁻¹))
  have e18 : Edge H r6 c⁻¹ r4 := e12.missing ((e7.back.tr e3.back).tr e5) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using h5 (c⁻¹))
  have e19 : Edge H r2 a r3 := (((e6.tr e1).tr e2).tr e3).missing (Edge.same H r3) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 sf3 sb3 se3 sc3)
  let r8 := r1 * a
  have e20 : Edge H r1 a r8 := Edge.lift H r1 a
  have e21 : Edge H r8 b r6 := e20.missing ((e12.forward.tr e6).tr e2) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 sa1 sb1 sc1 sf1)
  have e22 : Edge H r8 e r6 := e20.missing ((e16.forward.tr e5.forward).tr e1) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 sa4 se4 sf4 sc4)
  let r9 := r1 * a⁻¹
  have e23 : Edge H r1 a⁻¹ r9 := Edge.lift H r1 a⁻¹
  have e24 : Edge H r9 b⁻¹ r4 := e23.missing ((e7.back.tr e4).tr e2.back) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sa1) (shiftInv sb1) (shiftInv sc1) (shiftInv sf1))
  have e25 : Edge H r9 e⁻¹ r4 := e23.missing ((e11.back.tr e3.back).tr e1.back) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sa4) (shiftInv se4) (shiftInv sf4) (shiftInv sc4))
  let r10 := r2 * a⁻¹
  have e26 : Edge H r2 a⁻¹ r10 := Edge.lift H r2 a⁻¹
  let r11 := r2 * b
  have e27 : Edge H r2 b r11 := Edge.lift H r2 b
  let r12 := r2 * b⁻¹
  have e28 : Edge H r2 b⁻¹ r12 := Edge.lift H r2 b⁻¹
  let r13 := r2 * e
  have e29 : Edge H r2 e r13 := Edge.lift H r2 e
  let r14 := r2 * e⁻¹
  have e30 : Edge H r2 e⁻¹ r14 := Edge.lift H r2 e⁻¹
  let r15 := r3 * a
  have e31 : Edge H r3 a r15 := Edge.lift H r3 a
  let r16 := r3 * b
  have e32 : Edge H r3 b r16 := Edge.lift H r3 b
  let r17 := r3 * b⁻¹
  have e33 : Edge H r3 b⁻¹ r17 := Edge.lift H r3 b⁻¹
  have e34 : Edge H r17 a⁻¹ r13 := e33.missing ((e29.back.tr e4).tr e5) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sb4) (shiftInv sa4) (shiftInv se4) (shiftInv sf4))
  let r18 := r3 * e
  have e35 : Edge H r3 e r18 := Edge.lift H r3 e
  let r19 := r3 * e⁻¹
  have e36 : Edge H r3 e⁻¹ r19 := Edge.lift H r3 e⁻¹
  have e37 : Edge H r19 a⁻¹ r11 := e36.missing ((e27.back.tr e3.back).tr e6.back) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv se1) (shiftInv sa1) (shiftInv sb1) (shiftInv sc1))
  let r20 := r4 * a
  have e38 : Edge H r4 a r20 := Edge.lift H r4 a
  have e39 : Edge H r20 a r6 := e38.missing (((((((e12.forward.tr e5.forward).tr e2).tr e2).tr e1).tr e1).tr e4.forward).tr e11) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul sa2 sa2) (shiftMul sc2 sc2) (shiftMul se2 se2) (shiftMul sb2 sb2))
  let r21 := r4 * a⁻¹
  have e40 : Edge H r4 a⁻¹ r21 := Edge.lift H r4 a⁻¹
  let r22 := r4 * b⁻¹
  have e41 : Edge H r4 b⁻¹ r22 := Edge.lift H r4 b⁻¹
  have e42 : Edge H r22 a⁻¹ r18 := e41.missing ((e35.back.tr e16).tr e18) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sb4) (shiftInv sa4) (shiftInv se4) (shiftInv sf4))
  let r23 := r4 * e⁻¹
  have e43 : Edge H r4 e⁻¹ r23 := Edge.lift H r4 e⁻¹
  have e44 : Edge H r23 a⁻¹ r16 := e43.missing ((e32.back.tr e12).tr e17) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv se1) (shiftInv sa1) (shiftInv sb1) (shiftInv sc1))
  let r24 := r6 * a
  have e45 : Edge H r6 a r24 := Edge.lift H r6 a
  have e46 : Edge H r24 a r21 := e45.missing ((e40.forward.tr e38).tr e39) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using h5 (a))
  let r25 := r6 * b
  have e47 : Edge H r6 b r25 := Edge.lift H r6 b
  have e48 : Edge H r25 a r14 := e47.missing ((e30.forward.tr e11).tr e18.forward) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 sb4 sa4 se4 sf4)
  let r26 := r6 * e
  have e49 : Edge H r6 e r26 := Edge.lift H r6 e
  have e50 : Edge H r26 a r12 := e49.missing ((e28.forward.tr e7).tr e17.forward) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 se1 sa1 sb1 sc1)
  let r27 := r8 * a
  have e51 : Edge H r8 a r27 := Edge.lift H r8 a
  have e52 : Edge H r27 b r12 := e51.missing (((((((e28.forward.tr e7).tr e18.forward).tr e16.forward).tr e6).tr e2).tr e2).tr e20) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul sa1 sb1) (shiftMul sb1 sc1) (shiftMul sc1 sf1) (shiftMul sf1 se1))
  have e53 : Edge H r27 e r14 := e51.missing (((((((e30.forward.tr e11).tr e17.forward).tr e12.forward).tr e5.forward).tr e1).tr e1).tr e20) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul sa4 se4) (shiftMul se4 sf4) (shiftMul sf4 sc4) (shiftMul sc4 sb4))
  let r28 := r8 * b⁻¹
  have e54 : Edge H r8 b⁻¹ r28 := Edge.lift H r8 b⁻¹
  have e55 : Edge H r28 f⁻¹ r15 := e54.missing ((e31.back.tr e12).tr e22.back) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sb2) (shiftInv sf2) (shiftInv sa2) (shiftInv sc2))
  let r29 := r8 * c
  have e56 : Edge H r8 c r29 := Edge.lift H r8 c
  have e57 : Edge H r29 e r17 := e56.missing ((e33.forward.tr e6).tr e20) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 sc2 se2 sb2 sf2)
  let r30 := r8 * c⁻¹
  have e58 : Edge H r8 c⁻¹ r30 := Edge.lift H r8 c⁻¹
  let r31 := r8 * f
  have e59 : Edge H r8 f r31 := Edge.lift H r8 f
  have e60 : Edge H r31 b r19 := e59.missing ((e36.forward.tr e5.forward).tr e20) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 sf3 sb3 se3 sc3)
  let r32 := r8 * f⁻¹
  have e61 : Edge H r8 f⁻¹ r32 := Edge.lift H r8 f⁻¹
  let r33 := r8 * e⁻¹
  have e62 : Edge H r8 e⁻¹ r33 := Edge.lift H r8 e⁻¹
  have e63 : Edge H r33 c⁻¹ r15 := e62.missing ((e31.back.tr e16).tr e21.back) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv se3) (shiftInv sc3) (shiftInv sa3) (shiftInv sf3))
  let r34 := r9 * a⁻¹
  have e64 : Edge H r9 a⁻¹ r34 := Edge.lift H r9 a⁻¹
  have e65 : Edge H r34 a⁻¹ r27 := e64.missing ((e51.back.tr e20.back).tr e23) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using h5 (a⁻¹))
  have e66 : Edge H r34 b⁻¹ r16 := e64.missing (((((((e32.back.tr e12).tr e18).tr e11.back).tr e4).tr e2.back).tr e2.back).tr e23) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv sa1) (shiftInv sb1)) (shiftMul (shiftInv sb1) (shiftInv sc1)) (shiftMul (shiftInv sc1) (shiftInv sf1)) (shiftMul (shiftInv sf1) (shiftInv se1)))
  have e67 : Edge H r34 e⁻¹ r18 := e64.missing (((((((e35.back.tr e16).tr e17).tr e7.back).tr e3.back).tr e1.back).tr e1.back).tr e23) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv sa4) (shiftInv se4)) (shiftMul (shiftInv se4) (shiftInv sf4)) (shiftMul (shiftInv sf4) (shiftInv sc4)) (shiftMul (shiftInv sc4) (shiftInv sb4)))
  let r35 := r9 * b
  have e68 : Edge H r9 b r35 := Edge.lift H r9 b
  have e69 : Edge H r35 f r10 := e68.missing ((e26.forward.tr e7).tr e25.forward) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 sb2 sf2 sa2 sc2)
  let r36 := r9 * c
  have e70 : Edge H r9 c r36 := Edge.lift H r9 c
  let r37 := r9 * c⁻¹
  have e71 : Edge H r9 c⁻¹ r37 := Edge.lift H r9 c⁻¹
  have e72 : Edge H r37 e⁻¹ r11 := e71.missing ((e27.back.tr e4).tr e23) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sc2) (shiftInv se2) (shiftInv sb2) (shiftInv sf2))
  let r38 := r9 * f
  have e73 : Edge H r9 f r38 := Edge.lift H r9 f
  let r39 := r9 * f⁻¹
  have e74 : Edge H r9 f⁻¹ r39 := Edge.lift H r9 f⁻¹
  have e75 : Edge H r39 b⁻¹ r13 := e74.missing ((e29.back.tr e3.back).tr e23) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sf3) (shiftInv sb3) (shiftInv se3) (shiftInv sc3))
  let r40 := r9 * e
  have e76 : Edge H r9 e r40 := Edge.lift H r9 e
  let r41 := r10 * a⁻¹
  have e78 : Edge H r10 a⁻¹ r41 := Edge.lift H r10 a⁻¹
  have e79 : Edge H r41 a⁻¹ r15 := e78.missing ((e31.back.tr e19.back).tr e26) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using h5 (a⁻¹))
  let r42 := r10 * b
  have e80 : Edge H r10 b r42 := Edge.lift H r10 b
  have e81 : Edge H r42 e⁻¹ r10 := e80.missing (((((((e26.forward.tr e4).tr e2).tr e5).tr e6).tr e1.back).tr e3).tr e26) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul sb4 (shiftInv se4)) (shiftMul sa4 (shiftInv sf4)) (shiftMul se4 (shiftInv sc4)) (shiftMul sf4 (shiftInv sb4)))
  let r43 := r10 * b⁻¹
  have e82 : Edge H r10 b⁻¹ r43 := Edge.lift H r10 b⁻¹
  let r44 := r10 * c
  have e83 : Edge H r10 c r44 := Edge.lift H r10 c
  let r45 := r10 * f
  have e84 : Edge H r10 f r45 := Edge.lift H r10 f
  let r46 := r10 * e⁻¹
  have e85 : Edge H r10 e⁻¹ r46 := Edge.lift H r10 e⁻¹
  let r47 := r11 * a⁻¹
  have e86 : Edge H r11 a⁻¹ r47 := Edge.lift H r11 a⁻¹
  let r48 := r11 * b
  have e87 : Edge H r11 b r48 := Edge.lift H r11 b
  have e88 : Edge H r48 b r27 := e87.missing ((e52.tr e28.forward).tr e27) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using h5 (b))
  let r49 := r11 * c
  have e89 : Edge H r11 c r49 := Edge.lift H r11 c
  have e90 : Edge H r49 f r46 := e89.missing ((e85.forward.tr e26.forward).tr e27) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 sc1 sf1 se1 sa1)
  let r50 := r11 * c⁻¹
  have e91 : Edge H r11 c⁻¹ r50 := Edge.lift H r11 c⁻¹
  have e92 : Edge H r50 f⁻¹ r19 := e91.missing (((((((e37.tr e27.back).tr e4).tr e2.back).tr e1.back).tr e5).tr e36).tr e37) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv sc3) (shiftInv sf3)) (shiftMul (shiftInv sa3) (shiftInv sb3)) (shiftMul (shiftInv sf3) (shiftInv se3)) (shiftMul (shiftInv sb3) (shiftInv sc3)))
  let r51 := r11 * f
  have e93 : Edge H r11 f r51 := Edge.lift H r11 f
  let r52 := r11 * f⁻¹
  have e94 : Edge H r11 f⁻¹ r52 := Edge.lift H r11 f⁻¹
  have e95 : Edge H r52 f⁻¹ r21 := e94.missing (((((((e46.back.tr e45.back).tr e18).tr e7.back).tr e30).tr e53.back).tr e88.back).tr e87.back) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv sf2) (shiftInv sf2)) (shiftMul (shiftInv sa2) (shiftInv sa2)) (shiftMul (shiftInv sc2) (shiftInv sc2)) (shiftMul (shiftInv se2) (shiftInv se2)))
  let r53 := r11 * e⁻¹
  have e96 : Edge H r11 e⁻¹ r53 := Edge.lift H r11 e⁻¹
  let r54 := r12 * a
  have e97 : Edge H r12 a r54 := Edge.lift H r12 a
  let r55 := r12 * c
  have e98 : Edge H r12 c r55 := Edge.lift H r12 c
  have e99 : Edge H r55 f r33 := e98.missing ((e62.forward.tr e51).tr e52) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 sc1 sf1 se1 sa1)
  let r56 := r12 * c⁻¹
  have e100 : Edge H r12 c⁻¹ r56 := Edge.lift H r12 c⁻¹
  let r57 := r12 * f
  have e102 : Edge H r12 f r57 := Edge.lift H r12 f
  let r58 := r12 * f⁻¹
  have e103 : Edge H r12 f⁻¹ r58 := Edge.lift H r12 f⁻¹
  let r59 := r12 * e
  have e104 : Edge H r12 e r59 := Edge.lift H r12 e
  let r60 := r12 * e⁻¹
  have e105 : Edge H r12 e⁻¹ r60 := Edge.lift H r12 e⁻¹
  have e106 : Edge H r60 a⁻¹ r38 := e105.missing (((((((e73.back.tr e25).tr e7.back).tr e4).tr e1.back).tr e5).tr e19.back).tr e28) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv se4) (shiftInv sa4)) (shiftMul (shiftInv sf4) (shiftInv se4)) (shiftMul (shiftInv sc4) (shiftInv sf4)) (shiftMul (shiftInv sb4) (shiftInv sc4)))
  have e107 : Edge H r60 c⁻¹ r20 := e105.missing ((e38.back.tr e11.back).tr e28) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv se3) (shiftInv sc3) (shiftInv sa3) (shiftInv sf3))
  have e108 : Edge H r23 c⁻¹ r60 := (((e106.tr e73.back).tr e24).tr e43).missing (Edge.same H r60) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sa3) (shiftInv sf3) (shiftInv sb3) (shiftInv se3))
  let r61 := r13 * a⁻¹
  let r62 := r13 * b⁻¹
  have e110 : Edge H r13 b⁻¹ r62 := Edge.lift H r13 b⁻¹
  let r63 := r13 * c
  have e111 : Edge H r13 c r63 := Edge.lift H r13 c
  have e112 : Edge H r63 a r58 := e111.missing ((e103.forward.tr e28.forward).tr e29) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 sc3 sa3 sf3 sb3)
  let r64 := r13 * c⁻¹
  have e113 : Edge H r13 c⁻¹ r64 := Edge.lift H r13 c⁻¹
  let r65 := r13 * f
  have e114 : Edge H r13 f r65 := Edge.lift H r13 f
  have e115 : Edge H r65 c r43 := e114.missing ((e82.forward.tr e26.forward).tr e29) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 sf4 sc4 sb4 sa4)
  let r66 := r13 * f⁻¹
  have e116 : Edge H r13 f⁻¹ r66 := Edge.lift H r13 f⁻¹
  have e117 : Edge H r66 c⁻¹ r17 := e116.missing (((((((e34.tr e29.back).tr e3.back).tr e1.back).tr e2.back).tr e6.back).tr e33).tr e34) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv sf2) (shiftInv sc2)) (shiftMul (shiftInv sa2) (shiftInv se2)) (shiftMul (shiftInv sc2) (shiftInv sb2)) (shiftMul (shiftInv se2) (shiftInv sf2)))
  let r67 := r13 * e
  have e118 : Edge H r13 e r67 := Edge.lift H r13 e
  have e119 : Edge H r67 e r27 := e118.missing ((e53.tr e30.forward).tr e29) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using h5 (e))
  have e120 : Edge H r21 c r64 := ((((((e119.tr e52).tr e28.forward).tr e11).tr e17.forward).tr e45).tr e46).missing (e113.forward.tr e118) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul se2 sb2) (shiftMul sb2 sf2) (shiftMul sf2 sa2) (shiftMul sa2 sc2))
  let r68 := r14 * a
  have e121 : Edge H r14 a r68 := Edge.lift H r14 a
  let r69 := r14 * b
  have e122 : Edge H r14 b r69 := Edge.lift H r14 b
  let r70 := r14 * b⁻¹
  have e123 : Edge H r14 b⁻¹ r70 := Edge.lift H r14 b⁻¹
  have e124 : Edge H r70 a⁻¹ r36 := e123.missing (((((((e70.back.tr e24).tr e11.back).tr e3.back).tr e2.back).tr e6.back).tr e19.back).tr e30) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv sb1) (shiftInv sa1)) (shiftMul (shiftInv sc1) (shiftInv sb1)) (shiftMul (shiftInv sf1) (shiftInv sc1)) (shiftMul (shiftInv se1) (shiftInv sf1)))
  have e125 : Edge H r70 f⁻¹ r20 := e123.missing ((e38.back.tr e7.back).tr e30) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sb2) (shiftInv sf2) (shiftInv sa2) (shiftInv sc2))
  have e126 : Edge H r22 f⁻¹ r70 := (((e124.tr e70.back).tr e25).tr e41).missing (Edge.same H r70) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sa2) (shiftInv sc2) (shiftInv se2) (shiftInv sb2))
  let r71 := r14 * c
  let r72 := r14 * c⁻¹
  have e128 : Edge H r14 c⁻¹ r72 := Edge.lift H r14 c⁻¹
  have e129 : Edge H r72 a⁻¹ r51 := e128.missing ((e93.back.tr e27.back).tr e30) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sc3) (shiftInv sa3) (shiftInv sf3) (shiftInv sb3))
  let r73 := r14 * f
  have e130 : Edge H r14 f r73 := Edge.lift H r14 f
  have e131 : Edge H r73 c r28 := e130.missing ((e54.forward.tr e51).tr e53) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 sf4 sc4 sb4 sa4)
  let r74 := r14 * f⁻¹
  have e132 : Edge H r14 f⁻¹ r74 := Edge.lift H r14 f⁻¹
  have e133 : Edge H r74 c⁻¹ r16 := e132.missing ((e32.back.tr e19.back).tr e30) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sf4) (shiftInv sc4) (shiftInv sb4) (shiftInv sa4))
  let r75 := r15 * b
  have e134 : Edge H r15 b r75 := Edge.lift H r15 b
  let r76 := r15 * b⁻¹
  have e135 : Edge H r15 b⁻¹ r76 := Edge.lift H r15 b⁻¹
  have e136 : Edge H r76 e r15 := e135.missing (((((((e31.back.tr e6).tr e2.back).tr e3).tr e4).tr e1).tr e5).tr e31) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv sb4) se4) (shiftMul (shiftInv sa4) sf4) (shiftMul (shiftInv se4) sc4) (shiftMul (shiftInv sf4) sb4))
  let r77 := r15 * c⁻¹
  have e137 : Edge H r15 c⁻¹ r77 := Edge.lift H r15 c⁻¹
  let r78 := r15 * f⁻¹
  have e138 : Edge H r15 f⁻¹ r78 := Edge.lift H r15 f⁻¹
  let r79 := r15 * e
  have e139 : Edge H r15 e r79 := Edge.lift H r15 e
  let r80 := r16 * a⁻¹
  have e140 : Edge H r16 a⁻¹ r80 := Edge.lift H r16 a⁻¹
  let r81 := r16 * c⁻¹
  have e141 : Edge H r16 c⁻¹ r81 := Edge.lift H r16 c⁻¹
  have e142 : Edge H r81 f⁻¹ r40 := e141.missing ((e76.back.tr e64).tr e66) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sc1) (shiftInv sf1) (shiftInv se1) (shiftInv sa1))
  let r82 := r16 * f
  have e143 : Edge H r16 f r82 := Edge.lift H r16 f
  let r83 := r16 * f⁻¹
  have e144 : Edge H r16 f⁻¹ r83 := Edge.lift H r16 f⁻¹
  let r84 := r16 * e
  have e145 : Edge H r16 e r84 := Edge.lift H r16 e
  have e146 : Edge H r84 a r32 := e145.missing (((((((e61.forward.tr e22).tr e12.forward).tr e6).tr e1).tr e3).tr e19).tr e32) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul se4 sa4) (shiftMul sf4 se4) (shiftMul sc4 sf4) (shiftMul sb4 sc4))
  have e147 : Edge H r84 c r20 := e145.missing ((e39.tr e16.forward).tr e32) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 se3 sc3 sa3 sf3)
  have e148 : Edge H r26 c r84 := (((e146.tr e61.forward).tr e21).tr e49).missing (Edge.same H r84) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 sa3 sf3 sb3 se3)
  have e149 : Edge H r23 c r26 := (((e148.tr e147).tr e107.forward).tr e108.forward).missing (Edge.same H r26) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using h5 (c))
  let r85 := r16 * e⁻¹
  have e150 : Edge H r16 e⁻¹ r85 := Edge.lift H r16 e⁻¹
  let r86 := r17 * a
  have e151 : Edge H r17 a r86 := Edge.lift H r17 a
  let r87 := r17 * b⁻¹
  have e152 : Edge H r17 b⁻¹ r87 := Edge.lift H r17 b⁻¹
  have e153 : Edge H r87 a⁻¹ r67 := e152.missing ((e118.back.tr e116).tr e117) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sb4) (shiftInv sa4) (shiftInv se4) (shiftInv sf4))
  have e154 : Edge H r87 b⁻¹ r34 := e152.missing ((e66.tr e32.back).tr e33) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using h5 (b⁻¹))
  let r88 := r17 * c⁻¹
  have e155 : Edge H r17 c⁻¹ r88 := Edge.lift H r17 c⁻¹
  have e156 : Edge H r88 f⁻¹ r79 := e155.missing ((e139.back.tr e31.back).tr e33) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sc1) (shiftInv sf1) (shiftInv se1) (shiftInv sa1))
  let r89 := r17 * f
  have e157 : Edge H r17 f r89 := Edge.lift H r17 f
  have e158 : Edge H r89 f r24 := e157.missing (((((((e46.tr e40.forward).tr e18.forward).tr e12.forward).tr e35).tr e67.forward).tr e154.forward).tr e152.forward) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul sf2 sf2) (shiftMul sa2 sa2) (shiftMul sc2 sc2) (shiftMul se2 se2))
  let r90 := r17 * f⁻¹
  have e159 : Edge H r17 f⁻¹ r90 := Edge.lift H r17 f⁻¹
  let r91 := r17 * e
  have e160 : Edge H r17 e r91 := Edge.lift H r17 e
  let r92 := r18 * a⁻¹
  have e161 : Edge H r18 a⁻¹ r92 := Edge.lift H r18 a⁻¹
  let r93 := r18 * b
  have e162 : Edge H r18 b r93 := Edge.lift H r18 b
  have e163 : Edge H r93 a r30 := e162.missing (((((((e58.forward.tr e21).tr e16.forward).tr e5.forward).tr e2).tr e4.forward).tr e19).tr e35) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul sb1 sa1) (shiftMul sc1 sb1) (shiftMul sf1 sc1) (shiftMul se1 sf1))
  have e164 : Edge H r93 f r20 := e162.missing ((e39.tr e12.forward).tr e35) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 sb2 sf2 sa2 sc2)
  have e165 : Edge H r25 f r93 := (((e163.tr e58.forward).tr e22).tr e47).missing (Edge.same H r93) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 sa2 sc2 se2 sb2)
  have e166 : Edge H r22 f r25 := (((e165.tr e164).tr e125.forward).tr e126.forward).missing (Edge.same H r25) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using h5 (f))
  let r94 := r18 * b⁻¹
  let r95 := r18 * c
  have e168 : Edge H r18 c r95 := Edge.lift H r18 c
  have e169 : Edge H r95 a r90 := e168.missing ((e159.forward.tr e33.forward).tr e35) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 sc3 sa3 sf3 sb3)
  let r96 := r18 * c⁻¹
  let r97 := r18 * f⁻¹
  have e171 : Edge H r18 f⁻¹ r97 := Edge.lift H r18 f⁻¹
  have e172 : Edge H r97 c⁻¹ r35 := e171.missing ((e68.back.tr e64).tr e67) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sf4) (shiftInv sc4) (shiftInv sb4) (shiftInv sa4))
  let r98 := r19 * a
  let r99 := r19 * b
  let r100 := r19 * c
  have e175 : Edge H r19 c r100 := Edge.lift H r19 c
  let r101 := r19 * c⁻¹
  have e176 : Edge H r19 c⁻¹ r101 := Edge.lift H r19 c⁻¹
  have e177 : Edge H r101 a⁻¹ r82 := e176.missing ((e143.back.tr e32.back).tr e36) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sc3) (shiftInv sa3) (shiftInv sf3) (shiftInv sb3))
  let r102 := r19 * f⁻¹
  have e178 : Edge H r19 f⁻¹ r102 := Edge.lift H r19 f⁻¹
  have e179 : Edge H r102 c⁻¹ r75 := e178.missing ((e134.back.tr e31.back).tr e36) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sf4) (shiftInv sc4) (shiftInv sb4) (shiftInv sa4))
  let r103 := r19 * e⁻¹
  have e180 : Edge H r19 e⁻¹ r103 := Edge.lift H r19 e⁻¹
  have e181 : Edge H r103 a⁻¹ r48 := e180.missing ((e87.back.tr e91).tr e92) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv se1) (shiftInv sa1) (shiftInv sb1) (shiftInv sc1))
  have e182 : Edge H r103 e⁻¹ r34 := e180.missing ((e67.tr e35.back).tr e36) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using h5 (e⁻¹))
  have e183 : Edge H r24 c⁻¹ r100 := ((((((e182.tr e66).tr e32.back).tr e16).tr e17).tr e40).tr e46.back).missing (e175.back.tr e180) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv se2) (shiftInv sb2)) (shiftMul (shiftInv sb2) (shiftInv sf2)) (shiftMul (shiftInv sf2) (shiftInv sa2)) (shiftMul (shiftInv sa2) (shiftInv sc2)))
  let r104 := r20 * b
  have e184 : Edge H r20 b r104 := Edge.lift H r20 b
  have e185 : Edge H r104 f r60 := e184.missing (((((((e105.forward.tr e28.forward).tr e7).tr e25.forward).tr e23.forward).tr e3).tr e11).tr e38) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul sb3 sf3) (shiftMul se3 sb3) (shiftMul sc3 se3) (shiftMul sa3 sc3))
  let r105 := r20 * b⁻¹
  have e186 : Edge H r20 b⁻¹ r105 := Edge.lift H r20 b⁻¹
  have e187 : Edge H r105 f⁻¹ r84 := e186.missing (((((((e145.back.tr e32.back).tr e12).tr e22.back).tr e20.back).tr e5).tr e16).tr e39.back) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv sb3) (shiftInv sf3)) (shiftMul (shiftInv se3) (shiftInv sb3)) (shiftMul (shiftInv sc3) (shiftInv se3)) (shiftMul (shiftInv sa3) (shiftInv sc3)))
  let r106 := r20 * e
  have e188 : Edge H r20 e r106 := Edge.lift H r20 e
  have e189 : Edge H r106 c r70 := e188.missing (((((((e123.forward.tr e30.forward).tr e11).tr e24.forward).tr e23.forward).tr e4.forward).tr e7).tr e38) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul se2 sc2) (shiftMul sb2 se2) (shiftMul sf2 sb2) (shiftMul sa2 sf2))
  have e190 : Edge H r70 a r84 := e189.missing ((e187.forward.tr e186.forward).tr e188) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 sc3 sa3 sf3 sb3)
  have e191 : Edge H r106 1 r105 := (((((e186.forward.tr e125.forward).tr e190).tr e147).tr e188).loop (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 sb2 sf2 sa2 sc2)).sym
  have e192 : Edge H r105 c r70 := e191.left e189
  have e193 : Edge H r105 e⁻¹ r20 := e191.left e188.back
  have e194 : Edge H r82 1 r72 := (((((((((e143.back.tr e32.back).tr e12).tr e39.back).tr e186).tr e193).tr e38.back).tr e11.back).tr e30).tr e128).loop (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv sf4) (shiftInv sb4)) (shiftMul (shiftInv sc4) (shiftInv sa4)) (shiftMul (shiftInv sb4) (shiftInv se4)) (shiftMul (shiftInv sa4) (shiftInv sf4)))
  have e195 : Edge H r72 a r101 := e194.left e177.forward
  have e196 : Edge H r72 f⁻¹ r16 := e194.left e143.back
  have e197 : Edge H r85 a⁻¹ r69 := (e196.tr e150).missing (e122.back.tr e128) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sf1) (shiftInv se1) (shiftInv sa1) (shiftInv sb1))
  have e198 : Edge H r68 1 r16 := (((((e145.tr e187.forward).tr e192).tr e123.forward).tr e121).loop (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 se4 sf4 sc4 sb4)).sym
  have e199 : Edge H r16 a⁻¹ r14 := e198.left e121.back
  have e200 : Edge H r80 1 r14 := e140.join e199
  have e201 : Edge H r14 a r16 := e200.left e140.forward
  have e202 : Edge H r92 1 r12 := ((((((((((e28.forward.tr e3.back).tr e4.forward).tr e30).tr e201).tr e32.back).tr e5.forward).tr e6.back).tr e35).tr e161).loop (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul sb2 (shiftInv sc2)) (shiftMul sf2 (shiftInv se2)) (shiftMul sa2 (shiftInv sb2)) (shiftMul sc2 (shiftInv sf2)))).sym
  have e203 : Edge H r12 a r18 := e202.left e161.forward
  have e204 : Edge H r54 1 r18 := e97.join e203
  have e205 : Edge H r18 a⁻¹ r12 := e204.left e97.back
  have e206 : Edge H r73 1 r55 := (((((((((e130.back.tr e201).tr e32.back).tr e6).tr e2.back).tr e1).tr e5).tr e35).tr e205).tr e98).loop (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv sf3) sa3) (shiftMul (shiftInv sb3) sf3) (shiftMul (shiftInv se3) sb3) (shiftMul (shiftInv sc3) se3))
  have e207 : Edge H r55 c r28 := e206.left e131
  have e208 : Edge H r55 f⁻¹ r14 := e206.left e130.back
  have e209 : Edge H r97 1 r81 := (((((((((e171.forward.tr e205).tr e28.forward).tr e4).tr e2).tr e1.back).tr e3).tr e30).tr e201).tr e141).loop (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul sf3 (shiftInv sa3)) (shiftMul sb3 (shiftInv sf3)) (shiftMul se3 (shiftInv sb3)) (shiftMul sc3 (shiftInv se3)))
  have e210 : Edge H r81 c⁻¹ r35 := e209.left e172
  have e211 : Edge H r81 f r18 := e209.left e171.forward
  have e212 : Edge H r104 e r20 := (((e201.tr e145).tr e147).tr e184).missing ((((e125.forward.tr e123.forward).tr e201).tr e196.forward).tr e128.forward) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul sa2 se2) (shiftMul sc2 sb2) (shiftMul se2 sf2) (shiftMul sb2 sa2))
  have e213 : Edge H r93 c r104 := ((((((((e212.tr e39).tr e12.forward).tr e6).tr e20).tr e21).tr e16.forward).tr e35).tr e162).missing (Edge.same H r104) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul se3 sa3) (shiftMul sc3 sf3) (shiftMul sa3 sb3) (shiftMul sf3 se3))
  have e214 : Edge H r95 1 r58 := ((((((((((e103.forward.tr e28.forward).tr e7).tr e38).tr e184).tr e212).tr e39).tr e16.forward).tr e35).tr e168).loop (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul sf4 sb4) (shiftMul sc4 sa4) (shiftMul sb4 se4) (shiftMul sa4 sf4))).sym
  have e215 : Edge H r58 a r90 := e214.left e169
  have e217 : Edge H r60 a r93 := ((e212.tr e184).tr e185).missing e213 (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 se2 sb2 sf2 sa2)
  let r107 := r21 * b
  let r108 := r21 * b⁻¹
  have e220 : Edge H r21 b⁻¹ r108 := Edge.lift H r21 b⁻¹
  have e222 : Edge H r108 e⁻¹ r84 := e220.missing (((((((e190.back.tr e125).tr e212.back).tr e213.back).tr e165.back).tr e47.back).tr e18).tr e40) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv sb4) (shiftInv se4)) (shiftMul (shiftInv sa4) (shiftInv sf4)) (shiftMul (shiftInv se4) (shiftInv sc4)) (shiftMul (shiftInv sf4) (shiftInv sb4)))
  have e223 : Edge H r26 a⁻¹ r52 := ((e220.tr e222).tr e148.back).missing e95 (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sb3) (shiftInv se3) (shiftInv sc3) (shiftInv sa3))
  have e224 : Edge H r52 a⁻¹ r22 := e223.missing ((e42.tr e205).tr e50.back) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using h5 (a⁻¹))
  have e225 : Edge H r64 a r25 := ((((e223.tr e94.forward).tr e27.back).tr e29).tr e113).missing (((e166.back.tr e41.forward).tr e43).tr e149) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv sa1) sf1) (shiftMul (shiftInv sb1) se1) (shiftMul (shiftInv sc1) sa1) (shiftMul (shiftInv sf1) sb1))
  have e226 : Edge H r89 1 r64 := ((((((((((e225.tr e166.back).tr e224.forward).tr e95).tr e40.forward).tr e11.back).tr e19).tr e16).tr e45).tr e158.back).loop (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using h5 (a*f⁻¹))).sym
  have e227 : Edge H r64 f r24 := e226.left e158
  have e228 : Edge H r64 f⁻¹ r17 := e226.left e157.back
  have e229 : Edge H r23 a r64 := (((e225.tr e48).tr e201).tr e44.forward).missing (Edge.same H r64) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using h5 (a))
  have e230 : Edge H r100 1 r52 := ((((((((((e223.forward.tr e149.back).tr e229).tr e120.back).tr e40.forward).tr e7.back).tr e19).tr e12).tr e45).tr e183).loop (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using h5 (a*c⁻¹))).sym
  have e232 : Edge H r52 c⁻¹ r19 := e230.left e175.back
  have e233 : Edge H r62 1 r2 := ((((((((((e7.tr e43).tr e229).tr e120.back).tr e95.forward).tr e224).tr e41.forward).tr e11.back).tr e29).tr e110).loop (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul sc3 (shiftInv se3)) (shiftMul sa3 (shiftInv sc3)) (shiftMul sf3 (shiftInv sa3)) (shiftMul sb3 (shiftInv sf3)))).sym
  have e234 : Edge H r2 b r13 := e233.left e110.forward
  have e235 : Edge H r13 1 r11 := (e27.join e234).sym
  have e238 : Edge H r11 b r39 := e235.left e75.forward
  have e239 : Edge H r11 c r63 := e235.left e111
  have e241 : Edge H r11 f r65 := e235.left e114
  have e242 : Edge H r11 f⁻¹ r66 := e235.left e116
  have e243 : Edge H r11 e r67 := e235.left e118
  have e244 : Edge H r11 e⁻¹ r2 := e235.left e29.back
  have e245 : Edge H r53 1 r2 := e96.join e244
  have e246 : Edge H r2 e r11 := e245.left e96.forward
  have e247 : Edge H r67 1 r37 := (e72.forward.join e243).sym
  have e248 : Edge H r37 a r87 := e247.left e153.forward
  have e249 : Edge H r37 e r27 := e247.left e119
  have e250 : Edge H r66 1 r52 := (e94.join e242).sym
  have e251 : Edge H r52 c⁻¹ r17 := e250.left e117
  have e252 : Edge H r19 1 r17 := e232.join e251
  have e254 : Edge H r17 a⁻¹ r11 := e252.left e37
  have e256 : Edge H r17 b⁻¹ r31 := e252.left e60.back
  have e258 : Edge H r17 c⁻¹ r101 := e252.left e176
  have e259 : Edge H r17 f r50 := e252.left e92.forward
  have e260 : Edge H r17 f⁻¹ r102 := e252.left e178
  have e261 : Edge H r17 e r3 := e252.left e36.forward
  have e262 : Edge H r17 e⁻¹ r103 := e252.left e180
  have e263 : Edge H r103 1 r29 := (e57.back.join e262).sym
  have e264 : Edge H r29 a⁻¹ r48 := e263.left e181
  have e265 : Edge H r29 e⁻¹ r34 := e263.left e182
  have e266 : Edge H r91 1 r3 := e160.join e261
  have e267 : Edge H r3 e⁻¹ r17 := e266.left e160.back
  have e268 : Edge H r102 1 r90 := (e159.join e260).sym
  have e269 : Edge H r90 c⁻¹ r75 := e268.left e179
  have e270 : Edge H r64 1 r50 := e228.forward.join e259
  have e271 : Edge H r50 a r25 := e270.left e225
  have e272 : Edge H r50 a⁻¹ r23 := e270.left e229.back
  have e273 : Edge H r50 c⁻¹ r21 := e270.left e120.back
  have e274 : Edge H r50 f r24 := e270.left e227
  have e275 : Edge H r50 f⁻¹ r17 := e270.left e228
  have e276 : Edge H r101 1 r88 := (e155.join e258).sym
  have e277 : Edge H r88 a⁻¹ r72 := e276.left e195.back
  have e278 : Edge H r87 1 r31 := e152.join e256
  have e279 : Edge H r31 a⁻¹ r37 := e278.left e248.back
  have e280 : Edge H r31 b r17 := e278.left e152.forward
  have e281 : Edge H r31 b⁻¹ r34 := e278.left e154
  have e284 : Edge H r65 1 r51 := (e93.join e241).sym
  have e285 : Edge H r51 c r43 := e284.left e115
  have e286 : Edge H r63 1 r49 := (e89.join e239).sym
  have e287 : Edge H r49 a r58 := e286.left e112
  have e288 : Edge H r48 1 r39 := e87.join e238
  have e289 : Edge H r39 a r29 := e288.left e264.forward
  have e290 : Edge H r39 b r27 := e288.left e88
  have e291 : Edge H r39 b⁻¹ r11 := e288.left e87.back
  have e294 : Edge H r27 c⁻¹ r104 := (((e291.tr e27.back).tr e30).tr e53.back).missing ((((e213.back.tr e217.back).tr e106).tr e73.back).tr e74) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv sb3) (shiftInv sb3)) (shiftMul (shiftInv se3) (shiftInv se3)) (shiftMul (shiftInv sc3) (shiftInv sc3)) (shiftMul (shiftInv sa3) (shiftInv sa3)))
  have e295 : Edge H r23 f⁻¹ r27 := (((e294.tr e184.back).tr e38.back).tr e43).missing (Edge.same H r27) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftInv sc4) (shiftInv sb4) (shiftInv sa4) (shiftInv se4))
  have e296 : Edge H r104 f⁻¹ r34 := ((e294.tr e184.back).tr e212.back).missing (((((e66.tr e201.back).tr e132).tr e133).tr e201.back).tr e53.back) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv sc2) (shiftInv sb2)) (shiftMul (shiftInv se2) (shiftInv sf2)) (shiftMul (shiftInv sb2) (shiftInv sa2)) (shiftMul (shiftInv sf2) (shiftInv sc2)))
  have e297 : Edge H r22 e⁻¹ r79 := (((e294.tr e213.back).tr e165.back).tr e166.back).missing ((((e139.back.tr e31.back).tr e19.back).tr e28).tr e52.back) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv sc1) (shiftInv sc1)) (shiftMul (shiftInv sf1) (shiftInv sf1)) (shiftMul (shiftInv se1) (shiftInv se1)) (shiftMul (shiftInv sa1) (shiftInv sa1)))
  have e298 : Edge H r105 f r27 := ((e294.tr e212).tr e186).missing (((((e51.back.tr e56).tr e265).tr e281.forward).tr e59.back).tr e51) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv sc4) se4) (shiftMul (shiftInv sb4) sf4) (shiftMul (shiftInv sa4) sc4) (shiftMul (shiftInv se4) sb4))
  have e299 : Edge H r38 1 r8 := ((((((((((e21.tr e17).tr e25.forward).tr e24).tr e18.forward).tr e22.back).tr e51).tr e294).tr e185).tr e106).loop (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul sb3 (shiftInv sf3)) (shiftMul se3 (shiftInv sb3)) (shiftMul sc3 (shiftInv se3)) (shiftMul sa3 (shiftInv sc3)))).sym
  have e303 : Edge H r8 f⁻¹ r9 := e299.left e73.back
  have e304 : Edge H r32 1 r9 := e61.join e303
  have e305 : Edge H r9 a⁻¹ r84 := e304.left e146.back
  have e306 : Edge H r9 f r8 := e304.left e61.forward
  have e307 : Edge H r84 1 r34 := (e64.join e305).sym
  have e309 : Edge H r34 c r20 := e307.left e147
  have e310 : Edge H r34 c⁻¹ r26 := e307.left e148.back
  have e312 : Edge H r34 e r108 := e307.left e222.forward
  have e313 : Edge H r34 e⁻¹ r16 := e307.left e145.back
  have e314 : Edge H r18 1 r16 := e67.join e313
  have e322 : Edge H r16 f⁻¹ r81 := e314.left e211.back
  have e323 : Edge H r16 e r34 := e314.left e67.forward
  have e324 : Edge H r16 e⁻¹ r3 := e314.left e35.back
  have e325 : Edge H r85 1 r3 := e150.join e324
  have e326 : Edge H r3 a⁻¹ r69 := e325.left e197
  have e327 : Edge H r3 e r16 := e325.left e150.forward
  have e328 : Edge H r69 1 r2 := (e19.back.join e326).sym
  have e329 : Edge H r2 b⁻¹ r14 := e328.left e122.back
  have e330 : Edge H r14 1 r12 := (e28.join e329).sym
  have e331 : Edge H r12 a r16 := e330.left e201
  have e335 : Edge H r12 c⁻¹ r72 := e330.left e128
  have e336 : Edge H r12 f r55 := e330.left e208.forward
  have e337 : Edge H r12 f⁻¹ r74 := e330.left e132
  have e338 : Edge H r12 e r2 := e330.left e30.forward
  have e339 : Edge H r12 e⁻¹ r27 := e330.left e53.back
  have e340 : Edge H r60 1 r27 := e105.join e339
  have e342 : Edge H r27 c r23 := e340.left e108.forward
  have e344 : Edge H r27 f⁻¹ r104 := e340.left e185.back
  have e345 : Edge H r27 e r12 := e340.left e105.forward
  have e346 : Edge H r105 1 r104 := e298.back.join e344
  have e348 : Edge H r104 c r70 := e346.left e192
  have e349 : Edge H r104 f r27 := e346.left e298
  have e350 : Edge H r104 e⁻¹ r20 := e346.left e193
  have e351 : Edge H r70 1 r27 := (e294.forward.join e348).sym
  have e353 : Edge H r27 f r22 := e351.left e126.forward
  have e354 : Edge H r27 f⁻¹ r20 := e351.left e125
  have e355 : Edge H r104 1 r20 := e349.back.join e354
  have e357 : Edge H r20 b⁻¹ r20 := e355.left e184.back
  have e358 : Edge H r20 c r27 := e355.left e294.forward
  have e360 : Edge H r20 f r27 := e355.left e349
  have e361 : Edge H r20 f⁻¹ r34 := e355.left e296
  have e363 : Edge H r20 e⁻¹ r20 := e355.left e350
  have e364 : Edge H r93 1 r34 := e164.back.join e361
  have e365 : Edge H r34 a r30 := e364.left e163
  have e366 : Edge H r34 f r20 := e364.left e164
  have e367 : Edge H r34 f⁻¹ r25 := e364.left e165.back
  have e368 : Edge H r30 1 r9 := (e64.forward.join e365).sym
  have e369 : Edge H r9 c r8 := e368.left e58.forward
  have e370 : Edge H r36 1 r8 := e70.join e369
  have e371 : Edge H r8 c⁻¹ r9 := e370.left e70.back
  have e372 : Edge H r23 1 r22 := e295.forward.join e353
  have e373 : Edge H r22 a r50 := e372.left e272.forward
  have e374 : Edge H r22 a⁻¹ r16 := e372.left e44
  have e375 : Edge H r22 c r26 := e372.left e149
  have e376 : Edge H r22 c⁻¹ r27 := e372.left e342.back
  have e377 : Edge H r22 f⁻¹ r27 := e372.left e295
  have e378 : Edge H r22 e r4 := e372.left e43.forward
  have e379 : Edge H r52 1 r50 := e224.forward.join e373
  have e380 : Edge H r50 a r26 := e379.left e223.forward
  have e381 : Edge H r50 a⁻¹ r22 := e379.left e224
  have e385 : Edge H r50 f⁻¹ r21 := e379.left e95
  have e386 : Edge H r21 1 r17 := (e275.join e385).sym
  have e387 : Edge H r17 a r4 := e386.left e40.forward
  have e388 : Edge H r17 a⁻¹ r24 := e386.left e46.back
  have e390 : Edge H r17 b⁻¹ r108 := e386.left e220
  have e391 : Edge H r17 c r50 := e386.left e273.forward
  have e392 : Edge H r108 1 r31 := (e280.back.join e390).sym
  have e394 : Edge H r24 1 r11 := (e254.join e388).sym
  have e395 : Edge H r11 a⁻¹ r6 := e394.left e45.back
  have e396 : Edge H r11 f⁻¹ r50 := e394.left e274.back
  have e397 : Edge H r47 1 r6 := e86.join e395
  have e398 : Edge H r6 a r11 := e397.left e86.forward
  have e399 : Edge H r86 1 r4 := e151.join e387
  have e400 : Edge H r4 a⁻¹ r17 := e399.left e151.back
  have e401 : Edge H r26 1 r25 := (e271.join e380).sym
  have e402 : Edge H r25 a r12 := e401.left e50
  have e403 : Edge H r25 c r34 := e401.left e310.forward
  have e404 : Edge H r25 c⁻¹ r22 := e401.left e375.back
  have e405 : Edge H r25 e⁻¹ r6 := e401.left e49.back
  have e406 : Edge H r59 1 r2 := e104.join e338
  have e408 : Edge H r2 e⁻¹ r12 := e406.left e104.back
  have e410 : Edge H r74 1 r58 := (e103.join e337).sym
  have e411 : Edge H r58 c⁻¹ r16 := e410.left e133
  have e412 : Edge H r57 1 r55 := e102.join e336
  have e413 : Edge H r55 f⁻¹ r12 := e412.left e102.back
  have e414 : Edge H r72 1 r56 := (e100.join e335).sym
  have e415 : Edge H r56 a r88 := e414.left e277.forward
  have e416 : Edge H r56 a⁻¹ r51 := e414.left e129
  have e417 : Edge H r56 f⁻¹ r16 := e414.left e196
  have e419 : Edge H r83 1 r81 := e144.join e322
  have e420 : Edge H r81 f r16 := e419.left e144.forward
  have e422 : Edge H r29 1 r108 := e265.forward.join e312
  have e423 : Edge H r29 1 r31 := e422.right e392
  have e424 : Edge H r31 1 r29 := (e423).sym
  have e425 : Edge H r29 a⁻¹ r37 := e424.left e279
  have e426 : Edge H r29 b r17 := e424.left e280
  have e427 : Edge H r29 b⁻¹ r34 := e424.left e281
  have e428 : Edge H r29 f⁻¹ r8 := e424.left e59.back
  have e429 : Edge H r39 1 r37 := e289.back.join e425
  have e430 : Edge H r37 a r29 := e429.left e289
  have e431 : Edge H r37 b r27 := e429.left e290
  have e432 : Edge H r37 b⁻¹ r11 := e429.left e291
  have e433 : Edge H r37 f r9 := e429.left e74.forward
  have e434 : Edge H r79 b r22 := (((((e433.tr e371.forward).tr e22).tr e16.forward).tr e31).tr e139).missing ((e381.forward.tr e91.forward).tr e432.forward) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul sf1 sc1) (shiftMul se1 sf1) (shiftMul sa1 se1) (shiftMul sb1 sa1))
  have e435 : Edge H r88 c⁻¹ r79 := ((((((((e434.tr e374).tr e323).tr e367).tr e403).tr e66).tr e374.forward).tr e297).tr e156.forward).missing (Edge.same H r79) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul sb3 (shiftInv sa3)) (shiftMul se3 (shiftInv sf3)) (shiftMul sc3 (shiftInv sb3)) (shiftMul sa3 (shiftInv se3)))
  have e436 : Edge H r58 1 r56 := (((((((((e103.forward.tr e52.back).tr e345).tr e100).tr e415).tr e156).tr e434).tr e297).tr e435.forward).tr e415.back).loop (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul sf1 (shiftInv sb1)) (shiftMul se1 (shiftInv sc1)) (shiftMul sa1 (shiftInv sf1)) (shiftMul sb1 (shiftInv se1)))
  have e437 : Edge H r56 a r90 := e436.left e215
  have e438 : Edge H r56 a⁻¹ r49 := e436.left e287.back
  have e439 : Edge H r56 c⁻¹ r16 := e436.left e411
  have e440 : Edge H r56 f r12 := e436.left e103.forward
  have e441 : Edge H r51 1 r49 := e416.join e438
  have e442 : Edge H r49 a r56 := e441.left e416.forward
  have e443 : Edge H r49 c r43 := e441.left e285
  have e444 : Edge H r49 f⁻¹ r11 := e441.left e93.back
  have e445 : Edge H r90 1 r88 := (e415.join e437).sym
  have e446 : Edge H r88 c⁻¹ r75 := e445.left e269
  have e447 : Edge H r88 f r17 := e445.left e159.forward
  have e448 : Edge H r79 1 r75 := e435.join e446
  have e449 : Edge H r75 b r22 := e448.left e434
  have e450 : Edge H r75 c r88 := e448.left e435.forward
  have e451 : Edge H r75 f r88 := e448.left e156.forward
  have e452 : Edge H r75 e r22 := e448.left e297.forward
  have e453 : Edge H r75 e⁻¹ r15 := e448.left e139.back
  have e454 : Edge H r33 b⁻¹ r88 := (((((((e453.tr e31.back).tr e12).tr e17).tr e400).tr e426.back).tr e428).tr e62).missing e450.back (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv se3) (shiftInv sa3)) (shiftMul (shiftInv sc3) (shiftInv sf3)) (shiftMul (shiftInv sa3) (shiftInv sb3)) (shiftMul (shiftInv sf3) (shiftInv se3)))
  have e455 : Edge H r76 1 r9 := ((((((((((e24.tr e11.back).tr e4).tr e23).tr e64).tr e403.back).tr e404).tr e452.back).tr e453).tr e135).loop (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul (shiftInv sb2) (shiftInv sf2)) (shiftMul (shiftInv sf2) (shiftInv sa2)) (shiftMul (shiftInv sa2) (shiftInv sc2)) (shiftMul (shiftInv sc2) (shiftInv se2)))).sym
  have e457 : Edge H r9 e r15 := e455.left e136
  have e458 : Edge H r40 1 r15 := e76.join e457
  have e460 : Edge H r15 f r81 := e458.left e142.forward
  have e461 : Edge H r15 e⁻¹ r9 := e458.left e76.back
  have e462 : Edge H r81 1 r28 := (e55.forward.join e460).sym
  have e463 : Edge H r28 c r16 := e462.left e141.forward
  have e464 : Edge H r28 c⁻¹ r35 := e462.left e210
  have e465 : Edge H r28 f r16 := e462.left e420
  have e466 : Edge H r55 1 r35 := e207.back.join e464
  have e468 : Edge H r35 c⁻¹ r12 := e466.left e98.back
  have e469 : Edge H r35 f r33 := e466.left e99
  have e470 : Edge H r35 f⁻¹ r12 := e466.left e413
  have e471 : Edge H r33 1 r10 := (e69.join e469).sym
  have e472 : Edge H r10 b⁻¹ r88 := e471.left e454
  have e473 : Edge H r10 c⁻¹ r15 := e471.left e63
  have e474 : Edge H r10 e r8 := e471.left e62.forward
  have e475 : Edge H r42 1 r8 := e81.forward.join e474
  have e476 : Edge H r8 b⁻¹ r10 := e475.left e80.back
  have e477 : Edge H r8 e⁻¹ r10 := e475.left e81
  have e478 : Edge H r28 1 r10 := e54.join e476
  have e479 : Edge H r10 b r8 := e478.left e54.forward
  have e480 : Edge H r10 c r16 := e478.left e463
  have e482 : Edge H r10 f r16 := e478.left e465
  have e483 : Edge H r10 f⁻¹ r15 := e478.left e55
  have e484 : Edge H r35 1 r15 := e69.back.join e483
  have e485 : Edge H r15 b⁻¹ r9 := e484.left e68.back
  have e486 : Edge H r15 c⁻¹ r12 := e484.left e468
  have e487 : Edge H r15 f r10 := e484.left e69
  have e488 : Edge H r15 f⁻¹ r12 := e484.left e470
  have e489 : Edge H r78 1 r12 := e138.join e488
  have e490 : Edge H r12 f r15 := e489.left e138.forward
  have e491 : Edge H r77 1 r12 := e137.join e486
  have e492 : Edge H r12 c r15 := e491.left e137.forward
  have e493 : Edge H r45 1 r16 := e84.join e482
  have e494 : Edge H r16 f⁻¹ r10 := e493.left e84.back
  have e495 : Edge H r44 1 r16 := e83.join e480
  have e496 : Edge H r16 c⁻¹ r10 := e495.left e83.back
  have e497 : Edge H r88 1 r43 := (e82.join e472).sym
  have e498 : Edge H r43 a⁻¹ r56 := e497.left e415.back
  have e499 : Edge H r43 c r17 := e497.left e155.forward
  have e500 : Edge H r43 c⁻¹ r75 := e497.left e450.back
  have e501 : Edge H r43 f r17 := e497.left e447
  have e502 : Edge H r43 f⁻¹ r75 := e497.left e451.back
  have e503 : Edge H r75 1 r49 := (e443.back.join e500).sym
  have e504 : Edge H r49 b r22 := e503.left e449
  have e505 : Edge H r49 b⁻¹ r15 := e503.left e134.back
  have e506 : Edge H r49 f r43 := e503.left e502.forward
  have e507 : Edge H r49 e r22 := e503.left e452
  have e508 : Edge H r49 e⁻¹ r15 := e503.left e453
  have e509 : Edge H r46 1 r43 := e90.join e506
  have e510 : Edge H r43 f⁻¹ r49 := e509.left e90.back
  have e511 : Edge H r43 e r10 := e509.left e85.forward
  have e512 : Edge H r25 e r43 := ((((((((e511.tr e26.forward).tr e19).tr e32).tr e66.forward).tr e309).tr e358).tr e377.forward).tr e166).missing (Edge.same H r43) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul se1 sa1) (shiftMul sa1 sb1) (shiftMul sb1 sc1) (shiftMul sc1 sf1))
  have e513 : Edge H r56 e r56 := (((((((e511.tr e26.forward).tr e246).tr e254.forward).tr e267.forward).tr e31).tr e508.forward).tr e442).missing e498.forward (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using h5 (e*a))
  have e514 : Edge H r25 b r43 := ((((((((e511.tr e26.forward).tr e11).tr e25.forward).tr e371.forward).tr e428.forward).tr e426).tr e391).tr e271).missing (Edge.same H r43) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul se4 sa4) (shiftMul sf4 se4) (shiftMul sc4 sf4) (shiftMul sb4 sc4))
  have e515 : Edge H r29 a r49 := ((e511.tr e479).tr e428.forward).missing e443 (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 se2 sb2 sf2 sa2)
  have e516 : Edge H r43 a r37 := (((e511.tr e496.forward).tr e439.forward).tr e498.forward).missing ((((e433.tr e306).tr e21).tr e47).tr e512) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul se3 sc3) (shiftMul sc3 sa3) (shiftMul sa3 sf3) (shiftMul sf3 sb3))
  have e517 : Edge H r56 b r56 := ((e511.tr e496.forward).tr e417.forward).missing (((((e100.forward.tr e331).tr e66.forward).tr e265.forward).tr e515).tr e510.forward) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul se4 sc4) (shiftMul sf4 sb4) (shiftMul sc4 sa4) (shiftMul sb4 se4))
  have e518 : Edge H r29 c r41 := ((e511.tr e477.forward).tr e56).missing (((((e78.forward.tr e26.forward).tr e11).tr e17.forward).tr e47).tr e514) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul se3 se3) (shiftMul sc3 sc3) (shiftMul sa3 sa3) (shiftMul sf3 sf3))
  have e519 : Edge H r41 f⁻¹ r29 := ((((e518.tr e79).tr e505.forward).tr e508).tr e79.forward).missing (((e57.tr e499.back).tr e501).tr e426.back) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul sc4 (shiftInv sa4)) (shiftMul sb4 (shiftInv se4)) (shiftMul sa4 (shiftInv sf4)) (shiftMul se4 (shiftInv sc4)))
  have e520 : Edge H r41 c r37 := (((e518.tr e79).tr e473.forward).tr e78).missing ((((e516.back.tr e499).tr e254).tr e89).tr e515.back) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using h5 (c*a⁻¹))
  have e521 : Edge H r41 f r37 := (((((e518.tr e519).tr e57).tr e254).tr e432.forward).tr e520.back).missing ((e72.tr e254.forward).tr e426.back) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul sc2 (shiftInv sf2)) (shiftMul se2 (shiftInv sa2)) (shiftMul sb2 (shiftInv sc2)) (shiftMul sf2 (shiftInv se2)))
  have e522 : Edge H r41 b r41 := e518.missing ((e78.forward.tr e477.forward).tr e428.forward) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 sc4 sb4 sa4 se4)
  have e523 : Edge H r41 e r41 := (e518.tr e522).missing ((((((e521.tr e431).tr e65.forward).tr e366).tr e358).tr e65.forward).tr e265.forward) (by simpa only [one_mul, mul_one, mul_assoc] using norm h5 (shiftMul sc2 sb2) (shiftMul se2 sf2) (shiftMul sb2 sa2) (shiftMul sf2 sc2))
  have e524 : Edge H r50 b r50 := ((((((e516.tr e431).tr e65.forward).tr e427.forward).tr e515).tr e504).tr e381.forward).missing (e271.tr e514) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using h5 (a*b))
  have e525 : Edge H r50 e r50 := ((((((e516.tr e249).tr e65.forward).tr e265.forward).tr e515).tr e507).tr e381.forward).missing (e271.tr e512) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using h5 (a*e))
  let r : Fin 25 → G := ![r1,r2,r3,r4,r6,r8,r9,r10,r11,r12,r15,r16,r17,r20,r22,r25,r27,r29,r34,r37,r41,r43,r49,r50,r56]
  refine bound (H := H) h5 r rfl ?_
  intro i
  fin_cases i
  · exact ⟨5,0,1,1,0,e20,e1,e3,e4.forward,e2⟩
  · exact ⟨2,8,3,3,8,e19,e27,e7,e11,e246⟩
  · exact ⟨10,11,0,0,11,e31,e32,e5.forward,e6,e327⟩
  · exact ⟨13,6,4,4,6,e38,e24.forward,e18.forward,e17.forward,e25.forward⟩
  · exact ⟨8,15,2,2,15,e398,e47,e12.forward,e16.forward,e405.forward⟩
  · exact ⟨16,4,17,17,4,e51,e21,e56,e428.forward,e22⟩
  · exact ⟨0,10,5,5,10,e23.forward,e485.forward,e371.forward,e306,e461.forward⟩
  · exact ⟨1,5,11,11,5,e26.forward,e479,e496.forward,e494.forward,e477.forward⟩
  · exact ⟨12,19,22,22,19,e254.forward,e432.forward,e89,e444.forward,e72.forward⟩
  · exact ⟨11,1,10,10,1,e331,e28.forward,e492,e490,e408.forward⟩
  · exact ⟨20,22,7,7,22,e79.forward,e505.forward,e473.forward,e487,e508.forward⟩
  · exact ⟨14,18,24,24,18,e374.forward,e66.forward,e439.forward,e417.forward,e323⟩
  · exact ⟨3,2,23,23,2,e400.forward,e33.forward,e391,e275.forward,e267.forward⟩
  · exact ⟨4,13,16,16,13,e39,e357.forward,e358,e360,e363.forward⟩
  · exact ⟨23,3,15,15,3,e381.forward,e41.forward,e404.forward,e166,e378⟩
  · exact ⟨9,21,18,18,21,e402,e514,e403,e367.forward,e512⟩
  · exact ⟨18,9,14,14,9,e65.forward,e52,e376.forward,e377.forward,e345⟩
  · exact ⟨22,12,20,20,12,e515,e426,e518,e519.forward,e57⟩
  · exact ⟨6,17,13,13,17,e64.forward,e427.forward,e309,e366,e265.forward⟩
  · exact ⟨17,16,6,6,16,e430,e431,e71.forward,e433,e249⟩
  · exact ⟨7,20,19,19,20,e78.forward,e522,e520,e521,e523⟩
  · exact ⟨19,7,12,12,7,e516,e82.forward,e499,e501,e511⟩
  · exact ⟨24,14,21,21,14,e442,e504,e443,e510.forward,e507⟩
  · exact ⟨15,23,8,8,23,e271,e524,e91.forward,e396.forward,e525⟩
  · exact ⟨21,24,9,9,24,e498.forward,e517,e100.forward,e440,e513⟩

end Burnside.NormTable

end Burnside5
