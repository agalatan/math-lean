-- Burnside5/Core/OldCorner.lean
import Burnside5.Core.SquareIndex

namespace Burnside5

/-! A six-generator subgroup contains the missing corner. Every edge
is a membership proof using a fifth power or one of the six generators. -/
namespace Burnside.Old
open Square.Certificate
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem corner {G : Type*} [Group G] {x y : G}
    (five : Five G) (H : Subgroup G)
    (h0 : cm x y ∈ H) (h1 : cj (cm x y) x ∈ H)
    (h2 : cj (cm x y) x⁻¹ ∈ H) (h3 : cj (cm x y) y ∈ H)
    (h4 : cj (cm x y) y⁻¹ ∈ H) (h5 : cj (cm x y) (x*y) ∈ H) :
    cj (cm x y) (x⁻¹*y) ∈ H := by
  let r1 := (1:G)
  have s0 : x⁻¹*y⁻¹*x*y ∈ H := by
    rw [show x⁻¹*y⁻¹*x*y = cm x y by unfold cm cj; group]
    exact h0
  let r2 := r1 * x⁻¹
  have e1 : Edge H r1 x⁻¹ r2 := Edge.lift H r1 x⁻¹
  let r3 := r2 * y⁻¹
  have e2 : Edge H r2 y⁻¹ r3 := Edge.lift H r2 y⁻¹
  let r4 := r3 * x
  have e3 : Edge H r3 x r4 := Edge.lift H r3 x
  have e4 : Edge H r4 y r1 := ((e1.tr e2).tr e3).seed s0
  have s1 : x⁻¹*x⁻¹*y⁻¹*x*y*x ∈ H := by
    rw [show x⁻¹*x⁻¹*y⁻¹*x*y*x = cj (cm x y) (x) by unfold cm cj; group]
    exact h1
  let r5 := r2 * x⁻¹
  have e5 : Edge H r2 x⁻¹ r5 := Edge.lift H r2 x⁻¹
  let r6 := r5 * y⁻¹
  have e6 : Edge H r5 y⁻¹ r6 := Edge.lift H r5 y⁻¹
  let r7 := r6 * x
  have e7 : Edge H r6 x r7 := Edge.lift H r6 x
  let r8 := r7 * y
  have e8 : Edge H r7 y r8 := Edge.lift H r7 y
  have e9 : Edge H r8 x r1 := ((((e1.tr e5).tr e6).tr e7).tr e8).seed s1
  have e10 : Edge H r8 1 r2 := (e1.join e9.back).sym
  have e11 : Edge H r2 y⁻¹ r7 := e10.left e8.back
  have e12 : Edge H r7 1 r3 := (e2.join e11).sym
  have e13 : Edge H r3 x⁻¹ r6 := e12.left e7.back
  have s2 : y⁻¹*x*y*x⁻¹ ∈ H := by
    rw [show y⁻¹*x*y*x⁻¹ = cj (cm x y) (x⁻¹) by unfold cm cj; group]
    exact h2
  let r9 := r4 * x
  have e14 : Edge H r4 x r9 := Edge.lift H r4 x
  let r10 := r9 * y
  have e15 : Edge H r9 y r10 := Edge.lift H r9 y
  have e16 : Edge H r10 x⁻¹ r1 := ((e4.back.tr e14).tr e15).seed s2
  have s3 : y⁻¹*x⁻¹*y⁻¹*x*y*y ∈ H := by
    rw [show y⁻¹*x⁻¹*y⁻¹*x*y*y = cj (cm x y) (y) by unfold cm cj; group]
    exact h3
  let r11 := r3 * y⁻¹
  have e17 : Edge H r3 y⁻¹ r11 := Edge.lift H r3 y⁻¹
  let r12 := r11 * x
  have e18 : Edge H r11 x r12 := Edge.lift H r11 x
  let r13 := r12 * y
  have e19 : Edge H r12 y r13 := Edge.lift H r12 y
  have e20 : Edge H r13 y r1 := ((((e4.back.tr e3.back).tr e17).tr e18).tr e19).seed s3
  have e21 : Edge H r13 1 r4 := (e4.back.join e20.back).sym
  have e22 : Edge H r4 y⁻¹ r12 := e21.left e19.back
  have s4 : y*x⁻¹*y⁻¹*x ∈ H := by
    rw [show y*x⁻¹*y⁻¹*x = cj (cm x y) (y⁻¹) by unfold cm cj; group]
    exact h4
  let r14 := r1 * y
  have e23 : Edge H r1 y r14 := Edge.lift H r1 y
  let r15 := r14 * x⁻¹
  have e24 : Edge H r14 x⁻¹ r15 := Edge.lift H r14 x⁻¹
  let r16 := r15 * y⁻¹
  have e25 : Edge H r15 y⁻¹ r16 := Edge.lift H r15 y⁻¹
  have e26 : Edge H r16 x r1 := ((e23.tr e24).tr e25).seed s4
  have e27 : Edge H r16 1 r2 := (e1.join e26.back).sym
  have e28 : Edge H r2 y r15 := e27.left e25.forward
  have s5 : y⁻¹*x⁻¹*x⁻¹*y⁻¹*x*y*x*y ∈ H := by
    rw [show y⁻¹*x⁻¹*x⁻¹*y⁻¹*x*y*x*y = cj (cm x y) (x*y) by unfold cm cj; group]
    exact h5
  let r17 := r6 * y⁻¹
  have e29 : Edge H r6 y⁻¹ r17 := Edge.lift H r6 y⁻¹
  let r18 := r17 * x
  have e30 : Edge H r17 x r18 := Edge.lift H r17 x
  let r19 := r18 * y
  have e31 : Edge H r18 y r19 := Edge.lift H r18 y
  let r20 := r19 * x
  have e32 : Edge H r19 x r20 := Edge.lift H r19 x
  have e33 : Edge H r20 y r1 := ((((((e4.back.tr e3.back).tr e13).tr e29).tr e30).tr e31).tr e32).seed s5
  have e34 : Edge H r20 1 r4 := (e4.back.join e33.back).sym
  have e35 : Edge H r4 x⁻¹ r19 := e34.left e32.back
  have e36 : Edge H r19 1 r3 := (e3.back.join e35).sym
  have e37 : Edge H r3 y⁻¹ r18 := e36.left e31.back
  have e38 : Edge H r18 1 r11 := (e17.join e37).sym
  have e39 : Edge H r11 x⁻¹ r17 := e38.left e30.back
  let r21 := r5 * x⁻¹
  have e40 : Edge H r5 x⁻¹ r21 := Edge.lift H r5 x⁻¹
  have e41 : Edge H r21 x⁻¹ r10 := e40.missing ((e16.tr e1).tr e5) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x⁻¹))
  let r22 := r5 * y
  have e42 : Edge H r5 y r22 := Edge.lift H r5 y
  let r23 := r6 * x⁻¹
  have e43 : Edge H r6 x⁻¹ r23 := Edge.lift H r6 x⁻¹
  have e44 : Edge H r23 x⁻¹ r9 := e43.missing ((e14.back.tr e3.back).tr e13) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x⁻¹))
  let r24 := r9 * y⁻¹
  have e45 : Edge H r9 y⁻¹ r24 := Edge.lift H r9 y⁻¹
  let r25 := r10 * y
  have e46 : Edge H r10 y r25 := Edge.lift H r10 y
  let r26 := r11 * y⁻¹
  have e47 : Edge H r11 y⁻¹ r26 := Edge.lift H r11 y⁻¹
  have e48 : Edge H r26 y⁻¹ r15 := e47.missing ((e28.back.tr e2).tr e17) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y⁻¹))
  let r27 := r12 * x
  have e49 : Edge H r12 x r27 := Edge.lift H r12 x
  let r28 := r12 * y⁻¹
  have e50 : Edge H r12 y⁻¹ r28 := Edge.lift H r12 y⁻¹
  have e51 : Edge H r28 y⁻¹ r14 := e50.missing ((e23.back.tr e4.back).tr e22) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y⁻¹))
  let r29 := r14 * x
  have e52 : Edge H r14 x r29 := Edge.lift H r14 x
  let r30 := r15 * x⁻¹
  have e53 : Edge H r15 x⁻¹ r30 := Edge.lift H r15 x⁻¹
  let r31 := r17 * x⁻¹
  have e54 : Edge H r17 x⁻¹ r31 := Edge.lift H r17 x⁻¹
  have e55 : Edge H r31 x⁻¹ r27 := e54.missing ((e49.back.tr e18.back).tr e39) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x⁻¹))
  let r32 := r17 * y⁻¹
  have e56 : Edge H r17 y⁻¹ r32 := Edge.lift H r17 y⁻¹
  have e57 : Edge H r32 y⁻¹ r22 := e56.missing ((e42.back.tr e6).tr e29) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y⁻¹))
  let r33 := r21 * y
  have e58 : Edge H r21 y r33 := Edge.lift H r21 y
  let r34 := r21 * y⁻¹
  have e59 : Edge H r21 y⁻¹ r34 := Edge.lift H r21 y⁻¹
  let r35 := r22 * x
  have e60 : Edge H r22 x r35 := Edge.lift H r22 x
  let r36 := r22 * x⁻¹
  let r37 := r23 * y
  have e62 : Edge H r23 y r37 := Edge.lift H r23 y
  let r38 := r23 * y⁻¹
  let r39 := r24 * x
  let r40 := r24 * x⁻¹
  have e65 : Edge H r24 x⁻¹ r40 := Edge.lift H r24 x⁻¹
  let r41 := r24 * y⁻¹
  have e66 : Edge H r24 y⁻¹ r41 := Edge.lift H r24 y⁻¹
  have e67 : Edge H r41 y⁻¹ r25 := e66.missing ((e46.back.tr e15.back).tr e45) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y⁻¹))
  let r42 := r25 * x
  have e68 : Edge H r25 x r42 := Edge.lift H r25 x
  let r43 := r25 * x⁻¹
  have e69 : Edge H r25 x⁻¹ r43 := Edge.lift H r25 x⁻¹
  let r44 := r26 * x
  have e70 : Edge H r26 x r44 := Edge.lift H r26 x
  let r45 := r26 * x⁻¹
  have e71 : Edge H r26 x⁻¹ r45 := Edge.lift H r26 x⁻¹
  let r46 := r27 * y
  have e72 : Edge H r27 y r46 := Edge.lift H r27 y
  let r47 := r27 * y⁻¹
  have e73 : Edge H r27 y⁻¹ r47 := Edge.lift H r27 y⁻¹
  let r48 := r28 * x
  have e74 : Edge H r28 x r48 := Edge.lift H r28 x
  let r49 := r28 * x⁻¹
  have e75 : Edge H r28 x⁻¹ r49 := Edge.lift H r28 x⁻¹
  let r50 := r29 * x
  have e76 : Edge H r29 x r50 := Edge.lift H r29 x
  have e77 : Edge H r50 x r30 := e76.missing ((e53.forward.tr e24.forward).tr e52) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x))
  let r51 := r29 * y
  have e78 : Edge H r29 y r51 := Edge.lift H r29 y
  let r52 := r29 * y⁻¹
  let r53 := r30 * y
  let r54 := r30 * y⁻¹
  have e81 : Edge H r30 y⁻¹ r54 := Edge.lift H r30 y⁻¹
  let r55 := r31 * y
  let r56 := r31 * y⁻¹
  have e83 : Edge H r31 y⁻¹ r56 := Edge.lift H r31 y⁻¹
  have e84 : Edge H r56 x⁻¹ r51 := e83.missing (((((((e78.back.tr e52.back).tr e23.back).tr e1).tr e2).tr e13).tr e29).tr e54) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y⁻¹*x⁻¹))
  let r57 := r32 * x
  have e85 : Edge H r32 x r57 := Edge.lift H r32 x
  let r58 := r32 * x⁻¹
  have e86 : Edge H r32 x⁻¹ r58 := Edge.lift H r32 x⁻¹
  have e87 : Edge H r58 y⁻¹ r42 := e86.missing (((((((e68.back.tr e46.back).tr e16).tr e4.back).tr e3.back).tr e17).tr e39).tr e56) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x⁻¹*y⁻¹))
  let r59 := r33 * x
  have e88 : Edge H r33 x r59 := Edge.lift H r33 x
  have e89 : Edge H r59 y r45 := e88.missing (((((((e71.forward.tr e47.forward).tr e18).tr e22.forward).tr e14).tr e15).tr e41.forward).tr e58) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x*y))
  have e90 : Edge H r44 y r40 := ((e89.tr e71.forward).tr e70).missing ((((((((((((((((((((e65.forward.tr e45.forward).tr e44.forward).tr e43.forward).tr e6.forward).tr e5.forward).tr e28).tr e24.forward).tr e52).tr e78).tr e84.forward).tr e83.forward).tr e54.forward).tr e39.forward).tr e17.forward).tr e3).tr e4).tr e16.forward).tr e41.forward).tr e58).tr e88) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y*x*x*y*x))
  have e93 : Edge H r37 x r54 := ((((e90.tr e65.forward).tr e45.forward).tr e44.forward).tr e62).missing (((e81.forward.tr e53.forward).tr e48.forward).tr e70) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (y*x))
  have e94 : Edge H r57 1 r49 := ((((((((((((((((((((((((e85.back.tr e56.forward).tr e39.forward).tr e17.forward).tr e13).tr e43).tr e62).tr e93).tr e81.forward).tr e77.back).tr e76.back).tr e78).tr e84.forward).tr e83.forward).tr e55).tr e49.back).tr e22.forward).tr e14).tr e15).tr e16).tr e1).tr e28).tr e24.forward).tr e51.forward).tr e75).loop (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x⁻¹*y*x*y*x⁻¹))
  have e95 : Edge H r49 x⁻¹ r32 := e94.left e85.back
  have e97 : Edge H r43 1 r14 := ((((((((((((((((((((e24.tr e28.back).tr e5).tr e40).tr e41).tr e15.back).tr e14.back).tr e3.back).tr e13).tr e29).tr e54).tr e55).tr e49.back).tr e50).tr e75).tr e95).tr e86).tr e87).tr e68.back).tr e69).loop (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x⁻¹*y⁻¹*x⁻¹*x⁻¹))).sym
  have e98 : Edge H r14 x r25 := e97.left e69.forward
  have e99 : Edge H r29 1 r25 := e52.join e98
  have e100 : Edge H r25 x r50 := e99.left e76
  have e101 : Edge H r25 x⁻¹ r14 := e99.left e52.back
  have e102 : Edge H r25 y r51 := e99.left e78
  have e105 : Edge H r51 1 r41 := (e67.forward.join e102).sym
  have e106 : Edge H r41 x r56 := e105.left e84.forward
  have e107 : Edge H r50 1 r42 := (e68.join e100).sym
  have e108 : Edge H r42 x r30 := e107.left e77
  have e109 : Edge H r56 y⁻¹ r33 := ((((((((((((((((e95.tr e57).tr e42.back).tr e6).tr e43).tr e44).tr e45).tr e66).tr e67).tr e101).tr e24).tr e28.back).tr e2).tr e17).tr e39).tr e54).tr e83).missing ((((((e58.back.tr e41).tr e16).tr e4.back).tr e22).tr e50).tr e75) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x⁻¹*y⁻¹*y⁻¹*y⁻¹*x⁻¹))
  have e110 : Edge H r44 x r41 := (((e108.tr e53.forward).tr e48.forward).tr e70).missing ((((((((((((((e106.tr e83.forward).tr e54.forward).tr e39.forward).tr e18).tr e22.forward).tr e14).tr e44.forward).tr e43.forward).tr e6.forward).tr e5.forward).tr e1.forward).tr e16.forward).tr e46).tr e68) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x*x*y*x))
  have e111 : Edge H r48 1 r47 := (((((((((((((((((((e74.back.tr e51).tr e101.forward).tr e46.back).tr e16).tr e4.back).tr e14).tr e45).tr e65).tr e90.back).tr e110).tr e67).tr e101).tr e23.back).tr e16.forward).tr e15.back).tr e14.back).tr e22).tr e49).tr e73).loop (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x⁻¹*y⁻¹*x*y⁻¹))
  have e113 : Edge H r47 x⁻¹ r28 := e111.left e74.back
  have e114 : Edge H r34 x⁻¹ r46 := ((((((e110.tr e67).tr e101).tr e23.back).tr e16.forward).tr e41.forward).tr e59).missing ((((((((((((((((e72.back.tr e55.forward).tr e54.forward).tr e56).tr e86).tr e87).tr e108).tr e53.forward).tr e28.back).tr e5).tr e6).tr e13.forward).tr e3).tr e22).tr e18.back).tr e47).tr e70) (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x*y⁻¹*x⁻¹*y⁻¹*x))
  have e115 : Edge H r35 1 r15 := (((((((((((((((((((((((((e24.forward.tr e23.back).tr e4.back).tr e22).tr e49).tr e55.forward).tr e83).tr e109).tr e58.back).tr e40.forward).tr e5.forward).tr e2).tr e17).tr e47).tr e70).tr e110).tr e67).tr e46.back).tr e15.back).tr e44.forward).tr e43.forward).tr e29).tr e56).tr e57).tr e60).loop (by simpa only [pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using five (x*y⁻¹*y⁻¹*y⁻¹*x))).sym
  have e116 : Edge H r15 x⁻¹ r22 := e115.left e60.back
  have e117 : Edge H r30 1 r22 := e53.join e116
  have e121 : Edge H r22 y⁻¹ r54 := e117.left e81
  have e122 : Edge H r54 1 r5 := (e42.back.join e121).sym
  have e123 : Edge H r5 x⁻¹ r37 := e122.left e93.back
  have e124 : Edge H r37 1 r21 := (e40.join e123).sym
  have e125 : Edge H r21 y⁻¹ r23 := e124.left e62.back
  have e126 : Edge H r34 1 r23 := e59.join e125
  have e127 : Edge H r23 x⁻¹ r46 := e126.left e114
  have e132 : Edge H r46 1 r9 := (e44.join e127).sym
  have e133 : Edge H r9 y⁻¹ r27 := e132.left e72.back
  have e134 : Edge H r27 1 r24 := (e45.join e133).sym
  have e137 : Edge H r24 y⁻¹ r47 := e134.left e73
  have e138 : Edge H r47 1 r41 := (e66.join e137).sym
  have e140 : Edge H r41 x⁻¹ r28 := e138.left e113
  have e141 : Edge H r44 1 r28 := e110.back.join e140
  have e144 : Edge H r28 y r40 := e141.left e90
  have e145 : Edge H r40 1 r12 := (e50.forward.join e144).sym
  have e146 : Edge H r12 x r24 := e145.left e65.forward
  have k := (((((e4.back.tr e22).tr e146).tr e45.forward).tr e14.back).tr e4)
  change Edge H 1 (y⁻¹*y⁻¹*x*y*x⁻¹*y) 1 at k
  unfold Edge at k
  rw [show 1 * (y⁻¹*y⁻¹*x*y*x⁻¹*y) * 1⁻¹ = cj (cm x y) (x⁻¹*y) by unfold cm cj; group] at k
  exact k

end Burnside.Old

end Burnside5
