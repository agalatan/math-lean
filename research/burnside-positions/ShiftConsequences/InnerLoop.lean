-- codex-2f29. A small certificate in the centralizer of the inner commutator.
import InnerMatches

namespace Burnside5.Burnside.InnerMatches
open Subgroup Square.Certificate
variable {G : Type*} [Group G]

private theorem cut {H : Subgroup G} {a b u w : G} (e : Edge H a u b) (h : u*w = 1) :
    Edge H b w a := by
  rw [← inv_eq_of_mul_eq_one_right h]
  exact e.back

/- Sufficient loops and relations for the single required coset coincidence.
Each line is checked in Lean. No completeness assumption on a coset table. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem loop_b (H : Subgroup G) (a b c d e : G)
    (s0 : a⁻¹ * b⁻¹ * b⁻¹ * a * b * b ∈ H)
    (s1 : b⁻¹ * c * b * b ∈ H)
    (s2 : a * e ∈ H)
    (s3 : b⁻¹ * d⁻¹ * e * d * d * b ∈ H)
    (s4 : e * d * c * e⁻¹ ∈ H)
    (r0 : a⁻¹ * b⁻¹ * c⁻¹ * d⁻¹ * e⁻¹ = 1)
    (r1 : a⁻¹ * b * e⁻¹ * a * d⁻¹ * e * c⁻¹ * d * b⁻¹ * c = 1)
    (r2 : a⁻¹ * a⁻¹ * b⁻¹ * b⁻¹ * c⁻¹ * c⁻¹ * d⁻¹ * d⁻¹ * e⁻¹ * e⁻¹ = 1)
    (r3 : a⁻¹ * b⁻¹ * b⁻¹ * a * b * d⁻¹ * d⁻¹ * c⁻¹ * d * d * c * b = 1)
    : b ∈ H := by
  let h1 := (1 : G) * a⁻¹
  have h2 := Edge.lift H (1 : G) a⁻¹
  let h4 := h1 * b⁻¹
  have h5 := Edge.lift H h1 b⁻¹
  have h6 := h5.forward
  let h7 := h4 * b⁻¹
  have h8 := Edge.lift H h4 b⁻¹
  have h9 := h8.forward
  let h10 := h7 * a
  have h11 := Edge.lift H h7 a
  have h12 := h11.back
  let h13 := h10 * b
  have h14 := Edge.lift H h10 b
  have h15 := h14.back
  have h16 := h2.tr h5
  have h17 := h16.tr h8
  have h18 := h17.tr h11
  have h19 := h18.tr h14
  have h20 : Edge H h13 b 1 := h19.seed s0
  have h21 := h20.back
  let h22 := h13 * c
  have h23 := Edge.lift H h13 c
  have h24 := h23.back
  let h25 := h22 * b
  have h26 := Edge.lift H h22 b
  have h27 := h26.back
  have h28 := h21.tr h23
  have h29 := h28.tr h26
  have h30 : Edge H h25 b 1 := h29.seed s1
  have h31 := h30.back
  have h32 := h31.join h21
  have h33 := h32.left h27
  have h34 := h33.join h15
  have h35 := h34.left h24
  let h39 := (1 : G) * a
  have h40 := Edge.lift H (1 : G) a
  have h41 := h40.back
  have h42 : Edge H h39 e 1 := h40.seed s2
  have h43 := h42.back
  let h44 := h13 * d⁻¹
  have h45 := Edge.lift H h13 d⁻¹
  let h47 := h44 * e
  have h48 := Edge.lift H h44 e
  have h49 := h48.back
  let h50 := h47 * d
  have h51 := Edge.lift H h47 d
  have h52 := h51.back
  let h53 := h50 * d
  have h54 := Edge.lift H h50 d
  have h55 := h54.back
  have h56 := h21.tr h45
  have h57 := h56.tr h48
  have h58 := h57.tr h51
  have h59 := h58.tr h54
  have h60 : Edge H h53 b 1 := h59.seed s3
  have h61 := h60.back
  have h62 := h61.join h21
  have h63 := h62.left h55
  have h64 := h63.join h45
  have h65 := h64.left h52
  let h69 := (1 : G) * e
  have h70 := Edge.lift H (1 : G) e
  have h71 := h70.back
  let h72 := h69 * d
  have h73 := Edge.lift H h69 d
  have h74 := h73.back
  let h75 := h72 * c
  have h76 := Edge.lift H h72 c
  have h77 := h76.back
  have h78 := h70.tr h73
  have h79 := h78.tr h76
  have h80 : Edge H h75 e⁻¹ 1 := h79.seed s4
  have h81 := h80.forward
  have h82 := h81.join h70
  have h83 := h82.left h77
  have h85 := h83.tr h74
  have h86 := h85.tr h71
  have h87 := h86.tr h2
  have h88 : Edge H h1 b⁻¹ h69 := cut h87 (by
    calc
      _ = (a⁻¹ * b⁻¹)⁻¹ * (a⁻¹ * b⁻¹ * c⁻¹ * d⁻¹ * e⁻¹) * (a⁻¹ * b⁻¹) := by group
      _ = 1 := by rw [r0]; group)
  have h90 := h88.join h5
  have h91 := h90.left h71
  have h92 := h90.left h83
  have h95 := h74.right h90
  have h98 := h23.right h34
  have h102 := Edge.lift H (1 : G) b
  let h107 := (1 : G) * d
  have h108 := Edge.lift H (1 : G) d
  have h109 := h108.back
  have h110 := h109.tr h43
  have h111 := h110.tr h41
  have h112 := h111.tr h21
  have h113 : Edge H h13 c⁻¹ h107 := cut h112 (by
    calc
      _ = (a⁻¹ * b⁻¹ * c⁻¹)⁻¹ * (a⁻¹ * b⁻¹ * c⁻¹ * d⁻¹ * e⁻¹) * (a⁻¹ * b⁻¹ * c⁻¹) := by group
      _ = 1 := by rw [r0]; group)
  have h114 := h113.forward
  let h118 := (1 : G) * d⁻¹
  have h119 := Edge.lift H (1 : G) d⁻¹
  have h120 := h119.forward
  have h121 := h120.tr h108
  have h122 := h121.tr h114
  have h123 := h122.tr h20
  have h124 := h123.tr h2
  have h125 := h124.tr h5
  have h126 := h125.tr h8
  have h127 := h126.tr h11
  have h128 := h127.tr h14
  have h129 := h128.tr h45
  have h130 := h129.tr h65
  have h131 : Edge H h47 c⁻¹ h118 := cut h130 (by
    calc
      _ = (a⁻¹ * b⁻¹ * b⁻¹ * a * b * d⁻¹ * d⁻¹ * c⁻¹)⁻¹ * (a⁻¹ * b⁻¹ * b⁻¹ * a * b * d⁻¹ * d⁻¹ * c⁻¹ * d * d * c * b) * (a⁻¹ * b⁻¹ * b⁻¹ * a * b * d⁻¹ * d⁻¹ * c⁻¹) := by group
      _ = 1 := by rw [r3]; group)
  have h133 := h45.tr h48
  have h134 := h133.tr h131
  have h135 := h134.tr h120
  have h136 := h135.tr h21
  have h137 := h136.tr h98
  have h138 := h137.tr h12
  have h139 := h138.tr h9
  have h140 := h139.tr h91
  have h141 : Edge H (1 : G) a h13 := cut h140 (by
    calc
      _ = (a⁻¹ * b * e⁻¹ * a)⁻¹ * (a⁻¹ * b * e⁻¹ * a * d⁻¹ * e * c⁻¹ * d * b⁻¹ * c) * (a⁻¹ * b * e⁻¹ * a) := by group
      _ = 1 := by rw [r1]; group)
  have h142 := h141.back
  have h143 := h40.join h141
  have h146 := h43.right h143
  have h147 := h40.right h143
  have h173 := Edge.lift H h4 a
  have h174 := h173.back
  have h185 := Edge.lift H h4 d⁻¹
  have h203 := Edge.lift H h7 c⁻¹
  have h206 := Edge.lift H h7 d⁻¹
  let h214 := h10 * c
  have h215 := Edge.lift H h10 c
  have h216 := h215.back
  have h227 := Edge.lift H h10 d⁻¹
  let h232 := h13 * a
  have h233 := Edge.lift H h13 a
  have h234 := h233.back
  have h235 := h234.tr h15
  have h236 := h235.tr h35
  have h237 := h236.tr h45
  have h238 : Edge H h44 e⁻¹ h232 := cut h237 r0
  have h240 := h216.tr h35
  have h241 := h240.tr h45
  have h242 := h241.tr h65
  have h243 := h242.tr h49
  have h244 := h243.tr h238
  have h245 := h244.tr h234
  have h246 := h245.tr h142
  have h247 := h246.tr h21
  have h248 : Edge H h13 b⁻¹ h214 := cut h247 (by
    calc
      _ = (a⁻¹ * a⁻¹ * b⁻¹ * b⁻¹)⁻¹ * (a⁻¹ * a⁻¹ * b⁻¹ * b⁻¹ * c⁻¹ * c⁻¹ * d⁻¹ * d⁻¹ * e⁻¹ * e⁻¹) * (a⁻¹ * a⁻¹ * b⁻¹ * b⁻¹) := by group
      _ = 1 := by rw [r2]; group)
  have h250 := h248.join h15
  have h251 := h250.left h216
  have h252 := h35.join h251
  have h253 := h252.left h45
  have h254 := h227.join h253
  have h257 := h252.left h113
  have h258 := h35.right h252
  have h259 := h257.join h258
  have h260 := h259.left h109
  have h261 := h227.right h254
  have h262 := h261.join h260
  have h263 := h262.left h238
  have h264 := h146.right h252
  have h265 := h263.join h264
  have h266 := h265.left h234
  have h267 := h266.right h252
  have h268 := h267.join h12
  have h273 := h268.left h261
  have h274 := h273.right h262
  have h275 := h206.join h274
  have h279 := h268.left h258
  have h280 := h279.right h268
  have h281 := h203.join h280
  have h285 := h203.right h281
  have h306 := h252.right h268
  have h307 := h268.left h14
  have h308 := h307.right h306
  have h309 := h308.join h9
  have h314 := h309.left h206
  have h315 := h314.right h275
  have h316 := h185.join h315
  have h319 := h309.left h285
  have h320 := h319.right h309
  have h321 := h92.join h320
  have h322 := h321.left h95
  have h323 := h185.right h316
  have h324 := h322.join h323
  have h326 := h309.right h324
  have h352 := h306.right h326
  have h370 := h324.left h6
  have h371 := h102.join h370
  have h374 := h324.left h173
  have h375 := h147.right h352
  have h376 := h374.join h375
  have h377 := h376.left h174
  have h378 := h377.right h324
  have h379 := h2.join h378
  have h412 := h371.right h379
  have h413 := h102.right h412
  simpa only [Edge, one_mul, inv_one, mul_one] using h413

#print axioms loop_b
end Burnside5.Burnside.InnerMatches
