-- Burnside5/Core/LineGrid.lean
import Burnside5.Core.Triangle
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Basic.Finite.Prod

namespace Burnside5

/-! A certificate for the three line directions D, E, ED
in the Heisenberg group of order 125. -/
namespace Burnside.LineGrid

private theorem all5 {P : Fin 5 → Prop} (p0 : P 0) (p1 : P 1) (p2 : P 2)
    (p3 : P 3) (p4 : P 4) : ∀ i, P i := by
  intro i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> assumption

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem lines (P : Fin 5 → Fin 5 → Fin 5 → Prop)
    (h000 : P 0 0 0) (h100 : P 1 0 0) (h010 : P 0 1 0) (h111 : P 1 1 1)
    (d : ∀ i j k, P i j k → P (i+1) j k → P (i+1+1) j k)
    (e : ∀ i j k, P i j k → P i (j+1) (k+i) → P i (j+1+1) (k+i+i))
    (q : ∀ i j k, P i j k → P (i+1) (j+1) (k+(i+1)) →
      P (i+1+1) (j+1+1) (k+(i+1)+(i+1+1))) : ∀ i j k, P i j k := by
  have h200 : P 2 0 0 := d 0 0 0 h000 h100
  have h300 : P 3 0 0 := d 1 0 0 h100 h200
  have h400 : P 4 0 0 := d 2 0 0 h200 h300
  have h020 : P 0 2 0 := e 0 0 0 h000 h010
  have h030 : P 0 3 0 := e 0 1 0 h010 h020
  have h040 : P 0 4 0 := e 0 2 0 h020 h030
  have h122 : P 1 2 2 := e 1 0 0 h100 h111
  have h133 : P 1 3 3 := e 1 1 1 h111 h122
  have h144 : P 1 4 4 := e 1 2 2 h122 h133
  have h223 : P 2 2 3 := q 0 0 0 h000 h111
  have h331 : P 3 3 1 := q 1 1 1 h111 h223
  have h440 : P 4 4 0 := q 2 2 3 h223 h331
  have h121 : P 1 2 1 := q 4 0 0 h400 h010
  have h140 : P 1 4 0 := d 4 4 0 h440 h040
  have h233 : P 2 3 3 := q 0 1 0 h010 h121
  have h341 : P 3 4 1 := q 1 2 1 h121 h233
  have h240 : P 2 4 0 := d 0 4 0 h040 h140
  have h333 : P 3 3 3 := d 1 3 3 h133 h233
  have h340 : P 3 4 0 := d 1 4 0 h140 h240
  have h433 : P 4 3 3 := d 2 3 3 h233 h333
  have h033 : P 0 3 3 := d 3 3 3 h333 h433
  have h202 : P 2 0 2 := e 2 3 3 h233 h240
  have h214 : P 2 1 4 := e 2 4 0 h240 h202
  have h304 : P 3 0 4 := e 3 3 3 h333 h341
  have h312 : P 3 1 2 := e 3 4 1 h341 h304
  have h201 : P 2 0 1 := q 0 3 3 h033 h144
  have h303 : P 3 0 3 := q 1 3 3 h133 h240
  have h310 : P 3 1 0 := q 1 4 0 h140 h202
  have h314 : P 3 1 4 := q 1 4 4 h144 h201
  have h423 : P 4 2 3 := q 2 0 1 h201 h314
  have h424 : P 4 2 4 := q 2 0 2 h202 h310
  have h412 : P 4 1 2 := q 2 4 0 h240 h303
  have h022 : P 0 2 2 := q 3 0 3 h303 h412
  have h034 : P 0 3 4 := q 3 1 0 h310 h424
  have h222 : P 2 2 2 := d 0 2 2 h022 h122
  have h322 : P 3 2 2 := d 1 2 2 h122 h222
  have h414 : P 4 1 4 := d 2 1 4 h214 h314
  have h422 : P 4 2 2 := d 2 2 2 h222 h322
  have h012 : P 0 1 2 := d 3 1 2 h312 h412
  have h014 : P 0 1 4 := d 3 1 4 h314 h414
  have h112 : P 1 1 2 := d 4 1 2 h412 h012
  have h114 : P 1 1 4 := d 4 1 4 h414 h014
  have h032 : P 0 3 2 := e 0 1 2 h012 h022
  have h042 : P 0 4 2 := e 0 2 2 h022 h032
  have h002 : P 0 0 2 := e 0 3 2 h032 h042
  have h221 : P 2 2 1 := e 2 0 2 h202 h214
  have h320 : P 3 2 0 := e 3 0 4 h304 h312
  have h330 : P 3 3 0 := e 3 1 4 h314 h322
  have h343 : P 3 4 3 := e 3 2 2 h322 h330
  have h301 : P 3 0 1 := e 3 3 0 h330 h343
  have h311 : P 3 1 1 := e 3 4 0 h340 h303
  have h432 : P 4 3 2 := e 4 1 4 h414 h423
  have h441 : P 4 4 1 := e 4 2 3 h423 h432
  have h442 : P 4 4 2 := e 4 2 4 h424 h433
  have h401 : P 4 0 1 := e 4 3 3 h433 h442
  have h410 : P 4 1 0 := e 4 4 2 h442 h401
  have h334 : P 3 3 4 := q 1 1 4 h114 h221
  have h431 : P 4 3 1 := q 2 1 4 h214 h322
  have h443 : P 4 4 3 := q 2 2 1 h221 h334
  have h444 : P 4 4 4 := q 2 2 2 h222 h330
  have h024 : P 0 2 4 := q 3 0 0 h300 h414
  have h041 : P 0 4 1 := q 3 2 2 h322 h431
  have h004 : P 0 0 4 := q 3 3 0 h330 h444
  have h003 : P 0 0 3 := q 3 3 4 h334 h443
  have h131 : P 1 3 1 := q 4 1 0 h410 h020
  have h130 : P 1 3 0 := q 4 1 4 h414 h024
  have h143 : P 1 4 3 := q 4 2 2 h422 h032
  have h102 : P 1 0 2 := q 4 3 1 h431 h041
  have h103 : P 1 0 3 := q 4 3 2 h432 h042
  have h113 : P 1 1 3 := q 4 4 2 h442 h002
  have h110 : P 1 1 0 := q 4 4 4 h444 h004
  have h203 : P 2 0 3 := d 0 0 3 h003 h103
  have h210 : P 2 1 0 := d 0 1 0 h010 h110
  have h212 : P 2 1 2 := d 0 1 2 h012 h112
  have h230 : P 2 3 0 := d 0 3 0 h030 h130
  have h302 : P 3 0 2 := d 1 0 2 h102 h202
  have h321 : P 3 2 1 := d 1 2 1 h121 h221
  have h402 : P 4 0 2 := d 2 0 2 h202 h302
  have h403 : P 4 0 3 := d 2 0 3 h203 h303
  have h421 : P 4 2 1 := d 2 2 1 h221 h321
  have h430 : P 4 3 0 := d 2 3 0 h230 h330
  have h001 : P 0 0 1 := d 3 0 1 h301 h401
  have h021 : P 0 2 1 := d 3 2 1 h321 h421
  have h031 : P 0 3 1 := d 3 3 1 h331 h431
  have h043 : P 0 4 3 := d 3 4 3 h343 h443
  have h101 : P 1 0 1 := d 4 0 1 h401 h001
  have h124 : P 1 2 4 := d 4 2 4 h424 h024
  have h132 : P 1 3 2 := d 4 3 2 h432 h032
  have h141 : P 1 4 1 := d 4 4 1 h441 h041
  have h142 : P 1 4 2 := d 4 4 2 h442 h042
  have h044 : P 0 4 4 := e 0 2 4 h024 h034
  have h011 : P 0 1 1 := e 0 4 1 h041 h001
  have h013 : P 0 1 3 := e 0 4 3 h043 h003
  have h123 : P 1 2 3 := e 1 0 1 h101 h112
  have h120 : P 1 2 0 := e 1 0 3 h103 h114
  have h134 : P 1 3 4 := e 1 1 2 h112 h123
  have h104 : P 1 0 4 := e 1 3 2 h132 h143
  have h224 : P 2 2 4 := e 2 0 0 h200 h212
  have h234 : P 2 3 4 := e 2 1 0 h210 h222
  have h231 : P 2 3 1 := e 2 1 2 h212 h224
  have h241 : P 2 4 1 := e 2 2 2 h222 h234
  have h242 : P 2 4 2 := e 2 2 3 h223 h230
  have h243 : P 2 4 3 := e 2 2 4 h224 h231
  have h204 : P 2 0 4 := e 2 3 0 h230 h242
  have h211 : P 2 1 1 := e 2 4 2 h242 h204
  have h323 : P 3 2 3 := e 3 0 2 h302 h310
  have h324 : P 3 2 4 := e 3 0 3 h303 h311
  have h332 : P 3 3 2 := e 3 1 1 h311 h324
  have h342 : P 3 4 2 := e 3 2 1 h321 h334
  have h344 : P 3 4 4 := e 3 2 3 h323 h331
  have h313 : P 3 1 3 := e 3 4 2 h342 h300
  have h404 : P 4 0 4 := e 4 3 1 h431 h440
  have h413 : P 4 1 3 := e 4 4 0 h440 h404
  have h411 : P 4 1 1 := e 4 4 3 h443 h402
  have h220 : P 2 2 0 := q 0 0 2 h002 h113
  have h232 : P 2 3 2 := q 0 1 4 h014 h120
  have h244 : P 2 4 4 := q 0 2 1 h021 h132
  have h213 : P 2 1 3 := q 0 4 0 h040 h101
  have h420 : P 4 2 0 := q 2 0 3 h203 h311
  have h434 : P 4 3 4 := q 2 1 2 h212 h320
  have h023 : P 0 2 3 := q 3 0 4 h304 h413
  apply all5
  · apply all5
    · exact all5 h000 h001 h002 h003 h004
    · exact all5 h010 h011 h012 h013 h014
    · exact all5 h020 h021 h022 h023 h024
    · exact all5 h030 h031 h032 h033 h034
    · exact all5 h040 h041 h042 h043 h044
  · apply all5
    · exact all5 h100 h101 h102 h103 h104
    · exact all5 h110 h111 h112 h113 h114
    · exact all5 h120 h121 h122 h123 h124
    · exact all5 h130 h131 h132 h133 h134
    · exact all5 h140 h141 h142 h143 h144
  · apply all5
    · exact all5 h200 h201 h202 h203 h204
    · exact all5 h210 h211 h212 h213 h214
    · exact all5 h220 h221 h222 h223 h224
    · exact all5 h230 h231 h232 h233 h234
    · exact all5 h240 h241 h242 h243 h244
  · apply all5
    · exact all5 h300 h301 h302 h303 h304
    · exact all5 h310 h311 h312 h313 h314
    · exact all5 h320 h321 h322 h323 h324
    · exact all5 h330 h331 h332 h333 h334
    · exact all5 h340 h341 h342 h343 h344
  · apply all5
    · exact all5 h400 h401 h402 h403 h404
    · exact all5 h410 h411 h412 h413 h414
    · exact all5 h420 h421 h422 h423 h424
    · exact all5 h430 h431 h432 h433 h434
    · exact all5 h440 h441 h442 h443 h444

open Burnside.Triangle

variable {G : Type*} [Group G]

def point (d e : G) (i j k : Fin 5) : G :=
  d ^ i.val * e ^ j.val * (cm e d) ^ k.val

private theorem add5 (h : Five G) (a : G) (i j : Fin 5) :
    a ^ (i + j).val = a ^ i.val * a ^ j.val := by
  rw [← pow_add]
  change a ^ ((i.val + j.val) % 5) = a ^ (i.val + j.val)
  conv_rhs => rw [← Nat.mod_add_div (i.val + j.val) 5, pow_add, pow_mul, h, one_pow, mul_one]

private theorem inc (h : Five G) (a : G) (i : Fin 5) :
    a ^ (i+1).val = a * a ^ i.val := by
  rw [add5 h]
  change a ^ i.val * a^1 = _
  rw [pow_one, ← pow_succ, pow_succ']

private theorem push {e d : G} (t : Adm e d) (i : ℕ) :
    e * d ^ i = d ^ i * e * cm e d ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', ← mul_assoc, show e*d=d*e*cm e d by unfold cm cj; group,
        mul_assoc _ (cm e d), (t.2.pow_right i).eq]
    calc
      _ = d * (e*d^i) * cm e d := by simp only [mul_assoc]
      _ = _ := by rw [ih, pow_succ]; simp only [mul_assoc]

theorem D (h : Five G) (d e : G) (i j k : Fin 5) :
    point d e (i+1) j k = d * point d e i j k := by
  unfold point
  rw [inc h]
  simp only [mul_assoc]

theorem E (h : Five G) {d e : G} (t : Adm e d) (i j k : Fin 5) :
    point d e i (j+1) (k+i) = e * point d e i j k := by
  unfold point
  rw [inc h, add5 h, ← mul_assoc e, ← mul_assoc e, push t]
  have ce := (t.1.pow_left i.val).pow_right j.val
  have cr := ((Commute.refl (cm e d)).pow_left i.val).pow_right k.val
  rw [mul_assoc (d^i.val * e) (cm e d ^ i.val), ce.eq]
  simp only [mul_assoc]
  rw [cr.eq]

theorem Q (h : Five G) {d e : G} (t : Adm e d) (i j k : Fin 5) :
    point d e (i+1) (j+1) (k+(i+1)) = (e*d) * point d e i j k := by
  rw [E h t, D h, mul_assoc]

theorem cover (h : Five G) {d e : G} (t : Adm e d) (P : G → Prop)
    (h0 : P 1) (hd : P d) (he : P e) (hq : P (e*d))
    (sd : ∀ g, P g → P (d*g) → P (d*(d*g)))
    (se : ∀ g, P g → P (e*g) → P (e*(e*g)))
    (sq : ∀ g, P g → P (e*d*g) → P (e*d*(e*d*g))) :
    ∀ i j k, P (point d e i j k) := by
  have h000 : point d e 0 0 0 = 1 := by simp [point]
  apply lines (fun i j k => P (point d e i j k))
  · rwa [h000]
  · change P (point d e (0+1) 0 0)
    rwa [D h, h000, mul_one]
  · change P (point d e 0 (0+1) (0+0))
    rwa [E h t, h000, mul_one]
  · change P (point d e (0+1) (0+1) (0+(0+1)))
    rwa [Q h t, h000, mul_one]
  · intro i j k
    simp only [D h]
    exact sd _
  · intro i j k
    simp only [E h t]
    exact se _
  · intro i j k
    simp only [Q h t]
    exact sq _

theorem rightD (h : Five G) {d e : G} (t : Adm e d) (i j k : Fin 5) :
    point d e i j k * d = point d e (i+1) j (k+j) := by
  have move : e^j.val * d = d * e^j.val * cm e d ^ j.val := by
    have H := push t.symm j.val
    rw [cm_swap e d, inv_pow] at H
    rw [H]
    group
  unfold point
  rw [inc h, add5 h, mul_assoc (d^i.val * e^j.val), (t.2.pow_left k.val).eq,
    ← mul_assoc, mul_assoc (d^i.val), move, ← mul_assoc, ← mul_assoc,
    ((Commute.refl d).pow_left i.val).eq]
  simp only [mul_assoc]
  rw [(((Commute.refl (cm e d)).pow_left j.val).pow_right k.val).eq]

theorem rightE (h : Five G) {d e : G} (t : Adm e d) (i j k : Fin 5) :
    point d e i j k * e = point d e i (j+1) k := by
  unfold point
  rw [inc h, mul_assoc (d^i.val * e^j.val), (t.1.pow_left k.val).eq,
    ← mul_assoc, mul_assoc (d^i.val), ((Commute.refl e).pow_left j.val).eq]

private theorem next (T a t g : G) (ht : Commute (cm T t) t)
    (u : Commute (cj T g) a) (v : Commute (cj T (t*g)) a) :
    Commute (cj T (t*(t*g))) a := by
  have eq : cj T (t*(t*g)) = cj T (t*g) * cj (cj (cm T t) t) g := by
    unfold cm cj
    group
  rw [eq, cj_fix ht, show cj (cm T t) g = (cj T g)⁻¹ * cj T (t*g) by unfold cm cj; group]
  exact v.mul_left (u.inv_left.mul_left v)

theorem interpolate (h : Five G) {d e T a : G} (t : Adm e d)
    (h0 : Commute T a) (hd : Commute (cj T d) a) (he : Commute (cj T e) a)
    (hq : Commute (cj T (e*d)) a)
    (sd : Commute (cm T d) d) (se : Commute (cm T e) e) (sq : Commute (cm T (e*d)) (e*d)) :
    ∀ i j k, Commute (cj T (point d e i j k)) a := by
  apply cover h t (fun g => Commute (cj T g) a) _ hd he hq
  · exact fun g => next T a d g sd
  · exact fun g => next T a e g se
  · exact fun g => next T a (e*d) g sq
  · simpa [cj] using h0

open Subgroup

theorem finiteIndex (h : Five G) {a b d e T : G}
    (gen : closure ({a,b,d,e} : Set G) = ⊤)
    (t : Adm e d)
    (ha : ∀ i j k, Commute (cj T (point d e i j k)) a)
    (hb : ∀ i j k, Commute (cj T (point d e i j k)) b) :
    (centralizer ({T} : Set G)).FiniteIndex := by
  let M := fun g : G => ∀ i j k, ∃ l m n, cj T (point d e i j k * g) = cj T (point d e l m n)
  have prod {r s : G} (hr : M r) (hs : M s) : M (r*s) := by
    intro i j k
    obtain ⟨l,m,n,hp⟩ := hr i j k
    obtain ⟨u,v,w,hq⟩ := hs l m n
    refine ⟨u,v,w,?_⟩
    rw [← hq, show cj T (point d e i j k * (r*s)) =
      cj (cj T (point d e i j k * r)) s by unfold cj; group, hp]
    unfold cj
    group
  have all (g : G) : M g := by
    have hg : g ∈ closure ({a,b,d,e} : Set G) := by rw [gen]; trivial
    induction hg using Subgroup.closure_induction with
    | mem r hr =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      intro i j k
      rcases hr with rfl|rfl|rfl|rfl
      · exact ⟨i,j,k, by rw [← cj_fix (ha i j k)]; unfold cj; group⟩
      · exact ⟨i,j,k, by rw [← cj_fix (hb i j k)]; unfold cj; group⟩
      · exact ⟨i+1,j,k+j,by rw [rightD h t]⟩
      · exact ⟨i,j+1,k,by rw [rightE h t]⟩
    | one => exact fun i j k => ⟨i,j,k,by rw [mul_one]⟩
    | mul _ _ _ _ hr hs => exact prod hr hs
    | inv r _ hr =>
      have hinv : r⁻¹ = r*r*r*r := eq_inv_of_mul_eq_one_left (by
        simpa only [pow_succ, pow_zero, one_mul] using h r) |>.symm
      rw [hinv]
      exact prod (prod (prod hr hr) hr) hr
  let H := centralizer ({T} : Set G)
  let f : Fin 5 × Fin 5 × Fin 5 → G ⧸ H :=
    fun p => ↑(point d e p.1 p.2.1 p.2.2)⁻¹
  apply finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_surjective f
  intro q
  let g := Quotient.out q
  obtain ⟨i,j,k,hg⟩ := all g⁻¹ 0 0 0
  rw [show point d e 0 0 0 = 1 by simp [point], one_mul] at hg
  refine ⟨(i,j,k), ?_⟩
  apply Eq.trans _ (Quotient.out_eq q)
  apply QuotientGroup.eq.mpr
  change (point d e i j k)⁻¹⁻¹ * g ∈ H
  rw [inv_inv]
  apply mem_centralizer_iff.mpr
  intro z hz
  have he : z = T := hz
  subst z
  calc
    T * (point d e i j k * g) = point d e i j k * cj T (point d e i j k) * g := by
      unfold cj; group
    _ = _ := by rw [← hg]; unfold cj; group

/-- For the finite-index claim for [a,b], it is enough to check
the centralization and second-difference conditions along ed. -/
theorem squareIndex (h : Five G) {a b d e : G}
    (gen : closure ({a,b,d,e} : Set G) = ⊤)
    (s : Triangle.Square a b d e)
    (u : Commute (cj (cm a b) (e*d)) a)
    (v : Commute (cj (cm a b) (e*d)) b)
    (w : Commute (cm (cm a b) (e*d)) (e*d)) :
    (centralizer ({cm a b} : Set G)).FiniteIndex := by
  have t := s.ade.vw.symm
  have A := s.abd.uv.1
  have B := s.abd.uv.2
  have f (T g : G) : cj T g = T * cm T g := by unfold cm; group
  apply finiteIndex h gen t
  · apply interpolate h t A _ _ u s.abd.third s.abe.third w
    · rw [f]; exact A.mul_left s.abd.first
    · rw [f]; exact A.mul_left s.abe.first
  · apply interpolate h t B _ _ v s.abd.third s.abe.third w
    · rw [f]; exact B.mul_left s.abd.second
    · rw [f]; exact B.mul_left s.abe.second

end Burnside.LineGrid

end Burnside5
