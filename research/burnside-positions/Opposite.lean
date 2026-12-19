-- codex-2f29, ordinary Burnside problem. Opposite conjugates and the map y ↦ y⁻¹ x y².
import Burnside5.Core.FibonacciOrbit
import Burnside5.Core.Free

/-!
For a group of exponent dividing five, the map y ↦ y⁻¹ x y² separates conjugates
of x by u and u⁻¹ unless u commutes with x. We also allow independent conjugation
of the outputs by arbitrary elements centralizing x.

The private word calculus and orbit evaluation below are adapted from
Burnside5/Core/ThreeTranslates.lean. Each cancellation is checked by reduction
of finite lists in the kernel.
-/

namespace Burnside5.Burnside.Opposite

private inductive Letter where
  | a | b | c | d | e | A | B | C | D | E
open Letter
private def step : Letter → Letter
  | a => b | b => c | c => d | d => e | e => a
  | A => B | B => C | C => D | D => E | E => A
private def flipSign : Letter → Letter
  | a => A | b => B | c => C | d => D | e => E
  | A => a | B => b | C => c | D => d | E => e
private abbrev Word := List Letter
private def opp (w : Word) : Word := w.reverse.map flipSign
private def move (n : ℕ) (w : Word) : Word := w.map (step^[n])
private def orient (m i k : ℕ) (w : Word) : Word :=
  let v := move m (if i = 0 then w else opp w)
  v.drop k ++ v.take k

variable {G : Type*} [Group G] {t : G} {f : Letter → G}
private def val (f : Letter → G) (w : Word) : G := (w.map f).prod
private def good (f : Letter → G) (w : Word) := val f w = 1

private structure Rules (t : G) (f : Letter → G) : Prop where
  turn : ∀ s, f (step s) = cj (f s) t
  neg : ∀ s, f (flipSign s) = (f s)⁻¹

private theorem join (u v : Word) : val f (u ++ v) = val f u * val f v := by
  simp [val]

private theorem backwards (r : Rules t f) (w : Word) : val f (opp w) = (val f w)⁻¹ := by
  induction w with
  | nil => simp [opp,val]
  | cons s w ih =>
    rw [show opp (s::w) = opp w ++ [flipSign s] by simp [opp],join,ih]
    simp [val,r.neg]

private theorem advance (r : Rules t f) (w : Word) (n : ℕ) :
    val f (move n w) = cj (val f w) (t^n) := by
  have act (s : Letter) : f (step^[n] s) = cj (f s) (t^n) := by
    induction n with
    | zero => simp [cj]
    | succ n ih =>
      rw [Function.iterate_succ_apply',r.turn,ih,pow_succ]
      unfold cj
      group
  induction w with
  | nil => simp [move,val,cj]
  | cons s w ih =>
    change f (step^[n] s) * val f (move n w) = cj (f s * val f w) (t^n)
    rw [act,ih]
    unfold cj
    group

private theorem turn (r : Rules t f) (m i k : ℕ) {w : Word} (h : good f w) :
    good f (orient m i k w) := by
  let v := move m (if i = 0 then w else opp w)
  have g : val f v = 1 := by
    unfold v
    rw [advance r]
    unfold good at h
    split <;> simp [h,backwards r,cj]
  have z : val f (v.take k) * val f (v.drop k) = 1 := by rw [← join,List.take_append_drop,g]
  change val f (v.drop k ++ v.take k) = 1
  rw [join,eq_inv_of_mul_eq_one_left z,mul_inv_cancel]

private theorem paste (r : Rules t f) (k : ℕ) {u v : Word} (h : good f u) (g : good f v)
    (same : u.take k = v.take k) : good f (u.drop k ++ opp (v.drop k)) := by
  have split (p : Word) (hp : good f p) : val f (p.take k) * val f (p.drop k) = 1 := by
    rw [← join,List.take_append_drop]
    exact hp
  have e := split u h
  rw [same] at e
  have m := mul_left_cancel (e.trans (split v g).symm)
  unfold good
  rw [join,backwards r,m,mul_inv_cancel]

private theorem orbitNorm (r : Rules t f) (h : Five G) (w : Word) (k : ℕ) :
    good f (w ++ move k w ++ move (k*2) w ++ move (k*3) w ++ move (k*4) w) := by
  unfold good
  simp only [join,advance r,pow_mul]
  calc
    _ = (val f w * (t^k)⁻¹)^5 * (t^k)^5 := by
      unfold cj
      generalize val f w = z
      generalize t^k = v
      simp only [pow_succ,pow_zero,one_mul]
      group
    _ = 1 := by rw [h,h,one_mul]


private def values (x y : G) : Letter → G
  | a => x
  | b => cj x y
  | c => cj x (y^2)
  | d => cj x (y^3)
  | e => cj x (y^4)
  | A => x⁻¹
  | B => (cj x y)⁻¹
  | C => (cj x (y^2))⁻¹
  | D => (cj x (y^3))⁻¹
  | E => (cj x (y^4))⁻¹

private theorem rules (h : Five G) (x y : G) : Rules y (values x y) := by
  have act (j : ℕ) : cj (cj x (y^j)) y = cj x (y^(j+1)) := by
    rw [pow_succ]
    unfold cj
    group
  have inv (z : G) : cj z⁻¹ y = (cj z y)⁻¹ := by unfold cj; group
  have l : cj (cj x y) y = cj x (y^2) := by simpa only [pow_one] using act 1
  have m : cj (cj x (y^4)) y = x := by rw [act,h]; simp [cj]
  constructor
  · intro s
    cases s <;> simp only [values,step,inv,l,act 2,act 3,m]
  · intro s
    cases s <;> simp only [values,flipSign,inv_inv]


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem reflect (r : Rules t f) (h : Five G)
    (u : good f [B,a,b,b,E,E,A,e]) : good f [a,B,a,E] := by
  have p0 : good f [a,c,e,b,d] :=
    orbitNorm r h [a] 2
  have p1 : good f [a,b,c,d,e] :=
    orbitNorm r h [a] 1
  have p2 : good f [a,b,c,d,C,A,D,B] :=
    turn r 4 1 0 (paste r 1 p0 p1 rfl)
  have p3 : good f [a,d,b,e,c] :=
    orbitNorm r h [a] 3
  have p4 : good f [a,c,e,b,A,C,E,B] :=
    turn r 3 1 0 (paste r 1 p3 p0 rfl)
  have p5 : good f [a,b,c,d,e,D,A,C,E,B] :=
    turn r 3 1 6 (paste r 3 (turn r 2 1 1 p2) p4 rfl)
  have p6 : good f [a,a,C,C,B,c,A,b] :=
    turn r 1 1 2 u
  have p7 : good f [a,C,b,D,c,E,d,A,e,B] :=
    orbitNorm r h [a,C] 1
  have p8 : good f [a,a,C,C,D,c,E,d,A,e] :=
    turn r 1 1 6 (paste r 4 (turn r 4 1 0 p6) (turn r 0 0 7 p7) rfl)
  have p9 : good f [a,a,B,B,A,b] :=
    turn r 3 0 0 (paste r 6 (turn r 0 1 6 p6) (turn r 3 0 2 p8) rfl)
  have p10 : good f [a,a,C,d,e,a,c,A,b] :=
    turn r 2 1 3 (paste r 2 (turn r 0 1 4 p1) (turn r 3 0 3 p6) rfl)
  have p11 : good f [a,a,B,c,d,e,b] :=
    turn r 4 0 5 (paste r 4 (turn r 0 0 7 p10) (turn r 0 0 4 p9) rfl)
  have p12 : good f [a,e,d,c,b] :=
    orbitNorm r h [a] 4
  have p13 : good f [a,a,E,d,c,b,e] :=
    turn r 4 0 4 (paste r 2 (turn r 0 0 4 p12) (turn r 0 0 5 p9) rfl)
  have p14 : good f [a,a,B,E,d,d,C,E] :=
    turn r 2 0 6
      (paste r 3
        (turn r 0 0 2
      (paste r 3
        (turn r 0 0 4
      (paste r 2
        (turn r 3 1 3 p11)
        (turn r 1 0 2 p13) rfl)) (orbitNorm r h [B] 0) rfl)) (orbitNorm r h [D] 0) rfl)
  have p15 : good f [a,a,E,B,D,c,d,B] :=
    turn r 2 1 1 (paste r 3 p9 p14 rfl)
  have p16 : good f [a,a,c,a,B,A,E,B] :=
    turn r 4 1 1 (paste r 5 (turn r 3 0 7 p5) (turn r 1 0 2 p15) rfl)
  have p17 : good f [a,d,b,e,D,E,A,B] :=
    turn r 2 1 0 (paste r 1 p12 p3 rfl)
  have p18 : good f [a,c,e,b,d,C,D,E,A,B] :=
    turn r 4 1 6 (paste r 3 (turn r 1 1 1 p4) p17 rfl)
  have p19 : good f [a,a,B,E,C,d,c,E] :=
    turn r 3 1 1 (paste r 3 (turn r 4 1 2 p9) (turn r 2 0 4 p14) rfl)
  have p20 : good f [a,a,d,a,E,A,B,E] :=
    turn r 1 1 1 (paste r 5 (turn r 1 1 7 p18) (turn r 4 0 2 p19) rfl)
  have p21 : good f [a,d,b,E,d,B,C,E] :=
    turn r 4 0 1 (paste r 4 (turn r 0 1 3 p4) (turn r 0 0 1 p19) rfl)
  have p22 : good f [a,b,E,d,B,E,C,d] :=
    turn r 3 1 0 (paste r 4 (turn r 4 0 3 p4) (turn r 0 0 1 p15) rfl)
  have p23 : good f [a,c,A,C,b,e,B,E] :=
    turn r 3 1 2 (paste r 4 (turn r 4 0 2 p21) (turn r 4 0 1 p22) rfl)
  have p24 : good f [a,c,A,C,a,d,A,D] :=
    turn r 4 0 4 (paste r 4 p23 (turn r 1 1 0 p23) rfl)
  have p25 : good f [a,a,d,C,E,B,c,E] :=
    turn r 1 1 2 (paste r 4 (turn r 1 1 5 p4) (turn r 4 0 2 p19) rfl)
  have p26 : good f [a,a,c,D,B,E,d,B] :=
    turn r 4 1 2 (paste r 4 (turn r 3 0 5 p4) (turn r 1 0 2 p15) rfl)
  have p27 : good f [a,c,B,E,c,a,B,D] :=
    turn r 3 0 4 (paste r 4 (turn r 0 1 7 p25) (turn r 1 0 5 p26) rfl)
  have p28 : good f [a,c,A,D,b,e,B,D] :=
    turn r 0 0 6 (paste r 4 (turn r 4 0 6 p27) (turn r 0 1 2 p27) rfl)
  have p29 : good f [a,c,A,b,D,B,e,D] :=
    turn r 3 0 1 (paste r 4 (turn r 2 0 3 p28) (turn r 3 0 3 p24) rfl)
  have p30 : good f [a,c,A,c,E,C,a,D] :=
    turn r 4 0 5 (paste r 4 (turn r 2 0 7 p29) (turn r 1 1 1 p29) rfl)
  have p31 : good f [a,a,C,A,d,d,B,D] :=
    turn r 3 1 7 (paste r 4 (turn r 0 0 7 p24) (turn r 0 0 7 p30) rfl)
  have p32 : good f [a,a,b,e,C,C,E,C] :=
    turn r 3 1 4
      (paste r 3
        (turn r 0 0 7
      (paste r 2
        (turn r 0 1 4 p3)
        (turn r 4 0 6 p31) rfl)) (orbitNorm r h [E] 0) rfl)
  have p33 : good f [a,a,C,E,d,d,B,E] :=
    turn r 2 0 2
      (paste r 3
        (turn r 0 0 7
      (paste r 2
        (turn r 0 1 4 p0)
        (turn r 1 0 6 p32) rfl)) (orbitNorm r h [B] 0) rfl)
  have p34 : good f [a,a,c,b,C,A,E,B] :=
    turn r 3 1 2 (paste r 4 (turn r 4 0 6 p20) (turn r 4 0 6 p33) rfl)
  have p35 : good f [a,B,a,E] :=
    turn r 4 1 0 (paste r 6 (turn r 0 0 5 p16) (turn r 0 0 5 p34) rfl)
  exact p35

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem vanish (r : Rules t f) (h : Five G)
    (u : good f [a,e,e,a,B,B]) : good f [a] := by
  have p0 : good f [a,e,d,c,b] :=
    orbitNorm r h [a] 4
  have p1 : good f [a,b,c,d,e] :=
    orbitNorm r h [a] 1
  have p2 : good f [a,a,b,C,C,b] :=
    turn r 1 0 1 u
  have p3 : good f [a,a,e,d,C,B] :=
    turn r 3 1 0
      (paste r 3
        (turn r 0 0 5
      (paste r 2 p1
        (turn r 0 0 1 p2) rfl)) (orbitNorm r h [c] 0) rfl)
  have p4 : good f [a,a,e,D,e] :=
    turn r 3 0 4 (paste r 3 p0 (turn r 0 0 1 p3) rfl)
  have p5 : good f [a,a,B,C,b] :=
    turn r 1 1 0
      (paste r 3
        (turn r 0 0 1
      (paste r 4
        (turn r 0 0 7
      (paste r 1
        (turn r 4 0 2 p2)
        (turn r 1 0 4 p4) rfl)) (orbitNorm r h [B] 0) rfl)) (orbitNorm r h [e] 0) rfl)
  have p6 : good f [a,b,a,e] :=
    turn r 4 1 2 (paste r 3 (turn r 2 1 1 p4) (turn r 0 0 1 p5) rfl)
  have p7 : good f [a,b,d,E] :=
    turn r 4 1 2 (paste r 3 (turn r 0 0 1 p3) (turn r 4 0 1 p6) rfl)
  have p8 : good f [a,a,E,B] :=
    turn r 3 0 2
      (paste r 3
        (turn r 0 0 4
      (paste r 2
        (turn r 2 1 1 p4)
        (turn r 2 0 2 p7) rfl)) (orbitNorm r h [C] 0) rfl)
  have p9 : good f [a,a,e,D] :=
    turn r 1 0 3 (paste r 3 (turn r 0 0 5 p3) (turn r 0 0 3 p8) rfl)
  have p10 : good f [a] :=
    turn r 1 0 0 (paste r 4 p4 p9 rfl)
  exact p10

/-- A collision at inputs b and c is equivalent to a split of b c⁻¹. -/
def polynomial (x y : G) : G := y⁻¹ * x * y ^ 2

theorem collision_iff (x b c : G) :
    polynomial x b = polynomial x c ↔
      (b * c⁻¹) * cj (b * c⁻¹) c⁻¹ = cj (b * c⁻¹) x := by
  rw [← mul_inv_eq_one, ← mul_inv_eq_one (a := b * c⁻¹ * _)]
  have eq : b * c⁻¹ * cj (b * c⁻¹) c⁻¹ * (cj (b * c⁻¹) x)⁻¹ =
      cj (polynomial x b * (polynomial x c)⁻¹) (b⁻¹ * x) := by
    simp only [polynomial,cj,pow_two]
    group
  rw [eq]
  have iff (v w : G) : v = 1 ↔ cj v w = 1 := by
    refine ⟨fun p ↦ by simp [p,cj], fun p ↦ ?_⟩
    calc
      v = cj (cj v w) w⁻¹ := by unfold cj; group
      _ = 1 := by rw [p]; simp [cj]
  exact iff _ _

private theorem inverse_four (h : Five G) (u : G) : u ^ 4 = u⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ]
  exact h u

private theorem fixed (h : Five G) (x u : G)
    (eq0 : polynomial x (cj x u) = polynomial x (cj x u⁻¹)) :
    cj x u = x := by
  let y := cj x u
  let z := cj x u⁻¹
  have H : good (values x u) [B,a,b,b,E,E,A,e] := by
    simp only [good,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      values,inverse_four h]
    simpa only [polynomial,pow_two,inv_inv,mul_inv_rev,mul_assoc] using mul_inv_eq_one.mpr eq0
  have K := reflect (rules h x u) h H
  simp only [good,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    values,inverse_four h] at K
  let d := y * x⁻¹
  have J : z = d⁻¹ * x := by
    change x * (y⁻¹ * (x * z⁻¹)) = 1 at K
    rw [← mul_assoc, ← mul_assoc, mul_inv_eq_one] at K
    rw [← K]
    unfold d
    group
  have p : polynomial x (d * x) = polynomial x (d⁻¹ * x) := by
    rw [← J, show d * x = y by simp [d]]
    exact eq0
  have v : good (values d x) [a,e,e,a,B,B] := by
    simp only [good,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      values,inverse_four h]
    calc
      _ = cj (polynomial x (d * x) * (polynomial x (d⁻¹ * x))⁻¹) (cj d x)⁻¹ := by
        simp only [polynomial,cj,pow_two]
        group
      _ = 1 := by rw [p,mul_inv_cancel]; simp [cj]
  have w := vanish (rules h d x) h v
  simp only [good,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    values] at w
  exact mul_inv_eq_one.mp w

/-- Opposite positions in one conjugation orbit can coincide under the polynomial
only if the original pair commutes. -/
theorem opposite_iff (h : Five G) (x u : G) :
    polynomial x (cj x u) = polynomial x (cj x u⁻¹) ↔ Commute x u := by
  constructor
  · intro p
    have q := fixed h x u p
    unfold cj at q
    exact show x * u = u * x by
      calc
        _ = u * (u⁻¹ * x * u) := by group
        _ = _ := by rw [q]
  · intro p
    rw [Triangle.cj_fix p, Triangle.cj_fix p.inv_right]

private theorem action (x u v : G) : cj x (u * v) = cj (cj x u) v := by
  unfold cj
  group

private theorem equivariant {x s : G} (h : Commute x s) (y : G) :
    polynomial x (cj y s) = cj (polynomial x y) s := by
  calc
    _ = polynomial (cj x s) (cj y s) := by rw [Triangle.cj_fix h]
    _ = _ := by simp only [polynomial,cj,pow_two]; group

/-- One may independently conjugate the two outputs by arbitrary elements of C(x). -/
theorem shifted_iff (h : Five G) {x r s : G} (u : G) (hr : Commute x r) (hs : Commute x s) :
    cj (polynomial x (cj x u)) s = cj (polynomial x (cj x u⁻¹)) r ↔ Commute x u := by
  have eq := opposite_iff h x (r⁻¹ * u * s)
  rw [action, action x r⁻¹, Triangle.cj_fix hr.inv_right,
    mul_inv_rev, mul_inv_rev, inv_inv, action x s⁻¹, Triangle.cj_fix hs.inv_right,
    action x u⁻¹, equivariant hs, equivariant hr] at eq
  rw [eq]
  refine ⟨fun p ↦ ?_, fun p ↦ (hr.inv_right.mul_right p).mul_right hs⟩
  have q := (hr.mul_right p).mul_right hs.inv_right
  rwa [show r * (r⁻¹ * u * s) * s⁻¹ = u by group] at q

/-- A single subgroup membership in the ordinary free Burnside group suffices for
injectivity on every exponent-five group. -/
theorem injective_of_mem (h : Five G)
    (hy : Free.y ∈ Subgroup.closure ({Free.x, polynomial Free.x Free.y} : Set Free.B))
    (x : G) : Function.Injective (polynomial x) := by
  intro b c e
  have eq : Set.EqOn (Free.lift h x b) (Free.lift h x c)
      (Subgroup.closure ({Free.x, polynomial Free.x Free.y} : Set Free.B) : Set Free.B) := by
    apply MonoidHom.eqOn_closure
    intro w hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · simp
    · simpa only [polynomial,map_mul,map_inv,map_pow,Free.lift_x,Free.lift_y] using e
  simpa using eq hy

/-- The same membership rules out every nontrivial split by two conjugators. -/
theorem trivial_of_mem (h : Five G)
    (hy : Free.y ∈ Subgroup.closure ({Free.x, polynomial Free.x Free.y} : Set Free.B))
    (a r s : G) (eq : cj a r * cj a s = a) : a = 1 := by
  let c := (s * r⁻¹)⁻¹
  have split : a * cj a c⁻¹ = cj a r⁻¹ := by
    calc
      _ = cj (cj a r * cj a s) r⁻¹ := by unfold cj c; group
      _ = _ := by rw [eq]
  have same : polynomial r⁻¹ (a * c) = polynomial r⁻¹ c := by
    rw [collision_iff, mul_inv_cancel_right]
    exact split
  exact mul_right_cancel ((injective_of_mem h hy _ same).trans (one_mul c).symm)

/-- For every x the polynomial detects the centralizer of x exactly. -/
theorem centralizer_iff (h : Five G) (x u : G) :
    Commute x (polynomial x u) ↔ Commute x u := by
  constructor
  · intro p
    have r := rules h x u
    have eq : good (values x u) [a,b,E,B] := by
      simp only [good,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
        values,inverse_four h]
      calc
        _ = x * polynomial x u * (polynomial x u * x)⁻¹ := by
          simp only [polynomial,cj,pow_two]
          group
        _ = 1 := mul_inv_eq_one.mpr p.eq
    -- Replace de by ec in abcde. Replace be by ab and ad by ea in becad.
    have norm₁ : good (values x u) [a,b,c,d,e] := orbitNorm r h [a] 1
    have norm₂ : good (values x u) [b,e,c,a,d] := orbitNorm r h [b] 3
    have l : good (values x u) [a,b,c,e,c] :=
      paste r 2 (turn r 0 0 3 norm₁) (turn r 3 0 0 eq) rfl
    have m : good (values x u) [c,a,d,a,b] :=
      paste r 2 norm₂ (turn r 0 1 0 eq) rfl
    have n : good (values x u) [a,b,c,e,a] :=
      paste r 2 (turn r 0 0 1 m) (turn r 4 1 0 eq) rfl
    have q : good (values x u) [c,A] := paste r 4 l n rfl
    simp only [good,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      values,mul_inv_eq_one] at q
    have v : Commute x (u ^ 2) := by
      calc
        _ = u ^ 2 * cj x (u ^ 2) := by unfold cj; group
        _ = _ := by rw [q]
    have w := v.pow_right 3
    rwa [← pow_mul, show 2 * 3 = 5 + 1 by rfl, pow_succ, h, one_mul] at w
  · intro p
    unfold polynomial
    exact (p.inv_right.mul_right (Commute.refl x)).mul_right (p.pow_right 2)

end Burnside5.Burnside.Opposite
