-- codex-8e3d, #99. Two midpoint steps and their weighted row.
import Burnside5.Core.Mid
import Burnside5.Core.Weighted

namespace Burnside5.Burnside.Midpoint
variable {G : Type*} [Group G]

def swing (i j h : G) := mid (i*h*j) (i⁻¹*h*j⁻¹)
def edge (a b : G) := mid (a*b) (a⁻¹*b⁻¹)
def step (y h : G) := swing y y⁻¹ h

private theorem characterize (five : Five G) (a b p : G) :
    mid a b = p ↔ p * a⁻¹ * p = b := by
  have e : mid a b * a⁻¹ * mid a b = b := by
    calc
      _ = ((a*b⁻¹)^2)^2*a := by unfold mid; group
      _ = _ := by rw [fourth five]; group
  refine ⟨fun h => h ▸ e, fun h => ?_⟩
  apply mul_right_cancel (b := a⁻¹)
  apply sq_root five
  simp only [pow_two, ← mul_assoc, e, h]

/-- Changing the right sign gives the inverse even without an involution. -/
theorem reverse (five : Five G) (i j h p : G) :
    swing i j h = p ↔ swing i j⁻¹ p = h := by
  rw [swing, swing, characterize five, characterize five, inv_inv]
  constructor
  · intro e
    calc
      _ = h * (i*p*j⁻¹)⁻¹ * (i * (i⁻¹*h*j⁻¹) * j) := by group
      _ = _ := by rw [← e]; group
  · intro e
    calc
      _ = p * (i*h*j)⁻¹ * (i * (i⁻¹*p*j) * j⁻¹) := by group
      _ = _ := by rw [← e]; group

theorem fixed (five : Five G) (σ : G →* G) {i j h : G}
    (hi : σ i = i⁻¹) (hj : σ j = j⁻¹) (hh : σ h = h) :
    σ (swing i j h) = swing i j h := by
  unfold swing
  conv_rhs => rw [mid_swap five]
  simp only [mid, map_mul, map_inv, map_pow, hi, hj, hh, inv_inv]

theorem displacement (i j h : G) : swing i j h = h * edge (cj i h) j := by
  unfold swing edge mid cj
  simp only [pow_two]
  group

/-- Two steps return h precisely at a collision of two increments. -/
theorem return_iff (five : Five G) (y h : G) :
    step y (step (y^2) h) = h ↔
      edge (cj y h) y = edge ((cj y h)^2) (y^2)⁻¹ := by
  rw [step, reverse five, inv_inv, step, displacement, displacement,
    show cj (y^2) h = (cj y h)^2 by unfold cj; simp only [pow_two]; group, mul_right_inj]

def rel (a b : G) :=
  a⁻¹ * b^2 * a^2 * b^2 * a^2 * (b^2)⁻¹ * a * b⁻¹ * a * b⁻¹

private theorem short_edge (five : Five G) (a b : G) :
    edge (a^2) (b^2)⁻¹ = a^2 * b * a⁻¹ * b * a⁻¹ * (b^2)⁻¹ := by
  have f : ((b^2)⁻¹)^2 = b := by rw [inv_pow, fourth five, inv_inv]
  calc
    _ = a^2 * ((b^2)⁻¹)^2 * (a^2)^2 * ((b^2)⁻¹)^2 * (a^2)^2 * (b^2)⁻¹ := by
      unfold edge mid
      simp only [pow_two, mul_inv_rev, inv_inv, mul_assoc]
    _ = _ := by rw [f, fourth five]

theorem edge_iff (five : Five G) (a b : G) :
    edge a b = edge (a^2) (b^2)⁻¹ ↔ rel a b = 1 := by
  rw [short_edge five, ← mul_inv_eq_one]
  have e : edge a b * (a^2 * b * a⁻¹ * b * a⁻¹ * (b^2)⁻¹)⁻¹ =
      a^2 * rel a b * (a^2)⁻¹ := by
    calc
      _ = a * b^2 * a^2 * b^2 * a^2 * (b^2*b) * a * b⁻¹ * a * b⁻¹ * (a^2)⁻¹ := by
        unfold edge mid
        simp only [pow_two, mul_inv_rev, inv_inv, mul_assoc]
      _ = _ := by
        rw [show b^2*b = (b^2)⁻¹ from eq_inv_of_mul_eq_one_left (by
          rw [← pow_succ,← pow_add]; exact five b)]
        unfold rel
        group
  rw [e, mul_inv_eq_one, mul_eq_left]

def row (z b : G) (i : ℕ) := b^i * z * (b^i)⁻¹

private theorem norm (five : Five G) (z b : G) :
    z * row z b 2 * row z b 4 * row z b 1 * row z b 3 = 1 := by
  have e : z * row z b 2 * row z b 4 * row z b 6 * row z b 8 =
      (z*b^2)^5 * (b^5 * b^5)⁻¹ := by
    unfold row
    rw [show (z*b^2)^5 = z*b^2*z*b^2*z*b^2*z*b^2*z*b^2 by
      simp only [pow_succ,pow_zero,one_mul,mul_assoc]]
    group
  rw [show (6:ℕ)=5+1 by decide, show (8:ℕ)=5+3 by decide] at e
  unfold row at *
  rw [pow_add b 5 1,pow_add b 5 3,five,five,one_mul,one_mul,one_mul,one_mul,inv_one] at e
  exact e

private theorem change_mark (five : Five G) (z b : G) :
    rel (z*b^2) b =
      (b^2)⁻¹ * (z⁻¹ * row z b 2 * row z b 4 * row z b 3 * z^2 * row z b 1) * b^2 := by
  unfold row rel
  have f : b^4 = b⁻¹ := by rw [show (4:ℕ) = 2*2 from rfl, pow_mul, fourth five]
  calc
    _ = (b^2)⁻¹*z⁻¹*b^2*z*b^2*z*b^4*z*b^2*z^2*b*z*b := by
      simp only [pow_succ,pow_zero,one_mul, mul_inv_rev, mul_assoc]
      group
    _ = (b^2)⁻¹*z⁻¹*b^2*z*b^2*z*b⁻¹*z*(b^3)⁻¹*z^2*b*z*b := by
      rw [f, show b^3 = (b^2)⁻¹ from eq_inv_of_mul_eq_one_left (by
        rw [← pow_add]; exact five b), inv_inv]
    _ = _ := by group

/-- A collision with slope (2,-2) is exactly one weighted commutation. -/
theorem row_iff (five : Five G) (a b : G) :
    rel a b = 1 ↔
      let z := a * (b^2)⁻¹
      Commute (row z b 1) (row z b 3 * z^2) := by
  let z := a * (b^2)⁻¹
  have m := change_mark five z b
  rw [show z*b^2=a by unfold z; group] at m
  have e : row z b 2 * row z b 4 =
      z⁻¹ * (row z b 3)⁻¹ * (row z b 1)⁻¹ := by
    calc
      _ = z⁻¹ * (z * row z b 2 * row z b 4 * row z b 1 * row z b 3) *
          (row z b 3)⁻¹ * (row z b 1)⁻¹ := by group
      _ = _ := by rw [norm five]; group
  have d : z⁻¹ * (z⁻¹ * (row z b 3)⁻¹ * (row z b 1)⁻¹) * row z b 3 * z^2 *
      row z b 1 = (row z b 1 * (row z b 3 * z^2))⁻¹ *
        ((row z b 3 * z^2) * row z b 1) := by group
  rw [m, mul_assoc z⁻¹ (row z b 2), e, d, mul_assoc, inv_mul_eq_one, eq_comm (a := b^2), mul_eq_right,
    inv_mul_eq_one]
  rfl

open PC

private def w₀ : W := [2,5]
private def shift (w : W) := (pcMul w [2]).drop 1
private def w₁ := shift w₀
private def w₂ := shift w₁
private def w₃ := shift w₂
private def target := pcMul (pcMul w₃ w₃) w₀

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 32768 in
theorem products :
    entry 2 1 = [3] ∧ entry 3 2 = [5] ∧
    pcMul w₀ [2] = 2 :: w₁ ∧ pcMul w₁ [2] = 2 :: w₂ ∧ pcMul w₂ [2] = 2 :: w₃ ∧
    pcMul w₂ target = pcMul target w₂ := by decide +kernel

theorem finite_mark (five : Five G) {g : ℕ → G} (m : Matches g entry) :
    step (g 2) (step ((g 2)^2) (cj (g 2) (g 1))) = cj (g 2) (g 1) := by
  obtain ⟨p,q,a,b,c,d⟩ := products
  have p' := m 2 1 (by decide)
  have q' := m 3 2 (by decide)
  rw [p,vcons,show value g [] = 1 from rfl,mul_one] at p'
  rw [q,vcons,show value g [] = 1 from rfl,mul_one] at q'
  have move (v w : W) (e : pcMul v [2] = 2 :: w) :
      value g w = cj (value g v) (g 2) := by
    have h := congrArg (value g) e
    rw [pcMul_ok five m, vcons, vcons, show value g [] = 1 from rfl, mul_one] at h
    unfold cj
    rw [mul_assoc, h, inv_mul_cancel_left]
  have eq := congrArg (value g) d
  rw [pcMul_ok five m,pcMul_ok five m,target,pcMul_ok five m,pcMul_ok five m,
    move _ _ c,move _ _ b,move _ _ a] at eq
  let y := g 2
  let u := value g w₀
  have e : Commute (cj u (y^2)) ((cj u (y^3))^2*u) := by
    change cj u (y^2) * ((cj u (y^3))^2*u) = _ * cj u (y^2)
    rw [show cj u (y^2) = cj (cj u y) y by simp only [cj,pow_succ,pow_zero,one_mul,mul_inv_rev,mul_assoc],
        show cj u (y^3) = cj (cj (cj u y) y) y by simp only [cj,pow_succ,pow_zero,one_mul,mul_inv_rev,mul_assoc], pow_two (cj _ _)]
    exact eq
  rw [return_iff five,edge_iff five,row_iff five]
  have z : cj y (cj y (g 1)) * (y^2)⁻¹ = y*u⁻¹*y⁻¹ := by
    simp only [u,w₀,vcons,show value g [] = 1 from rfl,mul_one,← q',← p',y,cm,cj]
    group
  change Commute (row (cj y (cj y (g 1)) * (y^2)⁻¹) y 1)
    (row (cj y (cj y (g 1)) * (y^2)⁻¹) y 3 * (cj y (cj y (g 1)) * (y^2)⁻¹)^2)
  rw [z]
  have a₁ : row (y*u⁻¹*y⁻¹) y 1 = y^4*(cj u (y^2))⁻¹*(y^4)⁻¹ := by
    unfold row cj
    group
  have a₂ : row (y*u⁻¹*y⁻¹) y 3 * (y*u⁻¹*y⁻¹)^2 =
      y^4*((cj u (y^3))^2*u)⁻¹*(y^4)⁻¹ := by
    unfold row cj
    rw [pow_two (y*u⁻¹*y⁻¹),pow_two ((y^3)⁻¹*u*y^3)]
    group
  rw [a₁,a₂]
  have back := congrArg (fun t => y^4*t*(y^4)⁻¹) e.inv_left.inv_right.eq
  simp only [Commute, SemiconjBy, mul_assoc, inv_mul_cancel_left]
  simpa only [mul_assoc] using back

open Subgroup

theorem finite_of_rel (five : Five G) {a b : G} (h : rel a b = 1) :
    Finite (closure ({a,b} : Set G)) := by
  let z := a * (b^2)⁻¹
  let p := row z b 1
  have t : Commute p ((cj p (b^3))^1 * (cj p (b^1))^2) := by
    have d : b^3 = (b^2)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact five b)
    rw [pow_one, pow_one, show cj p b = z by unfold p row cj; rw [pow_one]; group,
      show cj p (b^3) = row z b 3 by
        conv_lhs => rw [d]
        unfold p row cj
        rw [pow_one]
        group]
    exact (row_iff five a b).mp h
  have f := Fibonacci.weighted_finite five p b 3 1 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) t
  let L := closure ({p,b} : Set G)
  have hp : p ∈ L := subset_closure (by simp)
  have hb : b ∈ L := subset_closure (by simp)
  have ha : a ∈ L := by
    rw [show a = b⁻¹*p*b*b^2 by unfold p row z; rw [pow_one]; group]
    exact L.mul_mem (L.mul_mem (L.mul_mem (L.inv_mem hb) hp) hb) (L.pow_mem hb 2)
  have le : closure ({a,b} : Set G) ≤ L :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨ha,hb⟩)
  exact Finite.of_injective _ (Subgroup.inclusion_injective le)

/-- One return forces a finite pair at every input. -/
theorem finite_of_return (five : Five G) {y h : G} (e : step y (step (y^2) h) = h) :
    Finite (closure ({y,h} : Set G)) := by
  apply (Single.adjacent five y h).mp
  rw [Set.pair_comm]
  exact finite_of_rel five ((edge_iff five _ _).mp ((return_iff five _ _).mp e))

def letters := "XYxYXyxyyXYxyyXyxyyXYxyyXyxYYXYxyXyxYXYxyXyxY"
def word (x y : G) := (letters.toList.map (Short.letter x y)).prod

theorem spelling : letters.toList.length = 45 ∧
    Short.valid (letters.toList ++ letters.toList) = true := by
  constructor <;> rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem expansion (x y : G) : word x y = rel (cj y (cj y x)) y := by
  have e : word x y = List.prod
    [x⁻¹,y⁻¹,x,y⁻¹,x⁻¹,y,x,y,y,x⁻¹,y⁻¹,x,y,y,x⁻¹,y,x,y,y,x⁻¹,y⁻¹,x,y,
     y,x⁻¹,y,x,y⁻¹,y⁻¹,x⁻¹,y⁻¹,x,y,x⁻¹,y,x,y⁻¹,x⁻¹,y⁻¹,x,y,x⁻¹,y,x,y⁻¹] := by rfl
  rw [e]
  simp only [List.prod_cons,List.prod_nil,rel,cj,pow_two,mul_inv_rev,inv_inv,mul_assoc]
  group

theorem naturality {H : Type*} [Group H] (f : G →* H) (x y : G) :
    f (word x y) = word (f x) (f y) := by
  rw [expansion,expansion]
  simp only [rel,cj,map_inv,map_mul,map_pow]

theorem test (five : Five G) (x y : G) :
    step y (step (y^2) (cj y x)) = cj y x ↔ word x y = 1 := by
  rw [expansion,return_iff five,edge_iff five]

variable {H : Type} [Group H]

private theorem finite_word [Finite H] (five : Five H) (x y : H) : word x y = 1 := by
  obtain ⟨g,rfl,rfl,_,_,m⟩ := PC.Good.of_finite PC.step H five x y
  exact (test five _ _).mp (finite_mark five m)

theorem pair_iff (five : Five H) (x y : H) :
    Finite (closure ({x,y} : Set H)) ↔ word x y = 1 := by
  constructor
  · intro fin
    let L := closure ({x,y} : Set H)
    let X : L := ⟨x,subset_closure (by simp)⟩
    let Y : L := ⟨y,subset_closure (by simp)⟩
    have e := congrArg L.subtype (finite_word (H := L) (fun u => Subtype.ext (five u.val)) X Y)
    rw [naturality,map_one] at e
    exact e
  · intro e
    rw [Set.pair_comm]
    exact (Single.adjacent five y x).mp (finite_of_return five ((test five x y).mpr e))

theorem return_pair_iff (five : Five H) (x y : H) :
    Finite (closure ({x,y} : Set H)) ↔ step y (step (y^2) (cj y x)) = cj y x :=
  (pair_iff five x y).trans (test five x y).symm

open Residual

/-- Returning every element of any one finite-index subgroup suffices. -/
theorem finite_of_subgroup (five : Five H) (x y : H)
    (L : Subgroup H) [L.FiniteIndex] (law : ∀ h ∈ L, step y (step (y^2) h) = h) :
    Finite (closure ({x,y} : Set H)) := by
  apply (Engel.iterate five x y 6).mp
  rw [Set.pair_comm]
  exact finite_of_return five (law _ (K_le L (Engel.deep_mem five x y le_rfl)))

theorem mem (five : Five H) (x y : H) : word x y ∈ K H := by
  apply mem_K_iff_normal.mpr
  intro N _ _
  let f := QuotientGroup.mk' N
  have hf := five_of_surjective five f (QuotientGroup.mk'_surjective N)
  have e := finite_word hf (f x) (f y)
  rw [← naturality] at e
  exact (QuotientGroup.eq_one_iff _).mp e

/-- The literal relator normally generates the finite residual internally. -/
theorem internal (five : Five H) {x y : H} (gen : closure ({x,y} : Set H) = ⊤) :
    normalClosure ({⟨word x y,mem five x y⟩} : Set (K H)) = ⊤ := by
  have : Group.FG H := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step five gen).1
  apply (JI.single_relation five _).mp
  let L := normalClosure ({word x y} : Set H)
  let f := QuotientGroup.mk' L
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective L
  have z : word (f x) (f y) = 1 := by
    rw [← naturality]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  have fin := (pair_iff (five_of_surjective five f sur) (f x) (f y)).mpr z
  rw [generated_of_surjective gen f sur] at fin
  exact Finite.of_surjective (⊤ : Subgroup (H ⧸ L)).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

open Power42

theorem finite_iff_list :
    Finite Free.B ↔ ∃ l : List (FreeGroup Bool),
      powers l = word (FreeGroup.of false) (FreeGroup.of true) := by
  have e : Finite Free.B ↔ word Free.x Free.y = 1 := by
    rw [← pair_iff Free.five,Free.generated]
    exact ⟨fun _ => inferInstance,fun _ => Finite.of_surjective (⊤ : Subgroup Free.B).subtype
      (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)⟩
  rw [e]
  change word (Free.π (FreeGroup.of false)) (Free.π (FreeGroup.of true)) = 1 ↔
    word (FreeGroup.of false) (FreeGroup.of true) ∈ finiteProducts (FreeGroup Bool)
  rw [← naturality,eq_relations]
  exact QuotientGroup.eq_one_iff _

#print axioms reverse
#print axioms fixed
#print axioms displacement
#print axioms return_iff
#print axioms edge_iff
#print axioms row_iff
#print axioms products
#print axioms finite_mark
#print axioms finite_of_return
#print axioms spelling
#print axioms expansion
#print axioms test
#print axioms pair_iff
#print axioms return_pair_iff
#print axioms finite_of_subgroup
#print axioms internal
#print axioms finite_iff_list
end Burnside5.Burnside.Midpoint
