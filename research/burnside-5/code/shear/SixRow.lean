-- codex-8e3d, #107. Two palindromes on a twice-adjacent marking.
import Burnside5.Core.Mid
import Burnside5.Core.Weighted

namespace Burnside5.Burnside.SixRow
open Subgroup
variable {G : Type*} [Group G]

def seed (p q : G) := q⁻¹ * p * q⁻¹

theorem center (five : Five G) (p q : G) :
    p * q * p = cj (seed p q) q⁻¹ * cj (seed p q) q := by
  have e : q^3 = (q^2)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact five q)
  calc
    _ = q * seed p q * q^3 * seed p q * q := by unfold seed; group
    _ = _ := by rw [e]; unfold cj; group

theorem finite_of_commute (five : Five G) (p q : G) (h : Commute (p*q*p) (seed p q)) :
    Finite (closure ({p,q} : Set G)) := by
  rw [center five] at h
  have h4 : q^4 = q⁻¹ := by rw [show (4:ℕ) = 2*2 from rfl, pow_mul, fourth five]
  have fin : Finite (closure ({seed p q,q} : Set G)) := by
    apply Fibonacci.finite_of_centered_product five
    rw [h4]
    exact h.symm
  let L := closure ({seed p q,q} : Set G)
  have hq : q ∈ L := subset_closure (by simp)
  have hs : seed p q ∈ L := subset_closure (by simp)
  have hp : p ∈ L := by
    rw [show p = q * seed p q * q by unfold seed; group]
    exact L.mul_mem (L.mul_mem hq hs) hq
  have le : closure ({p,q} : Set G) ≤ L :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hp,hq⟩)
  exact Finite.of_injective _ (Subgroup.inclusion_injective le)

def test (x y : G) : Prop :=
  let p := cj y (cj y x)
  Commute (p * y * p) (seed p y)

theorem finite_of_test (five : Five G) (x y : G) (h : test x y) :
    Finite (closure ({x,y} : Set G)) := by
  rw [Set.pair_comm]
  apply (Single.adjacent five y x).mp
  apply (Single.adjacent five y (cj y x)).mp
  rw [Set.pair_comm]
  exact finite_of_commute five _ _ h

open PC

private def w₀ : W := [2,5]
private def shift (w : W) := (pcMul w [2]).drop 1
private def w₁ := shift w₀
private def w₂ := shift w₁

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 32768 in
theorem products :
    entry 2 1 = [3] ∧ entry 3 2 = [5] ∧
    pcMul w₀ [2] = 2 :: w₁ ∧ pcMul w₁ [2] = 2 :: w₂ ∧
    pcMul w₁ (pcMul w₂ w₀) = pcMul (pcMul w₂ w₀) w₁ := by decide +kernel

theorem finite_mark (five : Five G) {g : ℕ → G} (m : Matches g entry) :
    test (g 1) (g 2) := by
  obtain ⟨p,q,a,b,d⟩ := products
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
  let u := value g w₀
  let y := g 2
  have h : Commute (cj u y) (cj (cj u y) y * u) := by
    have e := congrArg (value g) d
    rw [pcMul_ok five m,pcMul_ok five m,pcMul_ok five m,pcMul_ok five m,
      move _ _ b,move _ _ a] at e
    exact e
  have z : seed (cj y (cj y (g 1))) y = u⁻¹ := by
    simp only [u,w₀,vcons,show value g [] = 1 from rfl,mul_one,← q',← p',y,seed,cm,cj]
    group
  change Commute (cj y (cj y (g 1)) * y * cj y (cj y (g 1))) (seed _ y)
  rw [center five,z]
  have e := congrArg (fun t => y * t * y⁻¹) h.inv_left.inv_right.symm.eq
  change _ * _ = _ * _
  simp only [cj, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at e ⊢
  exact e

def letters := "XYxYXyxYXYxYXyxyXYxYXyxyXYxyXyxyXYxyXyxYXYxyXyxY"
def word (x y : G) := (letters.toList.map (Short.letter x y)).prod

theorem spelling : letters.toList.length = 48 ∧
    Short.valid (letters.toList ++ letters.toList) = true := by
  constructor <;> rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem expansion (x y : G) : word x y =
    cm (cj y (cj y x) * y * cj y (cj y x)) (seed (cj y (cj y x)) y) := by
  have e : word x y = List.prod
    [x⁻¹,y⁻¹,x,y⁻¹,x⁻¹,y,x,y⁻¹,x⁻¹,y⁻¹,x,y⁻¹,x⁻¹,y,x,y,
     x⁻¹,y⁻¹,x,y⁻¹,x⁻¹,y,x,y,x⁻¹,y⁻¹,x,y,x⁻¹,y,x,y,
     x⁻¹,y⁻¹,x,y,x⁻¹,y,x,y⁻¹,x⁻¹,y⁻¹,x,y,x⁻¹,y,x,y⁻¹] := by rfl
  rw [e]
  simp only [List.prod_cons,List.prod_nil,cm,seed,cj,mul_inv_rev,inv_inv,mul_one,mul_assoc]

theorem naturality {H : Type*} [Group H] (f : G →* H) (x y : G) :
    f (word x y) = word (f x) (f y) := by
  rw [expansion,expansion]
  simp only [seed,cj,cm,map_inv,map_mul]

theorem test_iff (x y : G) : test x y ↔ word x y = 1 := by
  rw [expansion,Triangle.cm_one_iff]
  rfl

variable {H : Type} [Group H]

private theorem finite_word [Finite H] (five : Five H) (x y : H) : word x y = 1 := by
  obtain ⟨g,rfl,rfl,_,_,m⟩ := PC.Good.of_finite PC.step H five x y
  exact (test_iff _ _).mp (finite_mark five m)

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
    exact finite_of_test five x y ((test_iff _ _).mpr e)

theorem marked_iff (five : Five H) (x y : H) :
    Finite (closure ({x,y} : Set H)) ↔ test x y :=
  (pair_iff five x y).trans (test_iff x y).symm

#print axioms center
#print axioms finite_of_test
#print axioms products
#print axioms finite_mark
#print axioms spelling
#print axioms expansion
#print axioms pair_iff
#print axioms marked_iff

end Burnside5.Burnside.SixRow
