-- burnside-5/Burnside5/Core/DiagonalRow.lean
import Burnside5.Core.BalancedRows

namespace Burnside5.Burnside.DiagonalRow
open Subgroup

private def fifth : PC.W := PC.entry 5 3
private def eighth : PC.W := [22,22,26,27,27,28,30,30,31,31,31,32,32,32,32,33,34,34,34,34]

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 16384 in
theorem products :
    PC.entry 2 1 = [3] ∧ PC.entry 3 2 = [5] ∧
    PC.pcMul fifth [5] = 5 :: PC.pcMul fifth eighth ∧
    PC.pcMul eighth [5] = 5 :: eighth ∧
    PC.pcMul fifth eighth = PC.pcMul eighth fifth := by decide +kernel

variable {G : Type*} [Group G]

/-- At the third stage of (a,b) ↦ ([a,b],a), the next commutator is central
in the stage group whenever the original pair generates a finite group. -/
theorem finite_stage {D : Type} [Group D] [Finite D] (h : Five D) (y x : D) :
    let p := cm y x
    let q := cm p y
    let e := cm q p
    let f := cm e q
    Commute f q ∧ Commute e f := by
  obtain ⟨g,rfl,rfl,_,_,m⟩ := PC.Good.of_finite PC.step D h x y
  obtain ⟨a,b,c,d,e⟩ := products
  have one : PC.value g [5] = g 5 := by simp [PC.value]
  have p := m 2 1 (by decide)
  have q := m 3 2 (by decide)
  rw [a,PC.vcons,show PC.value g [] = 1 from rfl, mul_one] at p
  rw [b,PC.vcons,show PC.value g [] = 1 from rfl, mul_one] at q
  have z : cm (g 5) (g 3) = PC.value g fifth := m 5 3 (by decide)
  have t : cm (PC.value g fifth) (g 5) = PC.value g eighth := by
    have r := congrArg (PC.value g) c
    rw [PC.vcons,PC.pcMul_ok h m,PC.pcMul_ok h m,one] at r
    unfold cm cj
    rw [mul_assoc (g 5)⁻¹,r]
    group
  have qf := congrArg (PC.value g) d
  rw [PC.vcons,PC.pcMul_ok h m,one] at qf
  have ef := congrArg (PC.value g) e
  rw [PC.pcMul_ok h m,PC.pcMul_ok h m] at ef
  simp only [p,q,z,t]
  exact ⟨qf,ef⟩

private theorem next (h : Five G) (a b : G) :
    Finite (closure ({cm a b,a} : Set G)) ↔ Finite (closure ({a,b} : Set G)) := by
  have r : closure ({cm a b,a} : Set G) = closure ({a,cj a b} : Set G) :=
    Fibonacci.stage_succ a b 0
  rw [r,Single.adjacent h]

private theorem linear (e q : G) (u : Commute (cm e q) q) (i : ℕ) :
    cj e (q^i) = e*(cm e q)^i := by
  induction i with
  | zero => simp [cj]
  | succ i ih =>
    have w : cj e (q^(i+1)) = cj (cj e (q^i)) q := by rw [pow_succ]; unfold cj; group
    have v : cj e q = e*cm e q := by unfold cm; group
    rw [w,ih,show cj (e*(cm e q)^i) q = cj e q * (cm e q)^i by
      unfold cj
      rw [mul_assoc q⁻¹ e, mul_assoc q⁻¹, mul_assoc e,(u.pow_left i).eq]
      group, v,pow_succ' (cm e q),mul_assoc]

private theorem weighted (h : Five G) (e q : G)
    (u : Commute (cm e q) q) (v : Commute e (cm e q))
    (i j r s : ℕ) (balance : (i*r+j*s)%5 = 0) :
    (cj e (q^i))^r * (cj e (q^j))^s = e^(r+s) := by
  rw [linear e q u,linear e q u,(v.pow_right i).mul_pow,(v.pow_right j).mul_pow,
    ← pow_mul,← pow_mul,mul_assoc,← mul_assoc ((cm e q)^(i*r)),((v.pow_right (i*r)).pow_left s).symm.eq,
    mul_assoc (e^s),← pow_add (cm e q),← mul_assoc,← pow_add]
  have rr : i*r+j*s = 5*((i*r+j*s)/5) := by
    have a := Nat.mod_add_div (i*r+j*s) 5
    rw [balance,zero_add] at a
    exact a.symm
  rw [rr,pow_mul,h,one_pow,mul_one]

/-- The implication needed for a positive certificate uses no native decisions. -/
theorem finite_of_product (h : Five G) (y x : G) (i j r s : ℕ)
    (hi : i%5 ≠ 0) (hj : j%5 ≠ 0) (ne : i%5 ≠ j%5)
    (hr : r%5 ≠ 0) (hs : s%5 ≠ 0) (balance : (i*r+j*s)%5 = 0) :
    let p := cm y x
    let q := cm p y
    let e := cm q p
    (cj e (q^i))^r * (cj e (q^j))^s = e^(r+s) → Finite (closure ({y,x} : Set G)) := by
  intro p q e z
  have f := BalancedRows.finite_of_eq h e q i j r s hi hj ne hr hs balance z
  exact (next h y x).mp ((next h p y).mp ((next h q p).mp f))

theorem product_iff {D : Type} [Group D] (h : Five D) (y x : D) (i j r s : ℕ)
    (hi : i%5 ≠ 0) (hj : j%5 ≠ 0) (ne : i%5 ≠ j%5)
    (hr : r%5 ≠ 0) (hs : s%5 ≠ 0) (balance : (i*r+j*s)%5 = 0) :
    Finite (closure ({y,x} : Set D)) ↔
      let p := cm y x
      let q := cm p y
      let e := cm q p
      (cj e (q^i))^r * (cj e (q^j))^s = e^(r+s) := by
  constructor
  · intro f
    let L := closure ({y,x} : Set D)
    let a : L := ⟨y,subset_closure (by simp)⟩
    let b : L := ⟨x,subset_closure (by simp)⟩
    have hL : Five L := fun w => Subtype.ext (h w.val)
    obtain ⟨u,v⟩ := finite_stage hL a b
    exact congrArg Subtype.val (weighted hL _ _ u v i j r s balance)
  · exact finite_of_product h y x i j r s hi hj ne hr hs balance

theorem square_iff {D : Type} [Group D] (h : Five D) (y x : D) :
    Finite (closure ({y,x} : Set D)) ↔
      let p := cm y x
      let q := cm p y
      let e := cm q p
      cj e q * cj e q⁻¹ = e^2 := by
  have b := product_iff h y x 1 4 1 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have f (w : D) : w^4 = w⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ];exact h _)
  simpa only [pow_one,f] using b

theorem second_iff {D : Type} [Group D] (h : Five D) (y x : D) :
    Finite (closure ({y,x} : Set D)) ↔
      let p := cm y x
      let q := cm p y
      let e := cm q p
      cm (cm e q) q = 1 := by
  let p := cm y x
  let q := cm p y
  let e := cm q p
  constructor
  · intro f
    let L := closure ({y,x} : Set D)
    let a : L := ⟨y,subset_closure (by simp)⟩
    let b : L := ⟨x,subset_closure (by simp)⟩
    have hL : Five L := fun w => Subtype.ext (h w.val)
    obtain ⟨u,_⟩ := finite_stage hL a b
    exact congrArg Subtype.val (Triangle.cm_one_iff.mpr u)
  · intro E
    have f := Engel.finite_of_zero (x := e) (y := q) (n := 2) h E
    exact (next h y x).mp ((next h p y).mp ((next h q p).mp f))

end Burnside5.Burnside.DiagonalRow
