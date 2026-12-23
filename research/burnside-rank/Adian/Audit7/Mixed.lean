import Audit7.Criterion

/- The fixed-point-free input is explicit. No claim is made here
   about existence of such a subgroup in a quotient of B(2,5). -/
namespace Wheel125.Mixed
open BurnsideFrontier Subgroup Mirror

variable {G H : Type*} [Group G] [Group H]

def FreeOn (N : Subgroup G) (x : G) : Prop :=
  ∀ a ∈ N, cj a x = a → a = 1

def bracket (a x : G) : G := a⁻¹ * cj a x

def loop (x y : G) (a : G) : List Bool → G
  | [] => a
  | b::t => loop x y (bracket a (if b then y else x)) t

def word (x y : G) := loop x y (bracket y x)

theorem step {N : Subgroup G} [N.Normal] {x a : G} (fx : FreeOn N x)
    (ha : a ∈ N) (hn : a ≠ 1) : bracket a x ∈ N ∧ bracket a x ≠ 1 := by
  constructor
  · have c := (inferInstance : N.Normal).conj_mem a ha x⁻¹
    rw [inv_inv] at c
    exact N.mul_mem (N.inv_mem ha) c
  · intro h
    exact hn (fx a ha (inv_mul_eq_one.mp h).symm)

theorem conjugate {N : Subgroup G} [N.Normal] {x : G} (fx : FreeOn N x) (n : G) :
    FreeOn N (cj x n) := by
  intro a ha he
  have hh : n*a*n⁻¹ = 1 := by
    apply fx _ ((inferInstance : N.Normal).conj_mem _ ha n)
    calc
      _ = n * cj a (cj x n) * n⁻¹ := by unfold cj; group
      _ = _ := by rw [he]
  calc
    _ = n⁻¹ * (n*a*n⁻¹) * n := by group
    _ = 1 := by rw [hh]; group

theorem start {N : Subgroup G} [N.Normal] {x n : G} (fx : FreeOn N x)
    (hn : n ∈ N) (hne : n ≠ 1) :
    bracket (cj x n) x ∈ N ∧ bracket (cj x n) x ≠ 1 := by
  have d := step fx hn hne
  have e := step fx (N.inv_mem d.1) (inv_ne_one.mpr d.2)
  have eq : bracket (cj x n) x = bracket (bracket n x)⁻¹ x := by
    unfold bracket cj
    group
  rwa [eq]

theorem loop_ne {N : Subgroup G} [N.Normal] {x y : G} (fx : FreeOn N x) (fy : FreeOn N y)
    (w : List Bool) (a : G) (ha : a ∈ N) (hn : a ≠ 1) : loop x y a w ≠ 1 := by
  induction w generalizing a with
  | nil => exact hn
  | cons b t ih =>
    have hv : FreeOn N (if b then y else x) := by cases b <;> assumption
    have d := step hv ha hn
    exact ih _ d.1 d.2

theorem map_loop (f : G →* H) (x y a : G) (w : List Bool) :
    f (loop x y a w) = loop (f x) (f y) (f a) w := by
  induction w generalizing a with
  | nil => rfl
  | cons b t ih => cases b <;> simp only [loop,ih,bracket,cj,map_mul,map_inv] <;> rfl

theorem ordinary (five : IsExponentFive G) {N : Subgroup G} [N.Normal] {x n : G}
    (fx : FreeOn N x) (hn : n ∈ N) (hne : n ≠ 1) (w : List Bool) :
    word b25A b25B w ≠ 1 := by
  intro h
  have d := start fx hn hne
  have ne := loop_ne fx (conjugate fx n) w _ d.1 d.2
  have k := congrArg (burnside25Lift five x (cj x n)) h
  unfold word at k
  rw [map_loop,map_one] at k
  apply ne
  simpa only [bracket,cj,map_mul,map_inv,burnside25Lift_a,burnside25Lift_b] using k

/-- After [b,a], the tail is b b a b a b b a a a a. -/
def g34x := word b25A b25B
  [true,true,false,true,false,true,true,false,false,false,false]

theorem hww (five : IsExponentFive G) {N : Subgroup G} [N.Normal] {x n : G}
    (fx : FreeOn N x) (hn : n ∈ N) (hne : n ≠ 1) :
    g34x ≠ 1 := ordinary five fx hn hne _

#print axioms ordinary
#print axioms hww
end Wheel125.Mixed
