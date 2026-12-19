-- Burnside5/Core/LocalWitness.lean
import Burnside5.Core.Row
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Burnside5

/-! A four-coordinate witness for the two local coset generators. -/
namespace Burnside.Local

variable {G : Type*} [Group G]

def rel (x a : G) := cm (cm a (cj a x)) (a * cj a x)
def second (x a : G) := rel (x^2) (((x^2)⁻¹) * (x*a)^2)
def firstGen (x a : G) := a * cj a x
def secondGen (x a : G) := cm a (cj a x)
def triple (x a : G) (i j : ℕ) := cm (cm a (cj a (x^i))) (cj a (x^j))

/-- The extension of a Heisenberg group by a shear. -/
structure W where
  r : ZMod 5
  c : ZMod 5
  d : ZMod 5
  t : ZMod 5
deriving DecidableEq

namespace W

instance : One W := ⟨⟨0,0,0,0⟩⟩
instance : Mul W := ⟨fun a b =>
  ⟨a.r + b.r, a.c + b.c, a.d + b.r*a.c + b.d,
   a.t + b.t + a.c*b.d - (a.d + b.r*a.c)*b.c⟩⟩
instance : Inv W := ⟨fun a => ⟨-a.r,-a.c, -a.d + a.r*a.c, -a.t⟩⟩

private theorem eq_of_coords {a b : W} (r : a.r = b.r) (c : a.c = b.c)
    (d : a.d = b.d) (t : a.t = b.t) : a = b := by
  cases a; cases b
  simp_all

private theorem mul_eq (a b : W) : a*b =
    ⟨a.r + b.r, a.c + b.c, a.d + b.r*a.c + b.d,
     a.t + b.t + a.c*b.d - (a.d + b.r*a.c)*b.c⟩ := rfl
private theorem one_eq : (1 : W) = ⟨0,0,0,0⟩ := rfl
private theorem inv_eq (a : W) : a⁻¹ = ⟨-a.r,-a.c,-a.d + a.r*a.c,-a.t⟩ := rfl

instance : Group W where
  mul_assoc := by
    intro a b c
    apply eq_of_coords <;> simp only [mul_eq] <;> ring
  one_mul := by
    intro a
    apply eq_of_coords <;> simp [mul_eq, one_eq]
  mul_one := by
    intro a
    apply eq_of_coords <;> simp [mul_eq, one_eq]
  inv_mul_cancel := by
    intro a
    apply eq_of_coords <;> simp only [mul_eq, inv_eq, one_eq] <;> ring

theorem five : Five W := by
  intro a
  apply eq_of_coords <;>
    simp only [pow_succ, pow_zero, mul_eq, one_eq] <;>
    ring_nf <;> simp [show (5 : ZMod 5) = 0 by decide, show (10 : ZMod 5) = 0 by decide,
      show (20 : ZMod 5) = 0 by decide]

def X : W := ⟨1,0,0,0⟩
def C : W := ⟨0,1,0,0⟩

theorem r1 : rel X C = 1 := by decide
theorem r2 : second X C = 1 := by decide

set_option maxHeartbeats 1500000 in
theorem triple_test : ∀ i j : Fin 5, triple X C i.val j.val = 1 := by decide

set_option maxHeartbeats 1500000 in
theorem independent : ∀ i j : Fin 5, firstGen X C ^ i.val * secondGen X C ^ j.val = 1 →
    i.val = 0 ∧ j.val = 0 := by decide

end W

open Subgroup Triangle

/-- This predicate isolates just the endpoint checks on the two-generator
coset table. The membership assertions are for the indicated subgroup
and the 25 test words, with no class bound assumed. -/
def EndpointCheck (D : Type*) [Group D] : Prop :=
  ∀ x a : D, Five D → rel x a = 1 → second x a = 1 →
    ∀ i j : Fin 5, triple x a i.val j.val ∈ closure ({firstGen x a, secondGen x a} : Set D)

private theorem mod_power (h : Five G) (z : G) (n : ℕ) : z^(n%5) = z^n := by
  calc
    _ = z^(n%5) * (z^5)^(n/5) := by rw [h, one_pow, mul_one]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

private theorem split_power (h : Five G) (u v : G) (e : Commute u v)
    (z : G) (hz : z ∈ closure ({u,v} : Set G)) : ∃ m n : ℕ, z = u^m * v^n := by
  induction hz using Subgroup.closure_induction with
  | mem w hw =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact ⟨1,0,by simp⟩
    · exact ⟨0,1,by simp⟩
  | one => exact ⟨0,0,by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨m,n,rfl⟩ := ha
    obtain ⟨p,q,rfl⟩ := hb
    refine ⟨m+p,n+q, ?_⟩
    rw [pow_add, pow_add, mul_assoc (u^m) (v^n), ← mul_assoc (v^n),
      ((e.pow_left p).pow_right n).symm.eq]
    simp only [mul_assoc]
  | inv a _ ha =>
    obtain ⟨m,n,rfl⟩ := ha
    refine ⟨m*4,n*4, ?_⟩
    have ep (b : G) : b⁻¹ = b^4 := by
      exact mul_eq_one_iff_inv_eq.mp (by rw [← pow_succ']; exact h b)
    rw [ep, ((e.pow_left m).pow_right n).mul_pow, pow_mul, pow_mul]

private theorem pfst (g : G × W) (n : ℕ) : (g^n).1 = g.1^n := map_pow (MonoidHom.fst G W) g n
private theorem psnd (g : G × W) (n : ℕ) : (g^n).2 = g.2^n := map_pow (MonoidHom.snd G W) g n

/-- Passing to a product records both subgroup exponents. An endpoint
that returns to the base then represents the identity. -/
theorem triples_of_check (check : EndpointCheck (G × W)) (h : Five G)
    (x a : G) (h₁ : rel x a = 1) (h₂ : second x a = 1) (i j : ℕ) :
    triple x a i j = 1 := by
  let X := (x, W.X)
  let A := (a, W.C)
  have hp : Five (G × W) := by
    intro g
    apply Prod.ext
    · simp; exact h g.1
    · simp; exact W.five g.2
  have hr : rel X A = 1 := by
    exact Prod.ext h₁ W.r1
  have hs : second X A = 1 := by
    exact Prod.ext h₂ W.r2
  let I : Fin 5 := ⟨i%5, Nat.mod_lt _ (by decide)⟩
  let J : Fin 5 := ⟨j%5, Nat.mod_lt _ (by decide)⟩
  have hc : Commute (firstGen X A) (secondGen X A) := (cm_one_iff.mp hr).symm
  obtain ⟨m, n, hm⟩ := split_power hp _ _ hc _ (check X A hp hr hs I J)
  let M : Fin 5 := ⟨m%5, Nat.mod_lt _ (by decide)⟩
  let N : Fin 5 := ⟨n%5, Nat.mod_lt _ (by decide)⟩
  rw [← mod_power hp _ m, ← mod_power hp _ n] at hm
  have he : firstGen W.X W.C ^ M.val * secondGen W.X W.C ^ N.val = 1 := by
    have hh := congrArg Prod.snd hm.symm
    simp only [Prod.snd_mul, psnd, triple, firstGen, secondGen, cm, cj,
      Prod.snd_inv, A, X] at hh
    exact hh.trans (W.triple_test I J)
  obtain ⟨em,en⟩ := W.independent M N he
  change m%5 = 0 at em
  change n%5 = 0 at en
  rw [em, en, pow_zero, pow_zero, one_mul] at hm
  have hh := congrArg Prod.fst hm
  simp only [triple, cm, cj, A, X, Prod.fst_mul, Prod.fst_inv, pfst,
    Prod.fst_one, I, J, mod_power h] at hh
  exact hh

end Burnside.Local

end Burnside5
