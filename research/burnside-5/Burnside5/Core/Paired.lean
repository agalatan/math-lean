-- Burnside5/Core/Paired.lean
import Burnside5.Core.Cubic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Group

namespace Burnside5

namespace Burnside.Paired
open SolvableLift
variable {G : Type*} [Group G]

def pair (g u : G) : G := (u*g)^5 * ((u⁻¹*g)^5)⁻¹

theorem odd (g u : G) : pair g u⁻¹ = (pair g u)⁻¹ := by
  simp [pair]

def orbit (g u : G) : List G :=
  [u,g*u*g⁻¹,g^2*u*(g^2)⁻¹,g^3*u*(g^3)⁻¹,g^4*u*(g^4)⁻¹]

theorem palindrome (g u : G) :
    pair g u = (orbit g u).prod * (orbit g u).reverse.prod := by
  have f (a : G) : a^5 = a*a*a*a*a := by simp only [show (5:ℕ) = Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) from rfl, pow_succ, pow_zero,one_mul]
  simp only [pair, f, orbit, List.prod_cons, List.prod_nil, List.reverse_cons,
    List.reverse_nil, List.prod_append]
  group

def roots : List (G × G) → List G
  | [] => []
  | (g,u)::xs => (u*g) :: (u⁻¹*g)⁻¹ :: roots xs

theorem root_count (xs : List (G × G)) :
    (roots xs).length = 2 * xs.length := by
  induction xs with
  | nil => simp [roots]
  | cons a xs ih =>
    obtain ⟨g,u⟩ := a
    simp [roots, ih, Nat.mul_add]

theorem paired_product (xs : List (G × G)) :
    powers (roots xs) = (xs.map (fun p => pair p.1 p.2)).prod := by
  induction xs with
  | nil => simp [roots,powers]
  | cons a xs ih =>
    obtain ⟨g,u⟩ := a
    simp only [roots, powers_cons, ih, List.map_cons, List.prod_cons, pair, inv_pow, mul_assoc]

theorem assembled (xs : List (G × G)) (k : G) (r : List G)
    (hx : xs.length ≤ 190) (hr : r.length ≤ 191) :
    ∃ z : List G, z.length ≤ 572 ∧
      powers z = powers r * (xs.map (fun p => pair p.1 p.2)).prod * k^5 := by
  refine ⟨(r ++ roots xs) ++ [k], ?_, ?_⟩
  · rw [List.length_append, List.length_append, root_count, List.length_singleton]
    omega
  · rw [powers_snoc, ←paired_product]
    simp [powers]

-- Counting multisets in the class-eighteen extension.
theorem count_obstruction :
    Nat.choose (5^34+20) 21 < 5^703 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel


def changes (p : G) : List (G × G) → G
  | [] => 1
  | (h, a)::xs => (p * ((h * a)^5 * (a^5)⁻¹) * p⁻¹) * changes (p * a^5) xs

theorem telescope (xs : List (G × G)) (p : G) :
    changes p xs = p * powers (xs.map (fun x => x.1 * x.2)) *
      (powers (xs.map Prod.snd))⁻¹ * p⁻¹ := by
  induction xs generalizing p with
  | nil => simp [changes,powers]
  | cons a xs ih =>
    obtain ⟨h,a⟩ := a
    simp only [changes, ih, List.map_cons, powers_cons]
    group

theorem left_change (h a : G) :
    (h*a)^5 * (a^5)⁻¹ = (orbit a h).prod := by
  simp only [orbit,List.prod_cons,List.prod_nil,show (5:ℕ) = Nat.succ
    (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) from rfl, pow_succ, pow_zero]
  group

end Burnside.Paired

end Burnside5
