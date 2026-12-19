-- Burnside5/Core/SolvableLift.lean
import Burnside5.Core.Short

namespace Burnside5

namespace Burnside.SolvableLift
open Engel
variable {G : Type*} [Group G]

def powers (r : List G) : G := (r.map (fun a => a ^ 5)).prod

def ten (x y : G) (r : List G) : List G :=
  let u := seq y x 3
  let g := (x ^ 3)⁻¹
  r.reverse.map (fun w => cj w⁻¹ (u * g)) ++ r.map (fun w => cj w g)

theorem mapped (r : List G) (t : G) :
    powers (r.map (fun w => cj w t)) = cj (powers r) t := by
  induction r with
  | nil => simp [powers,cj]
  | cons a r ih =>
    unfold powers at *
    simp only [List.map_cons, List.prod_cons,ih]
    unfold cj
    simp only [show (5:ℕ) = Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) from rfl, pow_succ, pow_zero]
    group

theorem rev (r : List G) :
    powers (r.reverse.map (fun w => w⁻¹)) = (powers r)⁻¹ := by
  induction r with
  | nil => simp [powers]
  | cons a r ih =>
    unfold powers at *
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.prod_append,List.prod_cons,List.prod_nil,mul_one,ih,mul_inv_rev,inv_pow]

theorem factor (x y : G) (r : List G) :
    Short.word x y = powers (ten x y r) *
      cj (cm (seq y x 3) (seq y x 4 * (powers r)⁻¹)) (powers r * (x^3)⁻¹) := by
  have hp : powers (ten x y r) = cj ((powers r)⁻¹) (seq y x 3 * (x^3)⁻¹) *
      cj (powers r) (x^3)⁻¹ := by
    unfold ten
    dsimp only
    rw [←rev r,←mapped,←mapped]
    simp [powers,Function.comp_def]
  have h := Short.expansion x y
  rw [hp]
  unfold cm cj at *
  calc
    _ = x^3 * ((seq y x 3)⁻¹ * ((seq y x 4)⁻¹ * (seq y x 3) * seq y x 4)) *
          (x^3)⁻¹ := by rw [h];group
    _ = _ := by group

def inputs (x y : G) : List G :=
  ["yXyxyXyXXYXyxyyxxyxyXYxYXyXyXYYXyXYxyXYXYxyXyXXyXYxYxyyxxyxyxxyxyXyXyXyXYxYxYxYYxYXXyXXyXyxYXYxyxYXYxYYxYxYxYYYxYXyXYYxYXyxYx",
   "XyXYxyyyy",
   "xxxyyyXXYxYYXXXYYYYxxyyxyyyyXyxxYYYXYYXYYXXYYYYYXXYXyyyxYYYXXyxyxxYYYYxyxxYYxyXYXYxYXyyXyyyXYYYxyyyyXYYYxyyyyyyyyyyyyxxY",
   "yXYYYxYXyyyXY",
   "xxYYxYXyy"].map
    (fun s => (s.toList.map (Short.letter x y)).prod)

theorem ten_length (x y : G) : (ten x y (inputs x y)).length = 10 := rfl

theorem explicit_factor (x y : G) :
    Short.word x y = powers (ten x y (inputs x y)) *
    cj (cm (seq y x 3) (seq y x 4 * (powers (inputs x y))⁻¹))
      (powers (inputs x y) * (x^3)⁻¹) := factor x y _

def folded : List G → G → List G
  | [], u => [u]
  | a::r, u => a^2 :: (folded r u).map (fun z => cj z (a^5))

theorem folded_length (r : List G) (u : G) : (folded r u).length = r.length + 1 := by
  induction r <;> simp [folded, *]

theorem powers_cons (a : G) (r : List G) : powers (a::r) = a^5 * powers r := by
  simp [powers]

theorem powers_snoc (a : G) (r : List G) : powers (r ++ [a]) = powers r * a^5 := by
  simp [powers]

theorem mirror (r : List G) (u : G) :
    powers (folded r u) = powers r * u^5 * powers r.reverse := by
  induction r with
  | nil => simp [folded,powers]
  | cons a r ih =>
    rw [folded,powers_cons,mapped,ih,powers_cons,List.reverse_cons,powers_snoc]
    unfold cj
    group

end Burnside.SolvableLift

end Burnside5
