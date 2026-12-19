-- Burnside5/Directions/FirstMoments.lean
import Burnside5.Directions.ActiveMinor

namespace Burnside5

namespace Burnside.FirstMoments
open Burnside.Product
open Burnside.ActiveMinor (K tab coords)

def rep (s : Fin 6) : String := ["x","xy","xY","y","xyy","xYY"][s.val]!

def eval (s : Fin 6) (a b c d e f : K) : List K := Id.run do
  let mut u := word 32 (rep s)
  for (t,k) in [("xy",a),("xxy",b),("xyy",c),("xxxy",d),("xxyy",e),("xyyy",f)] do
    u := rightMul u (signedPow 32 tab[index t]! (Int.ofNat k.val))
  return (coords u).map fun t => Fin.ofNat 5 t.toNat

def columns (s : Fin 6) : List (List K) :=
  let v := eval s 0 0 0 0 0 0
  [v] ++ ([eval s 1 0 0 0 0 0, eval s 0 1 0 0 0 0, eval s 0 0 1 0 0 0,
            eval s 0 0 0 1 0 0, eval s 0 0 0 0 1 0, eval s 0 0 0 0 0 1].map
          (fun w => List.zipWith (· - ·) w v))


def coeffs := (List.finRange 6).map fun s =>
  (List.finRange 6).map fun i => (columns s).map fun col => col[i.val]!

def coeff (s i : Fin 6) : List K := coeffs[s.val]![i.val]!

def lin : List K → List K → K
 | [], _ => 0
 | _, [] => 0
 | u::v, x::y => u*x + lin v y

theorem affine : ∀ s : Fin 6, ∀ a b c d e f : K,
    eval s a b c d e f = (List.finRange 6).map
      (fun i => lin (coeff s i) [1,a,b,c,d,e,f]) := by native_decide

structure Digits where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K

def moment (g : Digits → K) : List (K × Digits) → K
  | [] => 0
  | (u,x)::l => u*g x + moment g l

theorem step (k : K) (g h : Digits → K) (l : List (K × Digits)) :
    moment (fun x => k*g x + h x) l = k * moment g l + moment h l := by
  have eq : ∀ a b c d e f : K,
      a*(b*c+d)+(b*e+f) = b*(a*c+e)+(a*d+f) := by native_decide
  induction l with
  | nil => exact (show ∀ x : K, 0 = x * 0 + 0 by native_decide) k
  | cons p l ih =>
    obtain ⟨u,x⟩ := p
    rw [moment, moment, moment, ih, eq]

theorem nilmom (l : List (K × Digits)) :
    moment (fun _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨u,x⟩ := p
    rw [moment, ih]
    exact (show ∀ x : K, x * 0 + 0 = 0 by native_decide) u

theorem linmom (w : List K) (fs : List (Digits → K)) (l : List (K × Digits))
    (h : ∀ g ∈ fs, moment g l = 0) :
    moment (fun x => lin w (fs.map (fun g => g x))) l = 0 := by
  induction w generalizing fs with
  | nil => exact nilmom l
  | cons u v ih =>
    cases fs with
    | nil => exact nilmom l
    | cons g gs =>
      change moment (fun x => u*g x + lin v (gs.map (fun f => f x))) l = 0
      rw [step u g (fun x => lin v (gs.map (fun f => f x))), h g (by simp),
        ih gs (fun f hf => h f (by simp [hf]))]
      exact (show ∀ x : K, x * 0 + 0 = 0 by native_decide) u

def entry (s i : Fin 6) (v : Digits) : K :=
  (eval s v.a v.b v.c v.d v.e v.f)[i.val]!

def fields : List (Digits → K) :=
  [fun _ => 1, Digits.a, Digits.b, Digits.c, Digits.d, Digits.e, Digits.f]

theorem cancel (s i : Fin 6) (l : List (K × Digits))
    (h : ∀ g ∈ fields, moment g l = 0) :
    moment (entry s i) l = 0 := by
  have E : entry s i = fun x => lin (coeff s i) (fields.map (fun g => g x)) := by
    funext x
    unfold entry
    rw [affine]
    simp [getElem!_pos, fields]
  rw [E]
  exact linmom _ _ _ h

end Burnside.FirstMoments

end Burnside5
