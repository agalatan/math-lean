-- Burnside5/Core/OldBridge.lean
import Burnside5.Core.OldOrbit
import Burnside5.Core.Recover
import Burnside5.Core.OldTable
import Burnside5.Core.OldWords

namespace Burnside5

/-!
For the earlier centralizer word, only swap, inversion of the first
generator and ordinary shear are needed. Their composites preserve
the relevant centralizer. The finite-index checks are separate.
-/
namespace Burnside.Old
open Subgroup Words Residual

variable {G : Type*} [Group G] {x y : G}

private theorem reflection (lifts : Square.Lifts x y) :
    ∃ f : G →* G, f x = cj x y ∧ f y = y⁻¹ := by
  obtain ⟨i,ix,iy⟩ := lifts.invert
  obtain ⟨s,sx,sy⟩ := lifts.swap
  refine ⟨(MulAut.conj y⁻¹).toMonoidHom.comp (s.comp (i.comp s)), ?_, ?_⟩
  · simp [sx,sy,iy,cj]
  · simp [sx,sy,ix]

private theorem shears (lifts : Square.Lifts x y) (m : ℕ) :
    ∃ t : G →* G, t x = x ∧ t y = x^m * y := by
  induction m with
  | zero => exact ⟨MonoidHom.id _,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨t,tx,ty⟩ := ih
    obtain ⟨s,sx,sy⟩ := lifts.shear
    exact ⟨t.comp s,by simp [sx,tx],by simp [sy,tx,ty,pow_succ',mul_assoc]⟩

private theorem map_T (f : G →* G) (a b : G) : f (T a b) = T (f a) (f b) := by
  simp only [T,Words.D,c,cm,cj,map_inv,map_mul]

private theorem map_g (f : G →* G) (a b : G) : f (g a b) = g (f a) (f b) := by
  simp only [g,c,cm,cj,map_inv,map_mul]

private theorem map_shifted (f : G →* G) (a b : G) (m : ℕ) (r : Bool) :
    f (shifted a b m r) = shifted (f a) (f b) m r := by
  cases r <;> simp [shifted,reflected,Words.D,c,cm,cj,g]

theorem reflect_T (x y : G) : cj (T (cj x y) y⁻¹) (Words.D x y) = T x y := by
  unfold T Words.D c cm cj
  group

theorem invert_T (x y : G) :
    cj (T x⁻¹ y) (x^2 * c x y * Words.D x y) = (T x y)⁻¹ := by
  unfold T Words.D c cm cj
  group
  simp only [show x ^ (2 : ℤ) = x * x by simp [pow_two],mul_assoc]

theorem shear_T (x y : G) (m : ℕ) : T x (x ^ m * y) = T x y := by
  have hc : c x (x ^ m * y) = c x y := by
    unfold c cm cj
    group
  rw [T,Words.D,hc]
  rfl

theorem commute_reflected (lifts : Square.Lifts x y)
    (e : Commute (T x y) (g x y)) (r : Bool) : Commute (T x y) (reflected x y r) := by
  cases r with
  | false => exact e
  | true =>
    obtain ⟨f,fx,fy⟩ := reflection lifts
    have t := Triangle.cj_comm (e.map f) (Words.D x y)
    rw [map_T,map_g,fx,fy,reflect_T] at t
    exact t

theorem commute_shifted (lifts : Square.Lifts x y)
    (e : Commute (T x y) (g x y)) (m : ℕ) (r : Bool) :
    Commute (T x y) (shifted x y m r) := by
  obtain ⟨s,sx,sy⟩ := shears lifts m
  have t := (commute_reflected lifts e r).map s
  rw [map_T,sx,sy,shear_T] at t
  cases r <;> simpa [shifted,reflected,Words.D,c,g,cm,cj,sx,sy] using t

theorem commute_orbit (lifts : Square.Lifts x y) (h : Commute (T x y) (g x y))
    (m : ℕ) (e r : Bool) : Commute (T x y) (orbit x y m e r) := by
  cases e with
  | false => exact commute_shifted lifts h m r
  | true =>
    obtain ⟨i,ix,iy⟩ := lifts.invert
    have t := Triangle.cj_comm ((commute_shifted lifts h m r).map i)
      (x^2 * c x y * Words.D x y)
    rw [map_T,map_shifted,ix,iy,invert_T,Commute.inv_left_iff] at t
    exact t

theorem finish_of_table (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (lifts : Square.Lifts x y) (rig : Recover.Rigid G) (e : W x y = 1)
    (bound : ∀ H : Subgroup G, T x y ∈ H →
        (∀ (m : ℕ) (e r : Bool), orbit x y m e r ∈ H) → H.FiniteIndex) : cm x y = 1 := by
  let H := centralizer ({T x y} : Set G)
  have hc : Commute (T x y) (g x y) := Square.cm_eq_one.mp e
  have : H.FiniteIndex := bound H
    (mem_centralizer_singleton_iff.mpr (Commute.refl _))
    (fun m i r => mem_centralizer_singleton_iff.mpr (commute_orbit lifts hc m i r).symm)
  have ht : T x y = 1 := rig H _ (fun _ hz =>
    Square.cm_eq_one.mpr (mem_centralizer_singleton_iff.mp hz).symm)
  have := (Square.six_index h gen).1
  exact Square.third_step lifts (Square.cm_eq_one.mp ht) (rig (closure (Square.six x y)))

theorem finish_of_lifts (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (lifts : Square.Lifts x y) (rig : Recover.Rigid G) (e : W x y = 1) :
    cm x y = 1 :=
  finish_of_table h gen lifts rig e (table h gen)

theorem finish (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (lift : PairLifts x y) (rig : Recover.Rigid G) (e : W x y = 1) : cm x y = 1 :=
  finish_of_lifts h gen (lift.square gen) rig e

end Burnside.Old

end Burnside5
