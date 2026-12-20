-- codex-2f29. Read the fifth power of the lifted 42-letter word on one fiber.
import Marker
import Lamp
namespace Fifth.Lamp
open Burnside5.Burnside Free Marker
open scoped Classical
noncomputable section

def W := FortyTwo.word x y
def U := FortyTwo.word (X x) (Y y)

def atBase (l : List Char) : B := (l.map (Short.letter x y)).prod
def above (l : List Char) : Ext B := (l.map (Short.letter (X x) (Y y))).prod

theorem proj : U.g = W := by
  change π B (FortyTwo.word (X x) (Y y)) = _
  rw [FortyTwo.naturality]
  rfl

theorem kzero {p : B} (hp : mark p ≠ 1) : k p = 0 := by
  have h : p ≠ 1 := fun e => hp (by rw [e,map_one])
  simp [k,h]

theorem at_step (r : Char) : (Short.letter (X x) (Y y) r).g = Short.letter x y r := by
  unfold Short.letter
  split_ifs <;> rfl

theorem quiet {p : B} (r : Char) (s : mark p ≠ 1) (t : mark (p * Short.letter x y r) ≠ 1) :
    (Short.letter (X x) (Y y) r).f p = 0 := by
  have n := kzero s
  have m := kzero t
  unfold Short.letter at m ⊢
  split_ifs at m ⊢
  · change k (p*x) - k p = 0
    rw [m,n,sub_zero]
  · rfl
  · change -(k (p*x⁻¹*x) - k (p*x⁻¹)) = 0
    rw [inv_mul_cancel_right,n,m,sub_zero,neg_zero]
  · change -(0 : F) = 0
    exact neg_zero

theorem read_tail (l : List Char) (p : B) (ok : (1 : H) ∉ walk (mark p) l) :
    (above (l ++ ['x'])).f p = k (p * atBase (l ++ ['x'])) := by
  induction l generalizing p with
  | nil =>
    have n : mark p ≠ 1 := fun e => ok (by simp [walk,e])
    simp only [List.nil_append,above,atBase,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one]
    change k (p*x) - k p = k (p*x)
    rw [kzero n,sub_zero]
  | cons r l ih =>
    rw [walk,List.mem_cons,not_or] at ok
    have e : (1 : H) ∉ walk (mark (p * Short.letter x y r)) l := by
      rw [move]; exact ok.2
    have ne : mark (p * Short.letter x y r) ≠ 1 := by
      intro q
      apply e
      cases l <;> simp [walk,q]
    rw [List.cons_append]
    change (Short.letter (X x) (Y y) r * above (l ++ ['x'])).f p =
      k (p * (Short.letter x y r * atBase (l ++ ['x'])))
    rw [mul_f,quiet r (Ne.symm ok.1) ne,zero_add,at_step,ih _ e,mul_assoc]

theorem single (p : B) (hp : mark p = 1) : U.f p = k (p*W) := by
  have ok : (1 : H) ∉ walk (mark (p * Short.letter x y 'Y')) mid := by
    rw [move,hp]
    exact avoids
  change (above FortyTwo.letters.toList).f p = k (p * atBase FortyTwo.letters.toList)
  rw [spelling]
  change (Short.letter (X x) (Y y) 'Y' * above (mid ++ ['x'])).f p =
    k (p * (Short.letter x y 'Y' * atBase (mid ++ ['x'])))
  rw [mul_f,at_step,read_tail _ _ ok,mul_assoc]
  change -(0 : F) + _ = _
  rw [neg_zero,zero_add]


theorem nsmall (v : B) (h : v ≠ 1) :
    v^2 ≠ 1 ∧ v^3 ≠ 1 ∧ v^4 ≠ 1 := by
  have law := five v
  have h2 : v^2 ≠ 1 := by
    intro e
    rw [show (5:ℕ) = 2*2+1 by decide,pow_succ,pow_mul,e,one_pow,one_mul] at law
    exact h law
  refine ⟨h2,?_,?_⟩
  · intro e
    rw [show (5:ℕ) = 3+2 by decide,pow_add,e,one_mul] at law
    exact h2 law
  · intro e
    rw [show (5:ℕ) = 4+1 by decide,pow_succ,e,one_mul] at law
    exact h law

theorem signal (nz : W ≠ 1) : (U^5).f 1 = 1 := by
  have endW : mark W = 1 := end_mark
  have q (n : ℕ) : mark (W^n) = 1 := by rw [map_pow,endW,one_pow]
  obtain ⟨h2,h3,h4⟩ := nsmall W nz
  rw [five_f,proj,one_mul,one_mul,one_mul,one_mul,single 1 (map_one _),single W endW,
    single _ (q 2),single _ (q 3),single _ (q 4),one_mul,← sq W,← pow_succ,← pow_succ,
    ← pow_succ,five W]
  simp [k,nz,h2,h3,h4]

theorem silent (z : W = 1) : U^5 = 1 := by
  apply Ext.ext
  · rw [pow_g,proj,five,one_g]
  · funext p
    rw [five_f,proj,z,one_f]
    simp only [one_pow,mul_one]
    exact (by decide : ∀ a : F, a+a+a+a+a = 0) _

theorem fifth_iff : U^5 = 1 ↔ Finite B := by
  rw [FortyTwo.free_finite_iff]
  refine ⟨fun h => ?_,silent⟩
  by_contra nz
  have e := signal nz
  rw [h,one_f] at e
  exact (by decide : (0 : ZMod 5) ≠ 1) e

theorem signal_iff : (U^5).f 1 = 1 ↔ ¬Finite B := by
  rw [FortyTwo.free_finite_iff]
  refine ⟨fun h h' => ?_,signal⟩
  rw [silent h',one_f] at h
  exact (by decide : (0 : ZMod 5) ≠ 1) h

#print axioms single
#print axioms signal
#print axioms silent
#print axioms fifth_iff
#print axioms signal_iff
end
end Fifth.Lamp

#print axioms Fifth.Lamp.proj
#print axioms Fifth.Lamp.kzero
#print axioms Fifth.Lamp.at_step
#print axioms Fifth.Lamp.quiet
#print axioms Fifth.Lamp.read_tail
#print axioms Fifth.Lamp.nsmall
