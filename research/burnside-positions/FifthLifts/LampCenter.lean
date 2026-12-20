-- codex-2f29. The full centralizer of the lifted fifth power.
import Relations

namespace Fifth.Lamp
open Burnside5.Burnside Free Marker
open scoped Classical
noncomputable section

def vertexList := walk 1 FortyTwo.letters.toList

def noLine (v : H) : Bool :=
  decide (v = 1) || !(decide (v^2 ∈ vertexList) && decide (v^3 ∈ vertexList) &&
      decide (v^4 ∈ vertexList))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
theorem test_vertices : vertexList.all noLine = true := by decide +kernel

theorem no_line {v : H} (h : ∀ i : ℕ, v^i ∈ vertexList) : v = 1 := by
  have h1 := (List.all_eq_true.mp test_vertices) v (by simpa using h 1)
  simpa [noLine,h 2,h 3,h 4] using h1

theorem dark (l : List Char) (p : B) (v z : H) (start : mark p = z*v)
    (miss : z⁻¹ ∉ walk v l) : (above l).f p = 0 := by
  induction l generalizing p v with
  | nil => simp [above]
  | cons r l ih =>
    rw [walk,List.mem_cons,not_or] at miss
    have ne : mark p ≠ 1 := by
      rw [start]
      exact fun q => miss.1 (inv_eq_of_mul_eq_one_right q)
    have next : mark (p * Short.letter x y r) = z * shift v r := by
      rw [move,start,← advance,← advance,mul_assoc]
    have ne' : mark (p * Short.letter x y r) ≠ 1 := by
      rw [next]
      intro e
      apply miss.2
      rw [inv_eq_of_mul_eq_one_right e]
      cases l <;> simp [walk]
    change (Short.letter (X x) (Y y) r * above l).f p = 0
    rw [mul_f,quiet r ne ne',zero_add,at_step,ih _ _ next miss.2]

theorem outside (p : B) (miss : (mark p)⁻¹ ∉ vertexList) : (U^5).f p = 0 := by
  have t (q : B) (e : mark q = mark p) : U.f q = 0 :=
    dark FortyTwo.letters.toList q 1 (mark p) (e.trans (mul_one _).symm) miss
  have a : mark W = 1 := end_mark
  rw [five_f,proj,t p rfl,t (p*W) (by rw [map_mul,a,mul_one]),
    t (p*W^2) (by rw [map_mul,map_pow,a,one_pow,mul_one]),
    t (p*W^3) (by rw [map_mul,map_pow,a,one_pow,mul_one]),
    t (p*W^4) (by rw [map_mul,map_pow,a,one_pow,mul_one])]
  simp

theorem centralizer_mark (nz : W ≠ 1) {v : Ext B} (h : Commute v (U^5)) :
    mark v.g = 1 := by
  suffices (mark v.g)⁻¹ = 1 from inv_eq_one.mp this
  apply no_line
  intro i
  have e := congrArg (fun w : Ext B => w.f 1) (h.pow_left i).eq
  simp only [mul_f,pow_g,proj,five W,one_mul,signal nz,add_comm (1 : F)] at e
  by_contra miss
  rw [inv_pow,← map_pow] at miss
  rw [outside _ miss] at e
  simp at e
  exact (by decide : (1 : ZMod 5) ≠ 0) e

theorem center_iff (nz : W ≠ 1) (v : Ext B) :
    Commute v (U^5) ↔ ∃ n : ℕ, v.g = W^n := by
  constructor
  · intro h
    have m := centralizer_mark nz h
    have a : mark W = 1 := end_mark
    have e := congrArg (fun w : Ext B => w.f 1) h.eq
    simp only [mul_f,pow_g,proj,five W,one_mul,signal nz,add_comm (1 : F)] at e
    have sig : (U^5).f v.g = 1 := add_left_cancel e
    by_contra! no
    have ne (i j : ℕ) (s : i+j=5) : v.g * W^i ≠ 1 := by
      intro q
      apply no j
      rw [← one_mul (W^j),← q,mul_assoc,← pow_add,s,five,mul_one]
    rw [five_f,proj,single _ m,single _ (by rw [map_mul,m,a,mul_one]),
        single _ (by rw [map_mul,m,map_pow,a,one_pow,mul_one]),
        single _ (by rw [map_mul,m,map_pow,a,one_pow,mul_one]),
        single _ (by rw [map_mul,m,map_pow,a,one_pow,mul_one])] at sig
    have q : v.g * W ≠ 1 := by simpa using ne 1 4 rfl
    simp only [mul_assoc,← pow_succ,← sq W] at sig
    simp [k,q,ne 2 3 rfl,ne 3 2 rfl,ne 4 1 rfl,ne 5 0 rfl] at sig
    exact (by decide : (0 : ZMod 5) ≠ 1) sig
  · rintro ⟨n,en⟩
    have t : Commute (U^n) (U^5) := (Commute.refl U).pow_pow n 5
    apply Ext.ext
    · simp [proj,five W]
    · funext p
      have e := congrArg (fun w : Ext B => w.f p) t.eq
      simp only [mul_f,pow_g,proj,five W,mul_one] at e ⊢
      rw [en,add_comm ((U^5).f p)]
      rw [add_comm ((U^5).f p)] at e
      exact congrArg (v.f p + ·) (add_left_cancel e)

#print axioms test_vertices
#print axioms no_line
#print axioms dark
#print axioms outside
#print axioms centralizer_mark
#print axioms center_iff
end
end Fifth.Lamp
