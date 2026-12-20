-- codex-2f29. A path criterion for detecting a lifted fifth over any marked quotient.
import Marker
import Lamp

namespace Fifth.Path
open Burnside5.Burnside Marker Lamp
open scoped Classical
noncomputable section

variable {G : Type} [Group G]

/-- Endpoints, interior, and the only cyclic subgroup contained in the marked walk. -/
structure Test (G : Type) [Group G] where
  x : G
  y : G
  πm : G →* H
  hx : πm x = a
  hy : πm y = b
  five : Five G
  letters : List Char
  mid : List Char
  spelling : letters = 'Y' :: (mid ++ ['x'])
  avoids : (1 : H) ∉ walk (shift 1 'Y') mid
  endpoint : πm ((letters.map (Short.letter x y)).prod) = 1
  noLine : ∀ {v : H}, (∀ i : ℕ, v^i ∈ walk 1 letters) → v = 1

namespace Test
variable (D : Test G)

def atBase (l : List Char) : G := (l.map (Short.letter D.x D.y)).prod
def above (l : List Char) : Ext G := (l.map (Short.letter (X D.x) (Y D.y))).prod
def W := D.atBase D.letters
def U := D.above D.letters

private theorem move (p : G) (r : Char) :
    D.πm (p * Short.letter D.x D.y r) = shift (D.πm p) r := by
  rw [← advance,map_mul]
  unfold Short.letter
  split_ifs <;> simp [D.hx,D.hy]

private theorem at_step (r : Char) :
    (Short.letter (X D.x) (Y D.y) r).g = Short.letter D.x D.y r := by
  unfold Short.letter
  split_ifs <;> rfl

theorem proj : D.U.g = D.W := by
  change (π G) ((D.letters.map (Short.letter (X D.x) (Y D.y))).prod) = _
  rw [map_list_prod,List.map_map]
  have e : (π G) ∘ Short.letter (X D.x) (Y D.y) = Short.letter D.x D.y :=
    funext D.at_step
  rw [e]
  rfl

private theorem kzero {p : G} (hp : D.πm p ≠ 1) : k p = 0 := by
  have h : p ≠ 1 := fun e => hp (by rw [e,map_one])
  simp [k,h]

private theorem quiet {p : G} (r : Char) (s : D.πm p ≠ 1)
    (t : D.πm (p * Short.letter D.x D.y r) ≠ 1) :
    (Short.letter (X D.x) (Y D.y) r).f p = 0 := by
  have n := D.kzero s
  have m := D.kzero t
  unfold Short.letter at m ⊢
  split_ifs at m ⊢
  · change k (p*D.x) - k p = 0
    rw [m,n,sub_zero]
  · rfl
  · change -(k (p*D.x⁻¹*D.x) - k (p*D.x⁻¹)) = 0
    rw [inv_mul_cancel_right,n,m,sub_zero,neg_zero]
  · change -(0 : F) = 0
    exact neg_zero

private theorem read_tail (l : List Char) (p : G) (ok : (1 : H) ∉ walk (D.πm p) l) :
    (D.above (l ++ ['x'])).f p = k (p * D.atBase (l ++ ['x'])) := by
  induction l generalizing p with
  | nil =>
    have n : D.πm p ≠ 1 := fun e => ok (by simp [walk,e])
    simp only [List.nil_append,above,atBase,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one]
    change k (p*D.x) - k p = k (p*D.x)
    rw [D.kzero n,sub_zero]
  | cons r l ih =>
    rw [walk,List.mem_cons,not_or] at ok
    have e : (1 : H) ∉ walk (D.πm (p * Short.letter D.x D.y r)) l := by
      rw [D.move]; exact ok.2
    have ne : D.πm (p * Short.letter D.x D.y r) ≠ 1 := by
      intro q
      apply e
      cases l <;> simp [walk,q]
    rw [List.cons_append]
    change (Short.letter (X D.x) (Y D.y) r * D.above (l ++ ['x'])).f p =
      k (p * (Short.letter D.x D.y r * D.atBase (l ++ ['x'])))
    rw [mul_f,D.quiet r (Ne.symm ok.1) ne,zero_add,D.at_step,ih _ e,mul_assoc]

private theorem single (p : G) (hp : D.πm p = 1) : D.U.f p = k (p*D.W) := by
  have ok : (1 : H) ∉ walk (D.πm (p * Short.letter D.x D.y 'Y')) D.mid := by
    rw [D.move,hp]
    exact D.avoids
  change (D.above D.letters).f p = k (p * D.atBase D.letters)
  rw [D.spelling]
  change (Short.letter (X D.x) (Y D.y) 'Y' * D.above (D.mid ++ ['x'])).f p =
    k (p * (Short.letter D.x D.y 'Y' * D.atBase (D.mid ++ ['x'])))
  rw [mul_f,D.at_step,D.read_tail _ _ ok,mul_assoc]
  change -(0 : F) + _ = _
  rw [neg_zero,zero_add]


include D in
private theorem nsmall (v : G) (h : v ≠ 1) :
    v^2 ≠ 1 ∧ v^3 ≠ 1 ∧ v^4 ≠ 1 := by
  have law := D.five v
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

theorem signal (nz : D.W ≠ 1) : (D.U^5).f 1 = 1 := by
  have endW : D.πm D.W = 1 := D.endpoint
  have q (n : ℕ) : D.πm (D.W^n) = 1 := by rw [map_pow,endW,one_pow]
  obtain ⟨h2,h3,h4⟩ := D.nsmall D.W nz
  rw [five_f,D.proj,one_mul,one_mul,one_mul,one_mul,D.single 1 (map_one _),D.single D.W endW,
    D.single _ (q 2),D.single _ (q 3),D.single _ (q 4),one_mul,← sq D.W,← pow_succ,← pow_succ,
    ← pow_succ,D.five D.W]
  simp [k,nz,h2,h3,h4]

theorem silent (z : D.W = 1) : D.U^5 = 1 := by
  apply Ext.ext
  · rw [pow_g,D.proj,D.five,one_g]
  · funext p
    rw [five_f,D.proj,z,one_f]
    simp only [one_pow,mul_one]
    exact (by decide : ∀ a : F, a+a+a+a+a = 0) _

private theorem dark (l : List Char) (p : G) (v z : H) (start : D.πm p = z*v)
    (miss : z⁻¹ ∉ walk v l) : (D.above l).f p = 0 := by
  induction l generalizing p v with
  | nil => simp [above]
  | cons r l ih =>
    rw [walk,List.mem_cons,not_or] at miss
    have ne : D.πm p ≠ 1 := by
      rw [start]
      exact fun q => miss.1 (inv_eq_of_mul_eq_one_right q)
    have next : D.πm (p * Short.letter D.x D.y r) = z * shift v r := by
      rw [D.move,start,← advance,← advance,mul_assoc]
    have ne' : D.πm (p * Short.letter D.x D.y r) ≠ 1 := by
      rw [next]
      intro e
      apply miss.2
      rw [inv_eq_of_mul_eq_one_right e]
      cases l <;> simp [walk]
    change (Short.letter (X D.x) (Y D.y) r * D.above l).f p = 0
    rw [mul_f,D.quiet r ne ne',zero_add,D.at_step,ih _ _ next miss.2]

private theorem outside (p : G) (miss : (D.πm p)⁻¹ ∉ (walk 1 D.letters)) : (D.U^5).f p = 0 := by
  have t (q : G) (e : D.πm q = D.πm p) : D.U.f q = 0 :=
    D.dark D.letters q 1 (D.πm p) (e.trans (mul_one _).symm) miss
  have a : D.πm D.W = 1 := D.endpoint
  rw [five_f,D.proj,t p rfl,t (p*D.W) (by rw [map_mul,a,mul_one]),
    t (p*D.W^2) (by rw [map_mul,map_pow,a,one_pow,mul_one]),
    t (p*D.W^3) (by rw [map_mul,map_pow,a,one_pow,mul_one]),
    t (p*D.W^4) (by rw [map_mul,map_pow,a,one_pow,mul_one])]
  simp

private theorem centralizer_mark (nz : D.W ≠ 1) {v : Ext G} (h : Commute v (D.U^5)) :
    D.πm v.g = 1 := by
  suffices (D.πm v.g)⁻¹ = 1 from inv_eq_one.mp this
  apply D.noLine
  intro i
  have e := congrArg (fun w : Ext G => w.f 1) (h.pow_left i).eq
  simp only [mul_f,pow_g,D.proj,D.five D.W,one_mul,D.signal nz,add_comm (1 : F)] at e
  by_contra miss
  rw [inv_pow,← map_pow] at miss
  rw [D.outside _ miss] at e
  simp at e
  exact (by decide : (1 : ZMod 5) ≠ 0) e

theorem center_iff (nz : D.W ≠ 1) (v : Ext G) :
    Commute v (D.U^5) ↔ ∃ n : ℕ, v.g = D.W^n := by
  constructor
  · intro h
    have m := D.centralizer_mark nz h
    have a : D.πm D.W = 1 := D.endpoint
    have e := congrArg (fun w : Ext G => w.f 1) h.eq
    simp only [mul_f,pow_g,D.proj,D.five D.W,one_mul,D.signal nz,add_comm (1 : F)] at e
    have sig : (D.U^5).f v.g = 1 := add_left_cancel e
    by_contra! no
    have ne (i j : ℕ) (s : i+j=5) : v.g * D.W^i ≠ 1 := by
      intro q
      apply no j
      rw [← one_mul (D.W^j),← q,mul_assoc,← pow_add,s,D.five,mul_one]
    rw [five_f,D.proj,D.single _ m,D.single _ (by rw [map_mul,m,a,mul_one]),
        D.single _ (by rw [map_mul,m,map_pow,a,one_pow,mul_one]),
        D.single _ (by rw [map_mul,m,map_pow,a,one_pow,mul_one]),
        D.single _ (by rw [map_mul,m,map_pow,a,one_pow,mul_one])] at sig
    have q : v.g * D.W ≠ 1 := by simpa using ne 1 4 rfl
    simp only [mul_assoc,← pow_succ,← sq D.W] at sig
    simp [k,q,ne 2 3 rfl,ne 3 2 rfl,ne 4 1 rfl,ne 5 0 rfl] at sig
    exact (by decide : (0 : ZMod 5) ≠ 1) sig
  · rintro ⟨n,en⟩
    have t : Commute (D.U^n) (D.U^5) := (Commute.refl D.U).pow_pow n 5
    apply Ext.ext
    · simp [D.proj,D.five D.W]
    · funext p
      have e := congrArg (fun w : Ext G => w.f p) t.eq
      simp only [mul_f,pow_g,D.proj,D.five D.W,mul_one] at e ⊢
      rw [en,add_comm ((D.U^5).f p)]
      rw [add_comm ((D.U^5).f p)] at e
      exact congrArg (v.f p + ·) (add_left_cancel e)

#print axioms proj
#print axioms signal
#print axioms silent
#print axioms center_iff
end Test
end
end Fifth.Path
