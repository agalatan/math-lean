import Shlepkin

/-! Equational calculus for words in u = xy, v = yx. Every conjugate pair
has this form. A relation in the free group of exponent five therefore
permits swapping the marks and raising both marks to a common unit power. -/
namespace Burnside5.Burnside.Shlepkin.PairLaw
open Letter
abbrev G := Free.B
def Law (w : Word) := ∀ u v : G, IsConj u v → ev u v w = 1

def sub (p q : Word) (w : Word) : Word :=
  w.flatMap fun l => match l with
    | a => p | b => q | A => rev p | B => rev q

theorem sub_ok (u v : G) (p q w : Word) :
    ev u v (sub p q w) = ev (ev u v p) (ev u v q) w := by
  induction w with
  | nil => rfl
  | cons l s ih =>
    rw [sub,List.flatMap_cons,cat]
    unfold sub at ih
    rw [ih,cons]
    cases l <;> simp only [val,backwards]

theorem lift_bits (u v : G) (s : String) :
    Free.subst u v (binary Free.x Free.y s) = binary u v s := by
  simp only [binary,MonoidHom.map_list_prod,List.map_map]
  apply congrArg List.prod
  apply congrArg (fun f => s.toList.map f)
  funext t
  by_cases e : t = '0' <;> simp [Function.comp,bit,e,Free.subst]

theorem paired (w : Word) (l r : String)
    (test : sub [a,b] [b,a] w = spell [a] l.toList ++ rev (spell [a] r.toList)) :
    holds Free.x Free.y l r ↔ Law w := by
  have E (u v : G) : holds u v l r ↔ ev (u*v) (v*u) w = 1 := by
    have e := congrArg (ev u v) test
    rw [sub_ok,cat,backwards,spelled,spelled] at e
    simp only [cons,nil,val,mul_one] at e
    rw [e,mul_inv_eq_one]
    rfl
  constructor
  · intro h u v hv
    obtain ⟨y,rfl⟩ := isConj_iff.mp hv
    have e := congrArg (Free.subst (u*y⁻¹) y) (show binary Free.x Free.y l = binary Free.x Free.y r from h)
    rw [lift_bits,lift_bits] at e
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using (E _ _).mp e
  · intro h
    apply (E _ _).mpr
    apply h
    exact isConj_iff.mpr ⟨Free.y,by group⟩

theorem law_norm (w : Word) : Law (norm w) ↔ Law w := by
  simp only [Law,normal _ _ Free.five]
theorem law_rot (w : Word) (i : ℕ) : Law (turn i w) ↔ Law w := by
  simp only [Law,rotated]
theorem law_rev (w : Word) : Law (rev w) ↔ Law w := by
  simp only [Law,backwards,inv_eq_one]
theorem law_step (w : Word) (i : ℕ) (p : Word) : Law (step i p w) ↔ Law w := by
  simp only [Law,stepped _ _ Free.five]

theorem units (m : ℕ) (ok : 1 ≤ m ∧ m ≤ 4) :
    ∃ n : ℕ, ∀ g : G, (g^n)^m = g := by
  have six (g : G) : g^6 = g := by rw [pow_succ,Free.five,one_mul]
  have e : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases e with rfl|rfl|rfl|rfl
  · exact ⟨1,by simp⟩
  · exact ⟨3,fun g => by rw [← pow_mul]; exact six g⟩
  · exact ⟨2,fun g => by rw [← pow_mul]; exact six g⟩
  · refine ⟨4,fun g => ?_⟩
    rw [← pow_mul,show 4*4 = 5*3+1 by rfl,pow_add,pow_mul,Free.five,one_pow,one_mul,pow_one]

def scale (w : Word) (m : ℕ) :=
  sub (List.replicate m a) (List.replicate m b) w
theorem law_scale (w : Word) (m : ℕ) (ok : 1 ≤ m ∧ m ≤ 4) :
    Law (scale w m) ↔ Law w := by
  have E (u v : G) : ev u v (scale w m) = ev (u^m) (v^m) w := by
    rw [scale,sub_ok]
    simp [ev,val]
  constructor
  · intro h u v hc
    obtain ⟨n,en⟩ := units m ok
    have e := h _ _ (IsConj.pow n hc)
    rwa [E,en,en] at e
  · intro h u v hc
    rw [E]
    exact h _ _ (IsConj.pow m hc)

theorem law_swap (w : Word) : Law (sub [b] [a] w) ↔ Law w := by
  simp only [Law,sub_ok,cons,nil,val,mul_one]
  exact ⟨fun h x y e => h _ _ e.symm,fun h x y e => h _ _ e.symm⟩

def orient (w : Word) (m : ℕ) (s r : Bool) (i : ℕ) : Word :=
  let v := if s then sub [b] [a] w else w
  turn i (norm (scale (if r then rev v else v) m))
theorem orientation (w : Word) (m : ℕ) (s r : Bool) (i : ℕ) (ok : 1 ≤ m ∧ m ≤ 4) :
    Law (orient w m s r i) ↔ Law w := by
  cases s <;> cases r <;>
    simp only [orient, Bool.false_eq_true, ite_false, ite_true, law_rot, law_norm,
     law_scale _ _ ok, law_rev, law_swap]

def clean (w : Word) (i : ℕ) := norm (turn i (norm w))
theorem law_clean (w : Word) (i : ℕ) : Law (clean w i) ↔ Law w := by
  rw [clean,law_norm,law_rot,law_norm]

theorem both {s t : Word} (hs : Law s) (ht : Law t) : Law (s ++ t) := by
  intro u v e
  rw [cat,hs u v e,ht u v e,one_mul]
theorem left {s t : Word} (h : Law (s ++ t)) (ht : Law t) : Law s := by
  intro u v e
  have p := h u v e
  rwa [cat,ht u v e,mul_one] at p
theorem right {s t : Word} (h : Law (s ++ t)) (hs : Law s) : Law t := by
  intro u v e
  have p := h u v e
  rwa [cat,hs u v e,one_mul] at p
end Burnside5.Burnside.Shlepkin.PairLaw
