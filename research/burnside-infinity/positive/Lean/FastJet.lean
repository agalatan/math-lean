-- codex-2f29
import CommonJet
namespace Frontier.Jet

abbrev Vec := Vector K 20
def get (t : Vec) : E := fun i => t[i.val]'(by exact i.isLt)
theorem get_ofFn (v : E) : get (Vector.ofFn v) = v := by funext i; simp [get]

def nextVec (i : Bool) (v : E) : E := if i then rawB v else rawA v
theorem nextVec_eq (i : Bool) (v : E) : nextVec i v = single i v := by
  cases i
  · exact (cache_eq (rawA v)).symm
  · exact (cache_eq (rawB v)).symm

def go (t : Vec) (l : List Bool) : Vec :=
  l.foldl (fun u i => Vector.ofFn (nextVec i (get u))) t

set_option maxHeartbeats 900000 in
theorem read (w : W) (t : Vec) : get (go t w.toList) = act w (get t) := by
  obtain ⟨l⟩ := w
  induction l generalizing t with
  | nil => exact (LinearMap.id_apply _).symm
  | cons i l ih =>
    simp only at ih ⊢
    rw [go,List.foldl_cons,← go]
    rw [ih,get_ofFn,nextVec_eq,FreeMonoid.ofList_cons,act_mul,mul_apply_eq_comp]
    have hi : act (FreeMonoid.of i) = single i := by
      change single i * (1:M) = single i
      exact mul_one _
    rw [hi]

def verify (w : W) : Bool :=
  (List.finRange 20).all fun i =>
    let e : E := Pi.single i 1
    decide (get (go (Vector.ofFn e) (w^5).toList) = e)
theorem verify_eq (w : W) : verify w = test w := by
  unfold verify test
  simp only [read,get_ofFn,act_pow]

def fast (w : W) : ℕ → Bool
  | 0 => verify w
  | n+1 => verify w && fast (letter false * w) n && fast (letter true * w) n

theorem fast_eq (n : ℕ) (w : W) : fast w n = tree w n := by
  induction n generalizing w with
  | zero => exact verify_eq w
  | succ n ih => rw [fast,tree,verify_eq,ih,ih]

def word (s : String) : W := FreeMonoid.ofList (s.toList.map (fun c => decide (c ≠ 'a')))
def u := word "bbbaabbbababbbaabbbababbaaabbababb"
def v := word "ababbaaabbababbbaabbbababbbaa"
def bad := word "aaabaabab"
def e₀ : E := Pi.single (0 : Fin 20) 1
def pick (w : W) := get (go (Vector.ofFn e₀) w.toList) 18
theorem data : pick u = 0 ∧ pick v = 3 ∧ verify bad = false := by native_decide
theorem witnesses :
    act u e₀ 18 = 0 ∧ act v e₀ 18 = 3 ∧ test bad = false := by
  simpa only [pick,read,get_ofFn,verify_eq] using data

#print axioms witnesses
end Frontier.Jet
