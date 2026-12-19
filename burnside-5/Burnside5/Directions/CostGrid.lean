-- Burnside5/Directions/CostGrid.lean
import Burnside5.Directions.MagnusRing
/-! Filtration proof of the cost bound and interpolation on all ordered
subsequences. Each digit occurrence receives its own binary variable. -/
namespace Burnside.CostGrid
open SignedLog
variable {R : Type*} [Ring R]
abbrev Mask := List Bool

def face (f : Mask → R) (b : Bool) : Mask → R := fun t => f (b::t)
def diff (f : Mask → R) : Mask → R := fun t => f (true::t) - f (false::t)
def cost : List ℕ → Mask → ℕ
  | i::s, b::t => (if b then i else 0) + cost s t
  | _,_ => 0

def Bound (F : Filtration R) (n : ℕ) : List ℕ → (Mask → R) → Prop
  | [], f => F.mem n (f [])
  | i::s, f => Bound F n s (face f false) ∧ Bound F n s (face f true) ∧
        Bound F (n+i) s (diff f)

variable {F : Filtration R} {n m : ℕ} {s : List ℕ} {f g : Mask → R}

theorem Bound.add (hf : Bound F n s f) (hg : Bound F n s g) :
    Bound F n s (fun t => f t + g t) := by
  induction s generalizing n f g with
  | nil => exact F.add hf hg
  | cons i s ih =>
    rw [Bound] at hf hg ⊢
    refine ⟨ih hf.1 hg.1, ih hf.2.1 hg.2.1, ?_⟩
    rw [show diff (fun t => f t + g t) = fun t => diff f t + diff g t by
      funext t; simp only [diff]; abel]
    exact ih hf.2.2 hg.2.2

theorem Bound.mul (hf : Bound F n s f) (hg : Bound F m s g) :
    Bound F (n+m) s (fun t => f t * g t) := by
  induction s generalizing n m f g with
  | nil => exact F.mul hf hg
  | cons i s ih =>
    rw [Bound] at hf hg ⊢
    refine ⟨ih hf.1 hg.1, ih hf.2.1 hg.2.1, ?_⟩
    rw [show diff (fun t => f t * g t) = fun t =>
          diff f t * face g true t + face f false t * diff g t by
      funext t; simp only [diff,face,sub_mul,mul_sub]; abel]
    have a := ih hf.2.2 hg.2.1
    have b := ih hf.1 hg.2.2
    rw [show n+i+m = n+m+i by omega] at a
    rw [← Nat.add_assoc] at b
    exact a.add b


theorem Bound.mono (hf : Bound F n s f) (h : m ≤ n) : Bound F m s f := by
  induction s generalizing m n f with
  | nil => exact F.mono h hf
  | cons i s ih =>
    rw [Bound] at hf ⊢
    exact ⟨ih hf.1 h,ih hf.2.1 h,ih hf.2.2 (by omega)⟩

theorem Bound.logarithm (hf : Bound F n s f) :
    Bound F (5*n) s (fun t => log2 ((f t)^5)) := by
  have h : Bound F (5*n) s (fun t => (f t)^5) := by
    rw [show 5*n = n+n+n+n+n by omega]
    simp only [pow_succ,pow_zero,one_mul]
    exact (((hf.mul hf).mul hf).mul hf).mul hf
  have h2 := (h.mul h).mono (by omega : 5*n ≤ 5*n+5*n)
  exact (h.add h2).add h2

theorem extend_eval {B : Type*} [AddCommGroup B] (L : R →+ B)
    (d : ℕ) (kill : ∀ x, F.mem (d+1) x → x = 0)
    (hf : Bound F n s f) (z : B) (big : d < n → z = 0)
    (grid : ∀ t : Mask, t.length = s.length → n + cost s t ≤ d → L (f t) = z)
    (t : Mask) (ht : t.length = s.length) : L (f t) = z := by
  induction s generalizing n f z t with
  | nil =>
    have e : t = [] := by simpa using ht
    subst t
    by_cases h : d < n
    · rw [kill _ (F.mono (by omega) hf),map_zero,big h]
    · exact grid [] rfl (by simp [cost];omega)
  | cons i s ih =>
    rw [Bound] at hf
    have low (u : Mask) (hu : u.length = s.length) :
        L (face f false u) = z :=
      ih hf.1 z big (fun v hv h => grid (false::v) (by simp [hv]) (by simpa [cost] using h)) u hu
    cases t with
    | nil => simp at ht
    | cons b t =>
      simp only [List.length_cons,Nat.succ.injEq] at ht
      cases b with
      | false => exact low t ht
      | true =>
        have e : L (diff f t) = 0 := by
          refine ih hf.2.2 0 (fun _ => rfl) ?_ t ht
          intro v hv h
          have a := low v hv
          unfold face at a
          rw [diff,map_sub,a,grid (true::v) (by simp [hv]) (by simp [cost];omega),sub_self]
        have a := low t ht
        unfold face at a
        rw [diff,map_sub,a] at e
        exact sub_eq_zero.mp e

/-- The first coordinate is the gain above the order of the base root.
    The second is the actual correction minus 1. -/
def applyMask : List (ℕ × R) → R → Mask → R
  | (_,x)::s, a, b::t => applyMask s (if b then a*(1+x) else a) t
  | _, a, _ => a

def costs (s : List (ℕ × R)) := s.map Prod.fst

theorem mask_sub (s : List (ℕ × R)) (a b : R) (t : Mask) :
    applyMask s a t - applyMask s b t = applyMask s (a-b) t := by
  induction s generalizing a b t with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨i,x⟩ := p
    cases t with
    | nil => rfl
    | cons h t => cases h <;> simp [applyMask,ih,sub_mul]

def Weights (F : Filtration R) (b : ℕ) (s : List (ℕ × R)) :=
  ∀ p ∈ s, F.mem (b + p.1) p.2

theorem mask_high {s : List (ℕ × R)} {a : R} {b : ℕ}
    (wt : Weights F b s) (ha : F.mem n a) : Bound F n (costs s) (applyMask s a) := by
  induction s generalizing n a with
  | nil => exact ha
  | cons p s ih =>
    obtain ⟨i,x⟩ := p
    have xi : F.mem (b+i) x := wt (i,x) (by simp)
    have hx : F.mem (n+i) (a*x) := F.mono (by omega) (F.mul ha xi)
    have ht : Weights F b s := fun p hp => wt p (List.mem_cons_of_mem _ hp)
    have hay : F.mem n (a*(1+x)) := by
      rw [mul_add,mul_one]
      exact F.add ha (F.mono (by omega) hx)
    change Bound F n (i :: costs s) _
    rw [Bound]
    refine ⟨ih ht ha,ih ht hay,?_⟩
    rw [show diff (applyMask ((i,x)::s) a) = applyMask s (a*x) by
      funext t; simp [diff,applyMask,mask_sub,mul_add]]
    exact ih ht hx

theorem mask_aug {s : List (ℕ × R)} {a : R} {b : ℕ}
    (wt : Weights F b s) (ha : F.mem b (a-1)) (h0 : ∀ r, F.mem 0 r) :
    Bound F b (costs s) (fun t => applyMask s a t - 1) := by
  induction s generalizing a with
  | nil => exact ha
  | cons p s ih =>
    obtain ⟨i,x⟩ := p
    have xi : F.mem (b+i) x := wt (i,x) (by simp)
    have hx : F.mem (b+i) (a*x) := by simpa using F.mul (h0 a) xi
    have ht : Weights F b s := fun p hp => wt p (List.mem_cons_of_mem _ hp)
    have hay : F.mem b (a*(1+x)-1) := by
      rw [mul_add,mul_one,add_sub_right_comm]
      exact F.add ha (F.mono (by omega) hx)
    change Bound F b (i :: costs s) _
    rw [Bound]
    refine ⟨ih ht ha,ih ht hay,?_⟩
    rw [show diff (fun t => applyMask ((i,x)::s) a t - 1) = applyMask s (a*x) by
      funext t; simp [diff,applyMask,mask_sub,mul_add]]
    exact mask_high ht hx

/-- Only evaluations with cost at most d-5b are needed. -/
theorem signed_grid {B : Type*} [AddCommGroup B] {s : List (ℕ × R)} {a : R} {b : ℕ}
    (d : ℕ) (hbase : 5*b ≤ d) (kill : ∀ x, F.mem (d+1) x → x = 0)
    (wt : Weights F b s) (ha : F.mem b (a-1)) (h0 : ∀ r, F.mem 0 r)
    (L : R →+ B) (z : B)
    (grid : ∀ t : Mask, t.length = s.length → cost (costs s) t ≤ d-5*b →
      L (log2 ((applyMask s a t - 1)^5)) = z)
    (t : Mask) (ht : t.length = s.length) :
    L (log2 ((applyMask s a t - 1)^5)) = z := by
  apply extend_eval L d kill (mask_aug wt ha h0).logarithm z (by omega) _ t
  · simpa [costs] using ht
  · intro v hv h
    exact grid v (by simpa [costs] using hv) (by omega)
end Burnside.CostGrid
#print axioms Burnside.CostGrid.signed_grid
