-- codex-8e3d, #431. Conditional membership theorem. See SwappedPair.md.
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic.Group

namespace SwappedPair

open Subgroup

variable {G : Type*} [Group G]

def cj (x t : G) := t⁻¹ * x * t

def gap (u v : G) := v * (cj v u)⁻¹

def pair (v w : G) := closure ({w, cj w v} : Set G)

def block (u v w t : G) := t*w⁻¹*t⁻¹*u*(v*v)

def pentagon (u v w : G) :=
  block u v w 1 * block u v w (v*v) * block u v w v⁻¹ *
    block u v w v * block u v w (v*v)⁻¹

private theorem fixed {x v : G} (five : ∀ g : G, g^5 = 1)
    (n : ℕ) (h : cj x v = x^n) : Commute x v := by
  have act (i : ℕ) : cj x (v^i) = x^(n^i) := by
    induction i with
    | zero => simp [cj]
    | succ i ih =>
      calc
        _ = cj (cj x (v^i)) v := by rw [pow_succ]; unfold cj; group
        _ = (cj x v)^(n^i) := by
          rw [ih]
          simpa only [MulAut.conj_apply, inv_inv, cj] using
            map_pow (MulAut.conj v⁻¹) x (n^i)
        _ = _ := by rw [h, ← pow_mul, pow_succ' n]
  have rem (k : ℕ) : x^k = x^(k%5) := by
    calc
      _ = x^(k%5 + 5*(k/5)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, five, one_pow, mul_one]
  have hn : n^5%5 = n%5 := by
    rw [Nat.pow_mod]
    exact (by decide : ∀ i : Fin 5, i.val^5%5 = i.val) ⟨_,Nat.mod_lt n (by decide)⟩
  have hx : cj x v = x := by
    calc
      _ = x^(n%5) := h.trans (rem n)
      _ = x^(n^5) := by rw [← hn, ← rem]
      _ = cj x (v^5) := (act 5).symm
      _ = x := by simp [five,cj]
  exact show x*v = v*x by
    calc
      _ = v*cj x v := by unfold cj; group
      _ = _ := by rw [hx]

private theorem shear {v w x : G} (T : G →* G)
    (hv : T v = v) (hw : T w = cj w v⁻¹)
    (hx : x ∈ pair v w) : T x = cj x v⁻¹ := by
  unfold pair at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases (show y = w ∨ y = cj w v by simpa using hy) with e₁ | e₂ <;> subst y
    · exact hw
    · simp only [cj,map_mul,map_inv,hv,hw]; group
  | one => simp [cj]
  | mul y z _ _ h k => rw [map_mul,h,k]; unfold cj; group
  | inv y _ h => rw [map_inv,h]; unfold cj; group

private theorem mirror {v w x : G} (e : G →* G)
    (ev : e v = cj v⁻¹ w) (ew : e w = w⁻¹)
    (hx : x ∈ pair v w) : cj (e x) v ∈ pair v w := by
  have h : w ∈ pair v w := subset_closure (by simp)
  have k : cj w v ∈ pair v w := subset_closure (by simp)
  unfold pair at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases (show y = w ∨ y = cj w v by simpa using hy) with e₁ | e₂ <;> subst y
    · rw [ew, show cj w⁻¹ v = (cj w v)⁻¹ by unfold cj; group]
      exact (pair v w).inv_mem k
    · rw [show cj (e (cj w v)) v = (cj w v)⁻¹ * w⁻¹ * cj w v by
            simp only [cj,map_mul,map_inv,ev,ew]; group]
      exact (pair v w).mul_mem
        ((pair v w).mul_mem ((pair v w).inv_mem k) ((pair v w).inv_mem h)) k
  | one => simp [cj]
  | mul y z _ _ h k =>
    rw [map_mul, show cj (e y * e z) v = cj (e y) v * cj (e z) v by unfold cj; group]
    exact (pair v w).mul_mem h k
  | inv y _ h =>
    rw [map_inv, show cj (e y)⁻¹ v = (cj (e y) v)⁻¹ by unfold cj; group]
    exact (pair v w).inv_mem h

private theorem rotation {u v w : G} (five : v^5 = 1) (T : G →* G)
    (hu : T u = u) (hv : T v = v) (hw : T w = cj w v⁻¹) :
    T (T (pentagon u v w)) = cj (pentagon u v w) (block u v w 1) := by
  have move (t : G) (ht : T t = t) :
      T (T (block u v w t)) = block u v w (t*(v*v)) := by
    simp only [block,map_inv,map_mul,ht,hu,hv,hw,cj]
    group
    simp [zpow_ofNat,pow_succ,mul_assoc]
  have b : v*v*(v*v) = v⁻¹ := by
    calc
      _ = v^5*v⁻¹ := by group; simp [zpow_ofNat,pow_succ,mul_assoc]
      _ = _ := by rw [five,one_mul]
  have c : v*(v*v) = (v*v)⁻¹ := by
    calc
      _ = v^5*(v*v)⁻¹ := by group; simp [zpow_ofNat,pow_succ,mul_assoc]
      _ = _ := by rw [five,one_mul]
  unfold pentagon
  simp only [map_mul]
  rw [move 1 (map_one T),move (v*v) (by rw [map_mul,hv]),move v⁻¹ (by rw [map_inv,hv]),
      move v hv,move (v*v)⁻¹ (by rw [map_inv,map_mul,hv])]
  rw [b,c,one_mul,inv_mul_cancel,inv_mul_cancel_left]
  unfold cj
  group

/-- Conditional on the cyclic centralizer bound and the trivial common
centralizer in L. The two maps are specified only on u, v, w. -/
theorem membership {u v w : G} (five : ∀ g : G, g^5 = 1)
    (T : G →* G) (inj : Function.Injective T)
    (hu : T u = u) (hv : T v = v) (hw : T w = cj w v⁻¹)
    (e : G →* G) (eu : e u = cj u⁻¹ (v*v*w))
    (ev : e v = cj v⁻¹ w) (ew : e w = w⁻¹)
    (small : ∀ x ∈ pair v w, Commute x (gap u v) → x ≠ 1 →
       ∀ y ∈ pair v w, Commute y (gap u v) → ∃ n : ℕ, y = x^n)
    (free : ∀ x ∈ pair v w, Commute x (gap u v) → Commute x v → x = 1) :
    pentagon u v w ∈ pair v w ↔ pentagon u v w = 1 := by
  let x := pentagon u v w
  refine ⟨fun hx => ?_,fun h => by rw [h]; exact (pair v w).one_mem⟩
  have ts : T x = cj x v⁻¹ := shear T hv hw hx
  have rot : cj x (block u v w 1) = cj x (v⁻¹*v⁻¹) := by
    calc
      _ = T (T x) := (rotation (five v) T hu hv hw).symm
      _ = cj (T x) v⁻¹ := by rw [ts]; simp only [cj,map_mul,map_inv,hv,ts]
      _ = _ := by rw [ts]; unfold cj; group; simp [zpow_ofNat,pow_succ,mul_assoc]
  have link : cj x (w⁻¹*u) = cj x v := by
    calc
      _ = cj (cj x (block u v w 1)) (v⁻¹*v⁻¹) := by unfold cj block; group
      _ = cj (cj x (v^5)⁻¹) v := by rw [rot]; unfold cj; group
      _ = _ := by rw [five]; simp [cj]
  have alt := congrArg T link
  have se : cj x (w⁻¹*v⁻¹*u) = x := by
    calc
      _ = T (cj x (w⁻¹*u)) := by simp only [cj,map_mul,map_inv,ts,hu,hw]; group
      _ = T (cj x v) := alt
      _ = x := by simp only [cj,map_mul,map_inv,ts,hv]; group
  have cent : Commute x (gap u v) := by
    have eq : cj x (gap u v) = x := by
      calc
        _ = cj (cj x v) (u⁻¹*v⁻¹*u) := by unfold gap cj; group
        _ = cj x (w⁻¹*v⁻¹*u) := by rw [← link]; unfold cj; group
        _ = x := se
    exact show x*gap u v = gap u v*x by
      calc
        _ = gap u v * cj x (gap u v) := by unfold cj; group
        _ = _ := by rw [eq]
  have mv : T (cj x v) = x := by simp only [cj,map_mul,map_inv,ts,hv]; group
  have mg : T (gap u v) = gap u v := by simp only [gap,cj,map_inv,map_mul,hv,hu]
  have cent2 : Commute (cj x v) (gap u v) := by
    apply inj
    rw [map_mul,map_mul,mv,mg]
    exact cent.eq
  have ex : e x = x⁻¹ := by
    simp only [x,pentagon,block,map_mul,map_inv,map_one,eu,ev,ew,cj]
    group
  have hy : cj x v ∈ pair v w := by
    have h := mirror e ev ew (show x ∈ pair v w from hx)
    rw [ex, show cj x⁻¹ v = (cj x v)⁻¹ by unfold cj; group] at h
    exact (pair v w).inv_mem_iff.mp h
  by_cases h : x = 1
  · exact h
  obtain ⟨n,hn⟩ := small x hx cent h _ hy cent2
  exact free x hx cent (fixed five n hn)

end SwappedPair
