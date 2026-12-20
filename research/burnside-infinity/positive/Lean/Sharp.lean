import OrbitColor
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
/-! Arity four cannot force exponent five via invariant relations. -/
namespace OrbitColor
open Burnside5.Burnside
abbrev F := ZMod 5
abbrev Pt := F × F

def shift (c : F) (p : F → F) : Equiv.Perm Pt where
  toFun x := (x.1 + c, x.2 + p x.1)
  invFun x := (x.1 - c, x.2 - p (x.1 - c))
  left_inv x := by simp
  right_inv x := by simp

theorem shift_apply (c : F) (p : F → F) (x : Pt) :
    shift c p x = (x.1+c,x.2+p x.1) := rfl

def balanced : Subgroup (Equiv.Perm Pt) where
  carrier := {g | ∃ (c : F) (p : F → F), (∑ i, p i) = 0 ∧ g = shift c p}
  one_mem' := ⟨0,fun _ => 0, by simp, by ext x <;> simp [shift_apply]⟩
  mul_mem' := by
    rintro a b ⟨c,p,hp,rfl⟩ ⟨d,q,hq,rfl⟩
    refine ⟨d+c, fun i => q i + p (i+d), ?_, ?_⟩
    · rw [Finset.sum_add_distrib, hq, zero_add]
      exact (Equiv.sum_comp (Equiv.addRight d) p).trans hp
    · ext x <;> simp [shift_apply, add_assoc]
  inv_mem' := by
    rintro a ⟨c,p,hp,rfl⟩
    refine ⟨-c, fun i => -p (i-c), ?_, ?_⟩
    · simp only [Finset.sum_neg_distrib, sub_eq_add_neg]
      rw [show (∑ i, p (i + -c)) = 0 from (Equiv.sum_comp (Equiv.addRight (-c)) p).trans hp,
        neg_zero]
    · apply Equiv.Perm.ext
      intro x
      change (x.1-c,x.2-p (x.1-c)) = _
      simp [shift_apply, sub_eq_add_neg]

private theorem five_sum (x c : F) (p : F → F) (h : ∑ i, p i = 0) :
    p x + p (x+c) + p (x+c+c) + p (x+c+c+c) + p (x+c+c+c+c) = 0 := by
  by_cases e : c = 0
  · subst c
    simp only [add_zero]
    exact (by decide : ∀ t : F, t+t+t+t+t = 0) (p x)
  let f : Fin 5 → F := fun j => x + (j.val : F) * c
  have bi : Function.Bijective f := by
    exact (by decide : ∀ a b : F, b ≠ 0 →
      Function.Bijective (fun j : Fin 5 => a + (j.val : F) * b)) x c e
  have hh := ((Equiv.ofBijective f bi).sum_comp p).trans h
  rw [Fin.sum_univ_five] at hh
  change p (f 0) + p (f 1) + p (f 2) + p (f 3) + p (f 4) = 0 at hh
  have id : ∀ a b : F, let k := fun j : Fin 5 => a + (j.val : F) * b;
                          k 0 = a ∧ k 1 = a+b ∧ k 2 = a+b+b ∧
                          k 3 = a+b+b+b ∧ k 4 = a+b+b+b+b := by decide
  obtain ⟨h0,h1,h2,h3,h4⟩ := id x c
  simpa only [f,h0,h1,h2,h3,h4] using hh

theorem five_balanced : Five balanced := by
  rintro ⟨g,c,p,hp,rfl⟩
  apply Subtype.ext
  change shift c p ^ 5 = 1
  apply Equiv.Perm.ext
  rintro ⟨x,y⟩
  simp only [pow_succ', pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
    shift_apply, Prod.mk.injEq]
  exact ⟨(by decide : ∀ a b : F, a+b+b+b+b+b = a) x c, by
    simpa only [add_assoc,add_zero] using congrArg (y + ·) (five_sum x c p hp)⟩

def lamp : Equiv.Perm Pt := shift 0 (fun i => if i = 0 then 1 else 0)
def step : Equiv.Perm Pt := shift 1 (fun _ => 0)

theorem lamp_five : lamp^5 = 1 := by
  apply Equiv.Perm.ext
  exact (by decide : ∀ x : Pt, (lamp^5) x = x)

theorem step_balanced : step ∈ balanced := ⟨1,fun _ => 0,by simp,rfl⟩

theorem not_five : (step * lamp)^5 ≠ 1 := by
  intro h
  have he := congrArg (fun s : Equiv.Perm Pt => s (0,0)) h
  exact absurd he (by decide)

theorem local_four (x : Fin 4 → Pt) : ∃ g ∈ balanced, g ∘ x = lamp ∘ x := by
  have ns : ¬ Function.Surjective (fun i => (x i).1) := by
    intro hs
    have e := Fintype.card_le_of_surjective _ hs
    rw [Fintype.card_fin, ZMod.card] at e
    exact (by decide : ¬5 ≤ 4) e
  unfold Function.Surjective at ns
  push Not at ns
  obtain ⟨j,hj⟩ := ns
  refine ⟨shift 0 (fun i => (if i=0 then 1 else 0) - (if i=j then 1 else 0)),
    ⟨_,_, ?_,rfl⟩, ?_⟩
  · simp [Finset.sum_sub_distrib]
  · funext i
    simp [lamp,shift_apply,hj i]

theorem arity_four {Y : Type} (C : (Fin 4 → Pt) → Y)
    (h : ∀ g ∈ balanced, ∀ x, C (g ∘ x) = C x) :
    (∀ x, C (step ∘ x) = C x) ∧ (∀ x, C (lamp ∘ x) = C x) ∧ (step * lamp)^5 ≠ 1 := by
  refine ⟨h _ step_balanced, fun x => ?_, not_five⟩
  obtain ⟨g,hg,e⟩ := local_four x
  rw [← e, h g hg]

#print axioms five_balanced
#print axioms lamp_five
#print axioms arity_four
end OrbitColor
