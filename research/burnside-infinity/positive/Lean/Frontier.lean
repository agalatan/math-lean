-- codex-2f29
import Burnside5.Core.Free
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.FreeMonoid.Basic

/-! A finite positive-word test with a moving boundary. -/
namespace Frontier
open Burnside5.Burnside Filter
abbrev W := FreeMonoid Bool
abbrev letter := @FreeMonoid.of Bool
def len (w : W) := w.toList.length

@[simp] theorem len_mul (u v : W) : len (u*v) = len u + len v := by simp [len]
@[simp] theorem len_one : len 1 = 0 := rfl
@[simp] theorem len_letter (i : Bool) : len (letter i) = 1 := rfl

/-- Only the restriction of the relation to the ball of radius n matters. -/
structure Stage (n : ℕ) where
  rel : W → W → Prop
  equiv : Equivalence rel
  left : ∀ i u v, len u < n → len v < n →
    (rel (letter i * u) (letter i * v) ↔ rel u v)
  right : ∀ i u v, len u < n → len v < n →
    (rel (u * letter i) (v * letter i) ↔ rel u v)
  fifth : ∀ w : W, len (w^5) ≤ n → rel (w^5) 1

/-- Forced equality is the intersection of valid local equivalences. -/
def forced (n : ℕ) (u v : W) : Prop := ∀ S : Stage n, S.rel u v

def ev : W →* Free.B := FreeMonoid.lift (fun b => if b then Free.y else Free.x)

def actual (n : ℕ) : Stage n where
  rel u v := ev u = ev v
  equiv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  left i u v _ _ := by simp
  right i u v _ _ := by simp
  fifth w _ := by rw [map_pow, Free.five, map_one]

theorem sound {n : ℕ} {u v : W} (h : forced n u v) : ev u = ev v :=
  h (actual n)

theorem full : Function.Surjective ev := by
  intro b
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective Free.relations b
  change ∃ w, ev w = Free.π t
  induction t using FreeGroup.induction_on with
  | one => exact ⟨1,by rw [map_one,map_one]⟩
  | of i => exact ⟨letter i,by cases i <;> simp [ev,letter,Free.x,Free.y]⟩
  | inv_of i ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w^4, ?_⟩
    rw [map_pow, hw, map_inv, eq_inv_iff_mul_eq_one, ← pow_succ, Free.five]
  | mul u v hu hv =>
    obtain ⟨s,hs⟩ := hu
    obtain ⟨t,ht⟩ := hv
    exact ⟨s*t,by rw [map_mul,hs,ht,map_mul]⟩

private def limit (u v : W) : Prop := ∀ᶠ n in atTop, forced n u v
private theorem lrefl (u : W) : limit u u :=
  Eventually.of_forall fun _ S => S.equiv.refl _
private theorem ltrans {u v w : W} (h : limit u v) (k : limit v w) : limit u w :=
  (Eventually.and h k).mono (fun _ z S => S.equiv.trans (z.1 S) (z.2 S))

private theorem side (i : Bool) {u v : W} (h : limit u v) :
    limit (letter i*u) (letter i*v) ∧ limit (u*letter i) (v*letter i) := by
  unfold limit at *
  constructor
  · filter_upwards [h,eventually_gt_atTop (len u),eventually_gt_atTop (len v)]
      with n h a b using fun S => (S.left i u v a b).mpr (h S)
  · filter_upwards [h,eventually_gt_atTop (len u),eventually_gt_atTop (len v)]
      with n h a b using fun S => (S.right i u v a b).mpr (h S)

private theorem extend (s : W) {u v : W} (h : limit u v) :
    limit (s*u) (s*v) ∧ limit (u*s) (v*s) := by
  induction s using FreeMonoid.inductionOn generalizing u v with
  | one => simpa
  | of i => exact side i h
  | mul a b ha hb =>
    constructor
    · simpa only [mul_assoc] using (ha (hb h).1).1
    · simpa only [mul_assoc] using (hb (ha h).2).2

private def cong : Con W where
  r := limit
  iseqv := ⟨lrefl, fun h => Eventually.mono h (fun _ he S => S.equiv.symm (he S)), ltrans⟩
  mul' := fun {_u v s _t} h k => ltrans (extend s h).2 (extend v k).1

private theorem qfive (x : cong.Quotient) : x^5 = 1 := by
  obtain ⟨w,rfl⟩ := Con.mk'_surjective x
  rw [← map_pow, ← map_one cong.mk']
  apply cong.eq.mpr
  change limit (w^5) 1
  exact (eventually_ge_atTop (len (w^5))).mono fun _ h S => S.fifth w h

/-- Every actual equality is forced at every sufficiently large finite stage. -/
theorem complete {u v : W} (h : ev u = ev v) :
    ∀ᶠ n in atTop, forced n u v := by
  let : Group cong.Quotient := { (inferInstance : Monoid cong.Quotient) with
    inv := fun z => z^4
    inv_mul_cancel := fun z => by change z^4 * z = 1; rw [← pow_succ,qfive] }
  let f := Free.lift qfive (cong.mk' (letter false)) (cong.mk' (letter true))
  have ident : f.comp ev = cong.mk' := by
    apply FreeMonoid.hom_eq
    intro i
    cases i <;> simp [ev,f,letter]
    · exact Free.lift_x qfive (cong.mk' (letter false)) (cong.mk' (letter true))
    · exact Free.lift_y qfive (cong.mk' (letter false)) (cong.mk' (letter true))
  have e := congrArg f h
  change f.comp ev u = f.comp ev v at e
  rw [ident] at e
  exact cong.eq.mp e

#print axioms complete
end Frontier
