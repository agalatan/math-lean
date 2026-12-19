-- Burnside5/Core/OrbitSearch.lean
import Burnside5.Core.FCTransfer

namespace Burnside5

/-!
A finite family of equality tests for each radius. If the exponent-five free
group is infinite, every successive radius gives a new conjugate of Ω.
These cardinalities concern group elements, not freely reduced strings.
-/
namespace Burnside.OrbitSearch
open Subgroup
variable {G : Type*} [Group G] {x y z : G}

/-- Conjugate using at most n positive letters. -/
def ball (x y z : G) : ℕ → Set G
  | 0 => {z}
  | n+1 => let s := ball x y z n
           s ∪ (fun w => cj w x) '' s ∪ (fun w => cj w y) '' s

theorem finite_ball (x y z : G) (n : ℕ) : (ball x y z n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton _
  | succ n ih => exact (ih.union (ih.image _)).union (ih.image _)

theorem sub_next (x y z : G) (n : ℕ) : ball x y z n ⊆ ball x y z (n+1) :=
  fun _ h => Or.inl (Or.inl h)

theorem start (x y z : G) (n : ℕ) : z ∈ ball x y z n := by
  induction n with
  | zero => exact Set.mem_singleton z
  | succ n ih => exact sub_next _ _ _ n ih

private theorem close_mul {a b : G} {s : Set G}
    (ha : ∀ w ∈ s, cj w a ∈ s) (hb : ∀ w ∈ s, cj w b ∈ s) :
    ∀ w ∈ s, cj w (a*b) ∈ s := by
  intro w hw
  rw [show cj w (a*b) = cj (cj w a) b by unfold cj; group]
  exact hb _ (ha _ hw)

theorem stable (five : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    {n : ℕ} (e : ball x y z n = ball x y z (n+1)) :
    (conjugatesOf z).Finite := by
  let s := ball x y z n
  have move (t : G) (ht : t ∈ closure ({x,y} : Set G)) : ∀ w ∈ s, cj w t ∈ s := by
    induction ht using Subgroup.closure_induction with
    | mem a ha =>
      intro w hw
      change cj w a ∈ ball x y z n
      rw [e]
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact Or.inl (Or.inr ⟨w,hw,rfl⟩)
      · obtain rfl := Set.mem_singleton_iff.mp ha
        exact Or.inr ⟨w,hw,rfl⟩
    | one => intro w hw; simpa [cj] using hw
    | mul _ _ _ _ ha hb => exact close_mul ha hb
    | inv a _ ha =>
      have he : a⁻¹ = a*a*a*a := inv_eq_of_mul_eq_one_left (by
        simpa only [pow_succ,pow_zero,one_mul] using five a)
      rw [he]
      exact close_mul (close_mul (close_mul ha ha) ha) ha
  apply (finite_ball x y z n).subset
  intro v hv
  obtain ⟨t,rfl⟩ := isConj_iff.mp hv
  simpa only [cj,inv_inv] using move t⁻¹ (by rw [gen]; exact mem_top _) z (start _ _ _ n)

theorem strict_growth (five : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (inf : ¬ (conjugatesOf z).Finite) (n : ℕ) :
    (ball x y z n).ncard < (ball x y z (n+1)).ncard := by
  apply Set.ncard_lt_ncard _ (finite_ball _ _ _ _)
  exact Set.ssubset_iff_subset_ne.mpr
    ⟨sub_next _ _ _ _,fun h => inf (stable five gen h)⟩

theorem growth (five : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (inf : ¬ (conjugatesOf z).Finite) (n : ℕ) : n < (ball x y z n).ncard := by
  induction n with
  | zero => rw [ball,Set.ncard_singleton]; exact Nat.zero_lt_one
  | succ n ih => exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (strict_growth five gen inf n)

theorem ball_subset (x y z : G) (n : ℕ) : ball x y z n ⊆ conjugatesOf z := by
  induction n with
  | zero =>
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact IsConj.refl _
  | succ n ih =>
    intro a ha
    have step {b : G} (t : G) (hb : b ∈ ball x y z n) : cj b t ∈ conjugatesOf z := by
      exact (show IsConj z b from ih hb).trans (isConj_iff.mpr ⟨t⁻¹,by simp [cj]⟩)
    rcases ha with (ha | ⟨b,hb,rfl⟩) | ⟨b,hb,rfl⟩
    · exact ih ha
    · exact step x hb
    · exact step y hb

theorem finite_orbit_iff (five : Five G) (gen : closure ({x,y} : Set G) = ⊤) (z : G) :
    (conjugatesOf z).Finite ↔ ∃ n : ℕ, (ball x y z n).ncard ≤ n := by
  constructor
  · intro h
    exact ⟨(conjugatesOf z).ncard, Set.ncard_le_ncard (ball_subset _ _ _ _) h⟩
  · rintro ⟨n,hn⟩
    by_contra hi
    exact Nat.not_lt_of_le hn (growth five gen hi n)

open Free

/-- S₀ consists of the marked word Ω. At each step adjoin the conjugates
by x and by y of every element seen so far. -/
def S : ℕ → Set B := ball Free.x Free.y (Words.omega Free.x Free.y)

/-- No bound on orders or nilpotency classes of finite groups is used.
The radius n is quantified existentially. -/
theorem finite_iff_small_ball : Finite B ↔ ∃ n : ℕ, (S n).ncard ≤ n :=
  GenLaw.free_finite_iff_marked_finite_orbit.trans
    (finite_orbit_iff Free.five Free.generated _)

theorem infinite_strict_growth (hi : ¬ Finite B) (n : ℕ) :
    (S n).ncard < (S (n+1)).ncard :=
  strict_growth Free.five Free.generated
    (fun h => hi (GenLaw.free_finite_iff_marked_finite_orbit.mpr h)) n

end Burnside.OrbitSearch

end Burnside5
