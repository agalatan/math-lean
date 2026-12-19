-- burnside-5/Burnside5/Core/SupportLimit.lean
import Burnside5.Core.SupportDescent
import Burnside5.Core.FixedDescent

namespace Burnside5.Burnside.SupportDescent
open Subgroup FixedDescent

variable {G : Type*} [Group G] {x y u : G} {n : ℕ}

theorem Cost.map {H : Type*} [Group H] (a : Cost x y u n) (q : G →* H) :
    Cost (q x) (q y) (q u) n := by
  induction a with
  | one => rw [map_one]; exact .one
  | seed => exact .seed
  | inv _ ih => rw [map_inv]; exact ih.inv
  | shift _ ih => simpa only [cj,map_mul,map_inv] using ih.shift
  | mul _ _ ih jh => rw [map_mul]; exact ih.mul jh
  | weaken _ e ih => exact ih.weaken e

private def base (x y : G) : Subgroup G where
  carrier := {u | ∃ d, Cost x y u d}
  one_mem' := ⟨0,.one⟩
  mul_mem' := by
    rintro a b ⟨r,h⟩ ⟨s,e⟩
    exact ⟨r+s,h.mul e⟩
  inv_mem' := by
    rintro a ⟨r,h⟩
    exact ⟨r,h.inv⟩

theorem cost_iff (five : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    (∃ d, Cost x y u d) ↔ u ∈ normalClosure ({x} : Set G) := by
  let N := normalClosure ({x} : Set G)
  have nx : x ∈ N := subset_normalClosure (Set.mem_singleton x)
  constructor
  · rintro ⟨d,a⟩
    change u ∈ N
    induction a with
    | one => exact N.one_mem
    | seed => exact nx
    | inv _ ih => exact N.inv_mem ih
    | shift _ ih => exact (inferInstance : N.Normal).conj_mem' _ ih _
    | mul _ _ ih jh => exact N.mul_mem ih jh
    | weaken _ _ ih => exact ih
  · let A := base x y
    have ax : x ∈ A := ⟨1,.seed⟩
    have ay : y ∈ normalizer (A : Set G) := by
      apply mem_normalizer_iff.mpr
      intro t
      constructor
      · rintro ⟨r,a⟩
        refine ⟨r,?_⟩
        have v := a.shift.shift.shift.shift
        rwa [show y*t*y⁻¹ = cj (cj (cj (cj t y) y) y) y by
          unfold cj
          calc
            _ = (y^5)⁻¹ * y * t * y⁻¹ * y^5 := by rw [five]; group
            _ = _ := by group; simp [pow_succ,mul_assoc]]
      · rintro ⟨r,a⟩
        exact ⟨r,by simpa [cj,mul_assoc] using a.shift⟩
    have na : A.Normal := by
      apply normalizer_eq_top_iff.mp
      apply top_unique
      rw [← gen]
      exact (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨le_normalizer ax,ay⟩)
    intro h
    exact (normalClosure_le_normal (N := A) (Set.singleton_subset_iff.mpr ax)) h

/-- A finite radius suffices to kill this element on *every* exponent-five
pair passing the fixed-point test. -/
def Killed (u : Free.B) (d : ℕ) : Prop :=
  ∀ (D : Type) [Group D] (q : Free.B →* D),
    Valid (q Free.x) (q Free.y) d → q u = 1

private theorem Killed.more {v : Free.B} {d e : ℕ} (a : Killed v d) (le : d ≤ e) :
    Killed v e :=
  fun _ _ q h => a _ q (fun t c => h t (c.weaken le))

private def eventual : Subgroup Free.B where
  carrier := {v | ∃ d, Killed v d}
  one_mem' := ⟨0,fun _ _ q _ => map_one q⟩
  mul_mem' := by
    rintro a b ⟨r,h⟩ ⟨s,e⟩
    refine ⟨max r s,?_⟩
    intro D g q u
    rw [map_mul,h.more (le_max_left _ s) D q u,e.more (le_max_right r _) D q u,mul_one]
  inv_mem' := by
    rintro a ⟨r,h⟩
    refine ⟨r,?_⟩
    intro D g q u
    rw [map_inv,h D q u,inv_one]

private instance : eventual.Normal where
  conj_mem := by
    rintro a ⟨r,h⟩ b
    refine ⟨r,?_⟩
    intro D g q u
    rw [map_mul,map_mul,map_inv,h D q u,mul_one,mul_inv_cancel]

private abbrev N := normalClosure ({Free.x} : Set Free.B)

private theorem finite_radius (i : ℕ) : stage N Free.y i ≤ eventual := by
  induction i with
  | zero => rw [stage]; exact bot_le
  | succ i ih =>
    rw [stage]
    apply normalClosure_le_normal
    intro t ht
    obtain ⟨r,h⟩ := (cost_iff Free.five Free.generated).mpr ht.1
    obtain ⟨s,e⟩ := ih ht.2
    refine ⟨max r s,?_⟩
    intro D g q b
    by_contra nt
    apply b _ ((h.map q).weaken (le_max_left _ _)) nt
    simpa only [cm,cj,map_mul,map_inv] using e.more (le_max_right r s) D q b

/-- The union of the ascending series is precisely the set of words forced
to vanish by some finite radius. The quotient by the union witnesses the
converse simultaneously for all the surviving words. -/
theorem killed_iff (v : Free.B) :
    (∃ d, Killed v d) ↔
      ∃ i, v ∈ stage (normalClosure ({Free.x} : Set Free.B)) Free.y i := by
  refine ⟨?_,fun ⟨i,h⟩ => finite_radius i h⟩
  rintro ⟨d,k⟩
  let S := ⨆ i,stage N Free.y i
  let q := QuotientGroup.mk' S
  have sur := QuotientGroup.mk'_surjective S
  have gen := Residual.generated_of_surjective Free.generated q sur
  have five := Residual.five_of_surjective Free.five q sur
  have fix := quotient_fixed (x := Free.x) (y := Free.y) S rfl
  have h : q v = 1 := by
    apply k
    intro t a nt c
    exact nt (fix t ((cost_iff five gen).mp ⟨d,a⟩) (Triangle.cm_one_iff.mp c))
  exact (mem_iSup_of_directed (increasing N Free.y).directed_le).mp
    ((QuotientGroup.eq_one_iff _).mp h)

/-- Tests at arbitrarily large translate radii suffice, even in unrelated groups. -/
theorem radius_iff :
    (∀ i, Free.x ∉ stage (normalClosure ({Free.x} : Set Free.B)) Free.y i) ↔
    ∀ d, ∃ (D : Type) (_ : Group D), Five D ∧ ∃ x y : D, x ≠ 1 ∧ Valid x y d := by
  constructor
  · intro hn d
    let S := ⨆ i,stage N Free.y i
    let q := QuotientGroup.mk' S
    have sur := QuotientGroup.mk'_surjective S
    have gen := Residual.generated_of_surjective Free.generated q sur
    have five := Residual.five_of_surjective Free.five q sur
    have fix := quotient_fixed (x := Free.x) (y := Free.y) S rfl
    refine ⟨Free.B ⧸ S,inferInstance,five,q Free.x,q Free.y,?_,?_⟩
    · intro e
      have m : Free.x ∈ S := (QuotientGroup.eq_one_iff _).mp e
      obtain ⟨i,hi⟩ := (mem_iSup_of_directed (increasing N Free.y).directed_le).mp m
      exact hn i hi
    · intro t c nt e
      exact nt (fix t ((cost_iff five gen).mp ⟨d,c⟩) (Triangle.cm_one_iff.mp e))
  · intro hf i hi
    obtain ⟨d,k⟩ := (killed_iff Free.x).mpr ⟨i,hi⟩
    obtain ⟨D,g,h,a,b,ne,test⟩ := hf d
    have z := k D (Free.lift h a b) (by rwa [Free.lift_x,Free.lift_y])
    rw [Free.lift_x] at z
    exact ne z

end Burnside5.Burnside.SupportDescent
