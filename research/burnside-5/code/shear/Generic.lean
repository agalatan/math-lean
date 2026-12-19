-- codex-8e3d, #86. Right conjugation in groups of exponent dividing five.
import Burnside5.Core.Base
import Mathlib.GroupTheory.CosetCover
import Mathlib.Order.Filter.Ultrafilter.Basic

namespace Burnside5.Burnside.Generic
open Filter Subgroup
open scoped Pointwise

variable {G F I : Type*} [Group G] [Group F] {x y t : G}

private theorem move (h : Commute x y) (t : G) : Commute (cj x t) (cj y t) := by
  simpa only [MulAut.conj_apply, inv_inv, cj] using h.map (MulAut.conj t⁻¹)

private theorem row (five : Five G) (a t : G) :
    a * cj a t * cj a (t^2) * cj a (t^3) * cj a (t^4) = 1 := by
  calc
    _ = (a*t⁻¹)^5 * t^5 := by
      unfold cj
      simp only [pow_succ,pow_zero,one_mul]
      group
    _ = 1 := by rw [five, five, one_mul]

private theorem diagonal (five : Five G) (h : Commute x (cj x t)) :
    Commute x (cj x (t^2)) := by
  have cd := move h (t^2)
  rw [show cj (cj x t) (t^2) = cj x (t^3) by unfold cj; group] at cd
  have e := row five x (t^2)
  rw [← pow_mul, ← pow_mul, ← pow_mul,
      show t^(2*3) = t by rw [show 2*3=5+1 by decide, pow_succ,five,one_mul],
      show t^(2*4) = t^3 by rw [show 2*4=5+3 by decide,pow_add,five,one_mul]] at e
  have last : cj x (t^4) = (x*cj x t*cj x (t^2)*cj x (t^3))⁻¹ :=
    eq_inv_of_mul_eq_one_right (row five x t)
  have he : x * (cj x (t^3))⁻¹ * x⁻¹ * cj x (t^3) = 1 := by
    calc
      _ = x * (cj x (t^2) * (cj x (t^3))⁻¹) * (cj x (t^2))⁻¹ *
          ((cj x t)⁻¹ * x⁻¹) * cj x t * cj x (t^3) := by
            rw [cd.inv_right.eq,h.symm.inv_left.inv_right.eq]
            group
      _ = 1 := by rw [← e, last]; group
  have ex : Commute x (cj x (t^3))⁻¹ := by
    exact mul_right_cancel (b := x⁻¹ * cj x (t^3)) (by
      rw [← mul_assoc, ← mul_assoc, he]; group)
  have z := move (Commute.inv_right_iff.mp ex).symm (t^2)
  rwa [show cj (cj x (t^3)) (t^2) = x by
    rw [show cj (cj x (t^3)) (t^2) = cj x (t^5) by unfold cj; group, five]
    simp [cj]] at z

/-- Adjacent translates of a pair commute across. A single additional
commutation between the rows at distance two forces the original pair. -/
theorem square_step (five : Five G)
    (xx : Commute x (cj x t)) (yy : Commute y (cj y t))
    (xy : Commute x (cj y t)) (yx : Commute y (cj x t))
    (jump : Commute x (cj y (t^2))) : Commute x y := by
  have ha : Commute (x*y) (cj (x*y) t) := by
    rw [show cj (x*y) t = cj x t * cj y t by unfold cj; group]
    exact (xx.mul_right xy).mul_left (yx.mul_right yy)
  have hb := diagonal five ha
  rw [show cj (x*y) (t^2) = cj x (t^2) * cj y (t^2) by unfold cj; group] at hb
  have hz : Commute y (cj x (t^2)) := by
    have hc := hb.mul_right (jump.mul_left (diagonal five yy)).inv_right
    rw [mul_inv_cancel_right] at hc
    simpa only [inv_mul_cancel_left] using (diagonal five xx).inv_left.mul_left hc
  have back (a : ℕ) (b : ℕ) (p : a+b=5) (k : Commute y (cj x (t^a))) :
      Commute x (cj y (t^b)) := by
    have u := move k.symm (t^b)
    rwa [show cj (cj x (t^a)) (t^b) = x by
      rw [show cj (cj x (t^a)) (t^b) = cj x (t^(a+b)) by rw [pow_add]; unfold cj; group,p,five]
      simp [cj]] at u
  have k := (((xy.mul_right jump).mul_right (back 2 3 rfl hz)).mul_right
    (back 1 4 rfl (by simpa only [pow_one] using yx))).inv_right
  have r := row five y t
  rw [mul_assoc, mul_assoc, mul_assoc] at r
  simpa only [mul_assoc, ← eq_inv_of_mul_eq_one_left r] using k

/-- A single ultrafilter avoiding all translates of infinite-index subgroups. -/
private theorem avoiding (F : Type*) [Group F] :
    ∃ U : Ultrafilter F, ∀ (H : Subgroup F), ¬H.FiniteIndex → ∀ a b : F,
      ∀ᶠ f in U, a*f*b ∉ H := by
  classical
  let S : Set (Set F) := {s | ∃ (H : Subgroup F) (a : F),
    ¬H.FiniteIndex ∧ s = {f | a⁻¹*f ∉ H}}
  have meet (T : Finset (Set F)) (h : (↑T : Set (Set F)) ⊆ S) :
      (⋂₀ (↑T : Set (Set F))).Nonempty := by
    have d (i : ↥T) : ∃ (H : Subgroup F) (a : F),
        ¬H.FiniteIndex ∧ i.val = {f | a⁻¹*f ∉ H} := h i.property
    choose H a ha using d
    by_contra hn
    have cover : (⋃ i ∈ (Finset.univ : Finset ↥T), a i • (H i : Set F)) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro f
      by_contra hf
      apply hn
      refine ⟨f, Set.mem_sInter.mpr ?_⟩
      intro s hs
      let i : ↥T := ⟨s,hs⟩
      change f ∈ i.val
      rw [(ha i).2]
      exact fun he => hf (Set.mem_iUnion₂.mpr
        ⟨i, Finset.mem_univ _, (mem_leftCoset_iff _).mpr he⟩)
    obtain ⟨i,_,hi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover cover
    exact (ha i).1 hi
  obtain ⟨U,hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S meet
  refine ⟨U, ?_⟩
  intro H hi a b
  let K := H.map (↑(MulAut.conj b) : F →* F)
  have hk : ¬K.FiniteIndex := by
    unfold K
    rw [finiteIndex_iff, index_map_equiv, ← finiteIndex_iff]
    exact hi
  have ev : ∀ᶠ f in U, ((b*a)⁻¹)⁻¹*f ∉ K := hU ⟨K,(b*a)⁻¹,hk,rfl⟩
  filter_upwards [ev] with f hf h
  apply hf
  exact ⟨a*f*b,h,by simp [MulAut.conj_apply, mul_assoc]⟩

omit [Group F] in
private theorem choose_cell [Finite I] {U : Ultrafilter F} {p : I → F → Prop}
    (h : ∀ᶠ f in U, ∃ i, p i f) : ∃ i, ∀ᶠ f in U, p i f := by
  by_contra! h'
  have e : ∀ᶠ f in U, ∀ i, ¬p i f :=
    eventually_all.mpr h'
  obtain ⟨f,⟨i,hi⟩,hno⟩ := (h.and e).exists
  exact hno i hi

/-- For one right coset, all square translations that land in it
eventually do so on the same large set, uniformly in the source. -/
private theorem uniform (U : Ultrafilter F) (H : Subgroup F) (b : F) :
    ∀ᶠ f in U, ∀ a : F, (∀ᶠ t in U, a*t^2*b ∈ H) → a*f^2*b ∈ H := by
  by_cases e : ∃ a : F, ∀ᶠ t in U, a*t^2*b ∈ H
  · obtain ⟨c,hc⟩ := e
    filter_upwards [hc] with f hf a ha
    obtain ⟨t,hat,hct⟩ := (ha.and hc).exists
    rw [show a*f^2*b = (a*t^2*b)*(c*t^2*b)⁻¹*(c*f^2*b) by group]
    exact H.mul_mem (H.mul_mem hat (H.inv_mem hct)) hf
  · exact Eventually.of_forall fun _ a ha => (e ⟨a,ha⟩).elim


/-- In exponent five, if the exceptional parameters for commutation with
a conjugate are covered by finitely many right cosets of infinite-index
subgroups of the parameter group, there are no exceptions. -/
theorem generic_commutation [Finite I] (five : Five G) (exp : Five F) (ρ : F →* G)
    (c : G) (H : I → Subgroup F) (b : I → F) (hi : ∀ i, ¬(H i).FiniteIndex)
    (cover : ∀ g, ¬Commute c (cj c (ρ g)) → ∃ i, g * b i ∈ H i) :
    ∀ g, Commute c (cj c (ρ g)) := by
  obtain ⟨U,hu⟩ := avoiding F
  have good (a d : F) : ∀ᶠ f in U, Commute c (cj c (ρ (a*f*d))) := by
    have e : ∀ᶠ f in U, ∀ i, a*f*(d*b i) ∉ H i :=
      eventually_all.mpr fun i => hu (H i) (hi i) a (d*b i)
    filter_upwards [e] with f hf
    by_contra hn
    obtain ⟨i,k⟩ := cover _ hn
    exact hf i (by rwa [← mul_assoc])
  have jump (g : F) (hg : ¬Commute c (cj c (ρ g))) :
      ∀ᶠ f in U, ¬Commute c (cj c (ρ (g*f^2))) := by
    filter_upwards [good 1 1, good g 1, good 1 g⁻¹, good g g⁻¹] with f e h j k
    simp only [one_mul, mul_one, map_mul, map_inv] at e h j k
    have a := move j (ρ g)
    have d := move k (ρ g)
    rw [show cj (cj c (ρ f * (ρ g)⁻¹)) (ρ g) = cj c (ρ f) by unfold cj; group] at a
    rw [show cj (cj c (ρ g * ρ f * (ρ g)⁻¹)) (ρ g) = cj (cj c (ρ g)) (ρ f) by
      unfold cj; group] at d
    rw [show cj c (ρ g * ρ f) = cj (cj c (ρ g)) (ρ f) by unfold cj; group] at h
    intro ht
    rw [map_mul, map_pow, show cj c (ρ g * ρ f ^ 2) = cj (cj c (ρ g)) (ρ f ^ 2) by
      unfold cj; group] at ht
    exact hg (square_step five e d h a ht)
  intro g
  by_contra hg
  have avoidInv : ∀ᶠ f in U, ∀ i, g*f⁻¹*b i ∉ H i := by
    apply eventually_all.mpr
    intro i
    filter_upwards [hu (H i) (hi i) (b i)⁻¹ g⁻¹] with f hf he
    exact hf (by simpa only [mul_inv_rev, inv_inv, mul_assoc] using (H i).inv_mem he)
  have allCells : ∀ᶠ f in U, ∀ i a, (∀ᶠ t in U, a*t^2*b i ∈ H i) → a*f^2*b i ∈ H i :=
    eventually_all.mpr fun i => uniform U (H i) (b i)
  obtain ⟨f,hf,hn,hs⟩ := ((jump g hg).and (avoidInv.and allCells)).exists
  obtain ⟨i,hit⟩ := choose_cell (p := fun i t => g*f^2*t^2*b i ∈ H i) ((jump _ hf).mono fun _ he => cover _ he)
  apply hn i
  have hp := hs i _ hit
  rwa [mul_assoc g, ← pow_add, show f^(2+2) = f⁻¹ from
    eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact exp f)] at hp

#print axioms square_step
#print axioms generic_commutation
end Burnside5.Burnside.Generic
