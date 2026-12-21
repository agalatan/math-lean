-- codex-2f29
import Four

/-! A sequence of subgroup tests in the free group. Every conjugator is charged
to the length of the root. No normal closure is taken at a finite stage. -/
namespace StarPhase
open Star

def level (s : Set F) (len : F → ℕ) (n : ℕ) : Subgroup F :=
  Subgroup.closure (s ∪ {g | ∃ u : F, len u ≤ n ∧ u^5 = g})

private theorem bound (len : F → ℕ) (l : List F) : ∃ n, ∀ u ∈ l, len u ≤ n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨max (len a) n, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | m
    · exact le_max_left _ _
    · exact le_trans (h u m) (le_max_right _ _)

/-- Membership in the ordinary subgroup is detected at a finite based radius. -/
theorem mem_iff_level (s : Set F) (len : F → ℕ) (y : F) :
    π y ∈ Subgroup.closure (π '' s) ↔ ∃ n, y ∈ level s len n := by
  constructor
  · rw [← MonoidHom.map_closure]
    rintro ⟨a,ha,e⟩
    obtain ⟨l,hl⟩ := spell (x := a⁻¹*y) (by rw [map_mul, map_inv, e, inv_mul_cancel])
    obtain ⟨n,b⟩ := bound len l
    have le : Subgroup.closure s ≤ level s len n :=
      Subgroup.closure_mono Set.subset_union_left
    have hp : (l.map (fun q => q^5)).prod ∈ level s len n := by
      apply (level s len n).toSubmonoid.list_prod_mem
      intro g hg
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hg
      exact Subgroup.subset_closure (Or.inr ⟨q, b q hq, rfl⟩)
    rw [hl] at hp
    exact ⟨n, by simpa using (level s len n).mul_mem (le ha) hp⟩
  · rintro ⟨n,h⟩
    have le : level s len n ≤ (Subgroup.closure (π '' s)).comap π := by
      refine (Subgroup.closure_le _).mpr ?_
      rintro u (hu | ⟨q,_,rfl⟩)
      · exact Subgroup.subset_closure (Set.mem_image_of_mem π hu)
      · have e : π (q^5) = 1 := (QuotientGroup.eq_one_iff _).mpr
          (Subgroup.subset_normalClosure (Set.mem_range_self q))
        exact Subgroup.mem_comap.mpr (by rw [e]; exact Subgroup.one_mem _)
    exact le h

/-- This hypothesis ranges over ALL radii. -/
theorem infinite_of_levels (len : F → ℕ)
    (avoid : ∀ n, orbit (v 0) (v 3) ∉ level {v 1,v 2,v 3} len n) : Infinite B := by
  apply infinite_of_escape
  intro h
  have e : π (orbit (v 0) (v 3)) ∈ Subgroup.closure (π '' {v 1,v 2,v 3}) := by
    simpa [marks, target, orbit] using h
  obtain ⟨n,hn⟩ := (mem_iff_level _ len _).mp e
  exact avoid n hn

#print axioms StarPhase.mem_iff_level
#print axioms StarPhase.infinite_of_levels
end StarPhase
