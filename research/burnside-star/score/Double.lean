-- codex-2f29
import Radius

/-! Double-coset comparisons at a finite based radius and in the ordinary group. -/
namespace StarPhase
open Star

/-- The factorization witnessing membership of u in the double coset Nₙ v Pₙ. -/
def meets (s : Set F) (len : F → ℕ) (n : ℕ) (u v : F) : Prop :=
  ∃ z ∈ level ∅ len n, ∃ p ∈ level s len n, z * v * p = u

variable {s : Set F} {len : F → ℕ} {n m c : ℕ} {u v : F}

theorem level_mono (h : n ≤ m) : level s len n ≤ level s len m := by
  apply Subgroup.closure_mono
  rintro a (ha | ⟨q,hq,rfl⟩)
  · exact Or.inl ha
  · exact Or.inr ⟨q, le_trans hq h, rfl⟩

/-- Double-coset partitions only coarsen. -/
theorem meets.mono (h : meets s len n u v) (hn : n ≤ m) : meets s len m u v := by
  obtain ⟨z,hz,p,hp,e⟩ := h
  exact ⟨z,level_mono hn hz,p,level_mono hn hp,e⟩

theorem meets_of_level (h : v⁻¹ * u ∈ level s len n) : meets s len n u v :=
  ⟨1, Subgroup.one_mem _, v⁻¹ * u, h, by simp⟩

/-- The reverse direction pays the conjugator cost only on the based powers. -/
theorem meets.level_add (h : meets s len n u v)
    (cost : ∀ q : F, len (v⁻¹ * q * v) ≤ len q + c) :
    v⁻¹ * u ∈ level s len (n+c) := by
  obtain ⟨z,hz,p,hp,rfl⟩ := h
  let f := (MulAut.conj v⁻¹).toMonoidHom
  have act (q : F) : f q = v⁻¹ * q * v := by simp [f]
  have sub : level ∅ len n ≤ (level s len (n+c)).comap f := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro a (ha | ⟨q,hq,rfl⟩)
    · contradiction
    · apply Subgroup.mem_comap.mpr
      rw [map_pow, act]
      exact Subgroup.subset_closure (Or.inr
        ⟨v⁻¹ * q * v, le_trans (cost q) (Nat.add_le_add_right hq c), rfl⟩)
  have he : f z ∈ level s len (n+c) := sub hz
  rw [act] at he
  simpa only [mul_assoc] using
    (level s len (n+c)).mul_mem he (level_mono (Nat.le_add_right n c) hp)

/-- Eventual double-coset membership agrees with ordinary subgroup membership.
No bound on conjugation and no regularity of the length function are required. -/
theorem meets_iff (s : Set F) (len : F → ℕ) (u v : F) :
    (∃ n, meets s len n u v) ↔ π (v⁻¹ * u) ∈ Subgroup.closure (π '' s) := by
  constructor
  · rintro ⟨n,z,hz,p,hp,rfl⟩
    have e : π z = 1 := by
      simpa using (mem_iff_level ∅ len z).mpr ⟨n,hz⟩
    simpa [e,mul_assoc] using (mem_iff_level s len p).mpr ⟨n,hp⟩
  · intro h
    obtain ⟨n,hn⟩ := (mem_iff_level s len _).mp h
    exact ⟨n, meets_of_level hn⟩

#print axioms StarPhase.meets.mono
#print axioms StarPhase.meets_of_level
#print axioms StarPhase.meets.level_add
#print axioms StarPhase.meets_iff
end StarPhase
