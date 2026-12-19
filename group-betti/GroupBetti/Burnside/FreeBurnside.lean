-- group-betti/GroupBetti/Burnside/FreeBurnside.lean
import GroupBetti.Statement.FreeBurnside

/-! # The exponent law and universal property of the free Burnside quotient -/

noncomputable section

namespace GroupBetti.Burnside

namespace FreeBurnside

/-- The images of the free generators. -/
def gen (r p : ℕ) (i : Fin r) : FreeBurnside r p :=
  QuotientGroup.mk' (powerRelations r p) (FreeGroup.of i)

theorem pow_eq_one (r p : ℕ) (g : FreeBurnside r p) : g ^ p = 1 := by
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (powerRelations r p) g
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff (N := powerRelations r p) _).mpr
    (Subgroup.subset_normalClosure (Set.mem_range_self w))

/-- Every assignment of the generators to a group of exponent dividing p
extends uniquely to a homomorphism. -/
theorem universal (r p : ℕ) {G : Type*} [Group G] (hp : ∀ g : G, g ^ p = 1)
    (f : Fin r → G) : ∃! φ : FreeBurnside r p →* G, ∀ i, φ (gen r p i) = f i := by
  have hk : powerRelations r p ≤ (FreeGroup.lift f).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨w, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, hp]
  refine ⟨QuotientGroup.lift (powerRelations r p) (FreeGroup.lift f) hk, ?_, ?_⟩
  · intro i
    exact FreeGroup.lift_apply_of
  · intro ψ hψ
    apply MonoidHom.ext
    intro g
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (powerRelations r p) g
    exact FreeGroup.lift_unique (f := f) (ψ.comp (QuotientGroup.mk' (powerRelations r p))) hψ

end FreeBurnside

end GroupBetti.Burnside

end
