-- group-betti/GroupBetti/Paired.lean
import GroupBetti.RandomUnitaries

/-! # Simultaneous regular representations

The range of the group algebra under all substitutions together with
the limiting representation is closed under adjoints. Each pair in
this algebra therefore has a single group-algebra witness.
-/
noncomputable section
namespace GroupBetti.MW.VN
open Filter Mixed RD Monoid.Coprod
open scoped Topology

variable {G : Type*} [Group G] {k : ℕ}

private def pairRep (X : ℕ → Fin k → G) :
    FP G (Fin k) →* ((ℕ → Op G) × Op (FP G (Fin k))) where
  toFun g := (fun n => lhs (subst (X n) g), lhs g)
  map_one' := by
    refine Prod.ext (funext fun n => ?_) lhs_one
    change lhs (subst (X n) 1) = 1
    rw [map_one, lhs_one]
  map_mul' g h := by
    refine Prod.ext (funext fun n => ?_) (lhs_mul g h).symm
    change lhs (subst (X n) (g*h)) = lhs (subst (X n) g) * lhs (subst (X n) h)
    rw [map_mul, lhs_mul]

private theorem pair_star (X : ℕ → Fin k → G) (g : FP G (Fin k)) :
    star (pairRep X g) = pairRep X g⁻¹ := by
  refine Prod.ext (funext fun n => ?_) (lhs_star g)
  change star (lhs (subst (X n) g)) = lhs (subst (X n) g⁻¹)
  rw [map_inv, lhs_star]

/-- One algebra records both the finite substitutions and the free limit.
Convergence for group-algebra elements gives convergence on this whole algebra. -/
theorem paired_algebra {X : ℕ → Fin k → G} (h : Joint X) :
    ∃ S : StarSubalgebra ℂ ((ℕ → Op G) × Op (FP G (Fin k))),
      (∀ g : G, ((fun _ : ℕ => lhs g), lhs (inl g)) ∈ S) ∧
      (∀ i : Fin k, ((fun n => lhs (X n i)), lhs (inr (FreeGroup.of i))) ∈ S) ∧
      (∀ z ∈ S, Tendsto (fun n => ‖z.1 n‖) atTop (𝓝 ‖z.2‖)) := by
  let F := MonoidAlgebra.lift ℂ _ _ (pairRep X)
  have gen (g : FP G (Fin k)) : pairRep X g ∈ F.range :=
    ⟨MonoidAlgebra.of ℂ _ g, MonoidAlgebra.lift_of (pairRep X) g⟩
  let S : StarSubalgebra ℂ ((ℕ → Op G) × Op (FP G (Fin k))) :=
    { toSubalgebra := F.range
      star_mem' := by
        rintro _ ⟨A, rfl⟩
        change star (F A) ∈ F.range
        rw [show F A = _ from MonoidAlgebra.lift_apply (pairRep X) A, Finsupp.sum, star_sum]
        apply F.range.sum_mem
        intro g _
        rw [star_smul, pair_star]
        exact F.range.smul_mem (gen g⁻¹) _ }
  refine ⟨S, ?_, ?_, ?_⟩
  · intro g
    change _ ∈ F.range
    simpa [pairRep] using gen (inl g)
  · intro i
    change _ ∈ F.range
    simpa [pairRep, subst] using gen (inr (FreeGroup.of i))
  · intro z hz
    obtain ⟨A, rfl⟩ := (show z ∈ F.range from hz)
    have hA := (h A).1
    simp only [regularOp_push] at hA
    change Tendsto (fun n => ‖(F A).1 n‖) atTop (𝓝 ‖(F A).2‖)
    rw [show F A = _ from MonoidAlgebra.lift_apply (pairRep X) A]
    simp only [Finsupp.sum, Prod.fst_sum, Prod.snd_sum,
      Prod.smul_fst, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply]
    exact hA

end GroupBetti.MW.VN
