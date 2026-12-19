-- group-betti/GroupBetti/LOEstimate.lean
import GroupBetti.LOBase
import GroupBetti.LOFree

/-! # The trace cost of power relations on finite marked groups
For a relation w^k, exact order k forces the evaluation image into a
cyclic fixed subspace of dimension 1/k. Intersecting the evaluation
kernels subtracts at most the sum of these costs.
-/
noncomputable section
namespace GroupBetti.MW.LO
open BP Burnside
open scoped RealInnerProductSpace Classical

variable {Q : Type} [Group Q] {l : ℕ}

private theorem full_dim (Q : Type) [Group Q] : dim (⊤ : BP.Sub Q) = 2 := by
  have hp (v : E Q) : π (⊤ : BP.Sub Q) v = v := by
    unfold π
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.le_topologicalClosure _ (by simp))
  unfold dim tr
  rw [hp,hp]
  norm_num [d₁,d₂,δ]

private def wrap (L : E Q →L[ℝ] H Q) : Op Q :=
  (unpack Q).symm.toContinuousLinearMap.comp ((ContinuousLinearMap.inl ℝ (H Q) (H Q)).comp L)

private theorem wrapped {L : E Q →L[ℝ] H Q} (h : ∀ x z, L (R x z) = shift x (L z)) :
    Eqv (wrap L) := by
  intro x z
  apply (unpack Q).injective
  change (L (R x z), (0 : H Q)) = (shift x (L z), shift x 0)
  rw [h,show shift x (0 : H Q) = 0 from (shiftIso x).map_zero]

private theorem ker_inv {T : Op Q} (h : Eqv T) : BP.Inv T.ker := by
  intro x v hv
  change T (R x v) = 0
  rw [h,show T v = 0 from hv]
  exact (Riso x).map_zero


private theorem charge (M : Model l) {r : F × ℕ} (hr : orderOf (M.φ r.1) = r.2)
    (L : E M.Q →L[ℝ] H M.Q) (hs : ∀ x z, L (R x z) = shift x (L z))
    (hf : ∀ z, regular M.Q (M.φ r.1) (L z) = L z) :
    2 - 1 / (r.2:ℝ) ≤ dim (wrap L).ker := by
  have hi : (wrap L).range ≤ liftPair (BP.F (M.φ r.1)) := by
    rintro _ ⟨z,rfl⟩
    exact ⟨hf z,rfl⟩
  have hp : 0 < r.2 := hr ▸ orderOf_pos (M.φ r.1)
  have he : dim (liftPair (BP.F (M.φ r.1))) = 1 / (r.2:ℝ) :=
    (canonical M.Q).fixed _ hp hr
  have hd := dim_mono hi
  rw [he] at hd
  linarith only [hd,rank (wrap L) (wrapped hs)]

private theorem estimate_family (M : Model l) (A : F → (E M.Q →L[ℝ] H M.Q))
    (hs : ∀ w x z, A w (R x z) = shift x (A w z))
    (hf : ∀ w k, M.φ w ^ k = 1 → ∀ z, regular M.Q (M.φ w) (A (w^k) z) = A (w^k) z)
    {D : Rules} (h : Exact D M) :
    ∃ U : BP.Sub M.Q, BP.Inv U ∧ IsClosed (U : Set (E M.Q)) ∧
      (∀ z ∈ U, Kills D (fun w => A w z)) ∧ 2 - cost D ≤ dim U := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨⊤,fun _ _ _ => by simp,by simp,fun _ _ _ h' => (by simp at h'),?_⟩
    simp [full_dim,cost]

  | @insert r D hr ih =>
    obtain ⟨U,hu,hc,hkill,hd⟩ :=
      ih (fun s hs' => h s (Finset.mem_insert_of_mem hs'))
    have ho := h r (Finset.mem_insert_self _ _)
    have hpow : M.φ r.1 ^ r.2 = 1 := by rw [← ho,pow_orderOf_eq_one]
    let T := wrap (A (r.1^r.2))
    have ht : BP.Inv T.ker := ker_inv (wrapped (hs _))
    have hdim : 2 - 1 / (r.2:ℝ) ≤ dim T.ker := charge M ho _ (hs _) (hf _ _ hpow)
    refine ⟨U ⊓ T.ker,fun x _ hz => ⟨hu x hz.1,ht x hz.2⟩,
      hc.inter T.isClosed_ker,?_,?_⟩
    · intro z hz s hs'
      rcases Finset.mem_insert.mp hs' with rfl | hs'
      · exact congrArg (fun v : E M.Q => v.ofLp.1) (show T z = 0 from hz.2)
      · exact hkill z hz.1 s hs'
    · have hmeet := dim_meet rank _ _ hu ht hc T.isClosed_ker
      rw [cost,Finset.sum_insert hr]
      unfold cost at hd
      linarith only [hmeet,hd,hdim]


/-- Simultaneous solution space to a finite family of power relations. -/
theorem estimate (M : Model l) {D : Rules} (h : Exact D M) :
    ∃ U : BP.Sub M.Q, IsClosed (U : Set (E M.Q)) ∧ (∀ z ∈ U, Good M.φ D z) ∧ 2 - cost D ≤ dim U := by
  let A (w : F) : E M.Q →L[ℝ] H M.Q := ⟨ev M.φ w,ev_continuous M.φ w⟩
  obtain ⟨U,_,hc,hk,hd⟩ := estimate_family M A (fun w x z => ev_shift M.φ w z x)
    (fun w k hpow z => ev_fixed M.φ w k z hpow) h
  exact ⟨U,hc,fun z hz => ⟨_,ev_coc M.φ z,hk z hz,ev_a M.φ z,ev_b M.φ z⟩,hd⟩

end GroupBetti.MW.LO
