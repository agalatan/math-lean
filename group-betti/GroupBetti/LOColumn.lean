-- group-betti/GroupBetti/LOColumn.lean
import GroupBetti.LOTower
import GroupBetti.LOCompact
import GroupBetti.LOLimit
import GroupBetti.LOForced
import GroupBetti.LOEstimate

/-! # Upper semicontinuity of the two diagonal trace terms
A column of the finite projection gives a cocycle. Its generator energy
equals the corresponding evaluation at the identity. Both quantities
are controlled by the norm of the limiting projection.
-/
noncomputable section
namespace GroupBetti.MW.LO
open BP Filter
open scoped Classical Topology RealInnerProductSpace lp
variable {l : ℕ} {G : Type} [Group G]

def axis (G : Type) [Group G] : Bool → E G
  | false => d₁ G
  | true => d₂ G

theorem axis_norm (i : Bool) : ‖axis G i‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq]
  cases i <;> simp [axis,d₁,d₂,δ]

theorem axis_inner (i : Bool) (v : F → H G) (z : E G)
    (hx : v a = z.ofLp.1) (hy : v b = z.ofLp.2) :
    ⟪z,axis G i⟫ = v (FreeGroup.of i) 1 := by
  cases i
  · change _ = v a 1
    rw [hx]
    simp [axis,d₁,δ,lp.inner_single_right]
  · change _ = v b 1
    rw [hy]
    simp [axis,d₂,δ,lp.inner_single_right]

def diag (U : BP.Sub G) (i : Bool) : ℝ := ⟪π U (axis G i),axis G i⟫

theorem diag_sq (U : BP.Sub G) (i : Bool) : diag U i = ‖π U (axis G i)‖^2 := by
  have : IsClosed (U.topologicalClosure : Set (E G)) := U.isClosed_topologicalClosure
  let : CompleteSpace U.topologicalClosure := IsClosed.completeSpace_coe
  let W := U.topologicalClosure
  have h := (W.mem_orthogonal _).mp (W.sub_starProjection_mem_orthogonal (axis G i)) _
    (W.starProjection_apply_mem (axis G i))
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at h
  exact sub_eq_zero.mp h


theorem diag_lower (U : BP.Sub G) (i : Bool) (z : E G) (hz : z ∈ U)
    (h : ‖z‖^2 ≤ ⟪z,axis G i⟫) : ⟪z,axis G i⟫ ≤ diag U i := by
  have he : ⟪axis G i - π U (axis G i),z⟫ = 0 := by
    unfold π
    exact Submodule.starProjection_inner_eq_zero _ _ (U.le_topologicalClosure hz)
  rw [inner_sub_left, real_inner_comm z _, real_inner_comm z _] at he
  rw [diag_sq]
  have hi := norm_inner_le_norm (𝕜 := ℝ) z (π U (axis G i))
  rw [Real.norm_eq_abs] at hi
  have := (le_abs_self _).trans hi
  nlinarith [sq_nonneg (‖z‖ - ‖π U (axis G i)‖)]

theorem column {M : Model l} {D : Rules} {U : BP.Sub M.Q} (h : IsClosed (U : Set (E M.Q)))
    (hs : ∀ z ∈ U, Good M.φ D z) (i : Bool) :
    ∃ c : F → H M.Q, Coc M.φ c ∧ Kills D c ∧
      ‖c a‖^2 + ‖c b‖^2 ≤ 1 ∧ ‖c a‖^2 + ‖c b‖^2 = diag U i ∧
      c (FreeGroup.of i) 1 = diag U i := by
  have hz : π U (axis M.Q i) ∈ U := by
    apply U.topologicalClosure_minimal le_rfl h
    unfold π
    exact Submodule.starProjection_apply_mem _ _
  obtain ⟨c,hc,hk,hx,hy⟩ := hs _ hz
  have he : ‖c a‖^2 + ‖c b‖^2 = diag U i := by
    rw [hx,hy,diag_sq,WithLp.prod_norm_sq_eq_of_L2]
    rfl
  refine ⟨c,hc,hk,?_,he,(axis_inner i c _ hx hy).symm⟩
  rw [he,diag_sq,← axis_norm (G:=M.Q) i]
  unfold π
  exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2


theorem subseq (hp : l.Prime) (M : ℕ → Model l) (D : ℕ → Rules)
    (U : ∀ n, BP.Sub (M n).Q) (hD : ∀ n, Exact (D n) (M n))
    (hU : ∀ n, IsClosed (U n : Set (E (M n).Q)))
    (hs : ∀ n, ∀ z ∈ U n, Good (M n).φ (D n) z)
    (q : F →* G) (hq : Function.Surjective q)
    (he : ∀ w : F, ∀ᶠ n in atTop, ((M n).φ w = 1 ↔ q w = 1))
    (hF : ∀ w : F, q w = 1 → ∀ᶠ n in atTop, Forced l (D n) w)
    (i : Bool) :
    ∃ (j : ℕ → ℕ) (r : ℝ), StrictMono j ∧
      Tendsto (fun n => diag (U (j n)) i) atTop (𝓝 r) ∧
      r ≤ diag (liftPair (Z (q a) (q b))) i := by
  choose c hc hk hn heq hw using fun n => column (M:=M n) (hU n) (hs n) i
  obtain ⟨j,f,hj,hf⟩ := diagonalize M c hc hn
  let r := f (FreeGroup.of i) 1
  have hr : Tendsto (fun n => diag (U (j n)) i) atTop (𝓝 r) := by
    simpa only [map_one,hw] using hf (FreeGroup.of i) 1
  refine ⟨j,r,hj,hr,?_⟩

  have hkill (w : F) (h : q w = 1) : ∀ᶠ n in atTop, c (j n) w = 0 := by
    filter_upwards [hj.tendsto_atTop.eventually (hF w h)] with n hh
    exact forced_kill hp (sat_exact (hD _)) (hc _) (hk _) hh
  have ht : Tendsto (fun n => ‖c (j n) a‖^2 + ‖c (j n) b‖^2) atTop (𝓝 r) := by
    simpa only [heq] using (show Tendsto (fun n => diag (U (j n)) i) atTop (𝓝 r) from hr)
  obtain ⟨v,hv,hval,hle⟩ := transfer (fun n => M (j n)) q hq
    (fun w => hj.tendsto_atTop.eventually (he w))
    (fun n => c (j n)) (fun n => hc _) hkill (fun n => hn _) r ht f hf
  let z : E G := WithLp.toLp 2 (v (q a), v (q b))
  have hz : z ∈ liftPair (Z (q a) (q b)) := ⟨⟨v,hv⟩,rfl⟩
  have hval' : ⟪z,axis G i⟫ = r := by
    rw [axis_inner i (fun w => v (q w)) z rfl rfl]
    simpa only [map_one] using hval (FreeGroup.of i) 1
  apply hval'.symm.trans_le
  apply diag_lower _ _ z hz
  rw [hval',WithLp.prod_norm_sq_eq_of_L2]
  exact hle
end GroupBetti.MW.LO
