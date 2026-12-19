-- group-betti/GroupBetti/Family.lean
import GroupBetti.Existence

/-! # A common infinite subgroup for a positive-dimensional space of cocycles -/
noncomputable section
namespace GroupBetti.MW.BP
open Hilbert
open scoped RealInnerProductSpace
variable {G : Type*} [Group G] {a b : G} {l : ℕ}

def reducedPairs (a b : G) := liftPair (Z a b) ⊓ (liftPair (B a b))ᗮ

theorem reducedPairs_lower (hgen : Subgroup.closure ({a,b} : Set G) = ⊤) :
    dim (liftPair (Z a b)) - 1 ≤ dim (reducedPairs a b) := by
  have h := dim_meet rank _ _ (lift_inv (stable_Z a b)) (lift_inv (stable_B a b)).orthogonal
    (lift_closed (closed_Z hgen)) (liftPair (B a b)).isClosed_orthogonal
  have hB : dim (liftPair (B a b)) ≤ 1 := (canonical G).bound_B a b
  rw [dim_orthogonal] at h
  unfold reducedPairs
  linarith

/-- U is the space of cocycle pairs with zero restriction to K. Every
nonzero pair in it defines an unbounded nonproper cocycle. -/
def HasKernelFamily (a b : G) (l : ℕ) : Prop :=
    let x := a ^ (orderOf a / l)
    let K := Subgroup.closure ({x,b} : Set G)
    orderOf x = l ∧ (K : Set G).Infinite ∧
    ∃ U : Space G, IsClosed (U : Set (Pair G)) ∧ Stable U ∧ U ≤ Z a b ∧
      1 / (2*(l:ℝ)) ≤ dim (liftPair U) ∧ dim (liftPair U) ≤ 1 / (l:ℝ) ∧
      ∀ c : cocycles (regular G),
        (evaluation a b c ∈ U ↔ ∀ g ∈ K, c.val g = 0) ∧
        (evaluation a b c ∈ U → evaluation a b c ≠ 0 →
          (∀ C : ℝ, ∃ g, C < ‖c.val g‖) ∧ ¬Proper c.val)

theorem common_kernel (hp : l.Prime) (hg : IsPGroup l G)
    (hgen : Subgroup.closure ({a,b} : Set G) = ⊤)
    (hd : 2 - 1 / (2*(l:ℝ)) ≤ dim (liftPair (Z a b))) :
    HasKernelFamily a b l := by
  unfold HasKernelFamily
  intro x K
  let D := canonical G
  have hd' : 2 - 1 / (2*(l:ℝ)) ≤ D.dim (Z a b) := hd
  have : Fact l.Prime := ⟨hp⟩
  have hl : (2:ℝ) ≤ l := by exact_mod_cast hp.two_le
  have hl' : 0 < (l:ℝ) := by linarith
  have hq : 1 / (l:ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hl
  have hhalf : 1 / (2*(l:ℝ)) = 1 / (l:ℝ) / 2 := by ring
  have ha := first_not_one D hgen (by linarith)
  obtain ⟨n,hn⟩ := hg.exists_orderOf_eq_pow a
  have hne : orderOf a ≠ 0 := hn.symm ▸ pow_ne_zero _ hp.ne_zero
  have hx : orderOf x = l := orderOf_pow_orderOf_div hne (hg.dvd_orderOf ha)
  have hdim := D.fixed x hp.pos hx
  have hax : x*a = a*x := by dsimp [x]; rw [← pow_succ,← pow_succ']
  have hK : (K : Set G).Infinite := by
    intro hfin
    have h := (D.mono (finite_forces_inclusion hax hfin)).trans
      (D.join _ _ (stable_B a b) (stable_F x))
    linarith only [h,hdim,D.bound_B a b,hd',hq,hhalf]
  let U := Z a b ⊓ F x
  have hm := D.meet _ _ (stable_Z a b) (stable_F x) (closed_Z hgen) (closed_F x)
  have hlow : 1 / (2*(l:ℝ)) ≤ D.dim U := by
    unfold U
    linarith only [hm,hdim,hd',hhalf]
  have hupp : D.dim U ≤ 1 / (l:ℝ) := (D.mono (show U ≤ F x from inf_le_right)).trans_eq hdim
  refine ⟨hx,hK,U,(closed_Z hgen).inter (closed_F x),?_,inf_le_left,hlow,hupp,?_⟩
  · intro T ht u hu
    exact ⟨stable_Z a b T ht u hu.1,stable_F x T ht u hu.2⟩
  intro c
  have hc : Cocycle (regular G) c.val := c.property
  have he : evaluation a b c ∈ U ↔ ∀ g ∈ K, c.val g = 0 := by
    constructor
    · intro hw
      have hcx : c.val x = 0 :=
        zero_of_fixed hc hp.pos (by rw [← hx,pow_orderOf_eq_one])
          (m := orderOf a / l) rfl hw.2.1
      exact vanishes hc hcx hw.2.2
    · intro hz
      have hcx := hz x (Subgroup.subset_closure (by simp))
      exact ⟨⟨c,rfl⟩,fixed_of_zero hc hcx hax,hz b (Subgroup.subset_closure (by simp))⟩
  refine ⟨he,fun hw hnw => ?_⟩
  have hca : c.val a ≠ 0 := fun h => hnw (Prod.ext h hw.2.2)
  have hzero : {g | c.val g = 0}.Infinite := hK.mono (fun g hg => he.mp hw g hg)
  refine ⟨no_bound hc hzero ⟨a,hca⟩,fun h => ?_⟩
  exact hzero ((h 0).subset (fun g hg => by simp [show c.val g = 0 from hg]))

theorem family (hp : l.Prime) :
    ∃ (G : Type) (_ : Group G) (_ : Group.FG G),
      Group.ResiduallyFinite G ∧ IsPGroup l G ∧ 0 < chosenTrace G ∧ ¬ BPzero G ∧
      ∃ a b : G, Subgroup.closure ({a,b} : Set G) = ⊤ ∧
        1 - 1 / (2*(l:ℝ)) ≤ dim (reducedPairs a b) ∧ HasKernelFamily a b l := by
  obtain ⟨G,inst,hfg,hr,ht,⟨a,b,hab,hd⟩,hb,_,hbp⟩ := LO.torsion_counterexample hp
  exact ⟨G,inst,hfg,hr,ht,hb,hbp,a,b,hab,by linarith [reducedPairs_lower hab],
    common_kernel hp ht hab hd⟩

end GroupBetti.MW.BP
