-- group-betti/GroupBetti/BPSpaces.lean
import GroupBetti.BoundedExponent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.ResiduallyFinite

/-! Regular cocycle pairs and the finite cyclic fixed subspace.
Real coefficients are used throughout. The dimension hypotheses are
isolated explicitly at the end of this file. -/
noncomputable section
namespace GroupBetti.MW.BP
open Burnside Finset Filter
open scoped lp RealInnerProductSpace Topology

abbrev H (G : Type*) := ℓ²(G,ℝ)
abbrev Pair (G : Type*) := H G × H G
abbrev Space (G : Type*) := Submodule ℝ (Pair G)

variable {G : Type*} [Group G]

def evaluation (a b : G) : cocycles (regular G) →ₗ[ℝ] Pair G where
  toFun c := (c.val a,c.val b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Z (a b : G) : Space G := (evaluation a b).range
def B (a b : G) : Space G := ((evaluation a b).comp (coboundary (regular G))).range

/-- Fixed subspace in the first component, zero in the second. -/
def F (x : G) : Space G where
  carrier := {u | regular G x u.1 = u.1 ∧ u.2 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    change regular G x u.1 = u.1 ∧ u.2 = 0 at hu
    change regular G x v.1 = v.1 ∧ v.2 = 0 at hv
    simp [hu,hv]
  smul_mem' := by
    intro r u hu
    change regular G x u.1 = u.1 ∧ u.2 = 0 at hu
    simp [hu]

/-- Stability under the commutant entails stability under right translations. -/
def Stable (Y : Space G) : Prop :=
  ∀ T : H G →L[ℝ] H G, (∀ g v, T (regular G g v) = regular G g (T v)) →
    ∀ u ∈ Y, (T u.1,T u.2) ∈ Y

theorem stable_F (x : G) : Stable (F x) := by
  intro T hT u hu
  change regular G x u.1 = u.1 ∧ u.2 = 0 at hu
  change regular G x (T u.1) = T u.1 ∧ T u.2 = 0
  rw [← hT,hu.1,hu.2,map_zero]
  exact ⟨rfl,rfl⟩

theorem stable_Z (a b : G) : Stable (Z a b) := by
  rintro T hT u ⟨c,rfl⟩
  have hc : Cocycle (regular G) c.val := c.property
  have ht : Cocycle (regular G) (fun g => T (c.val g)) := by
    intro g h
    dsimp only
    rw [hc,map_add,hT]
  exact ⟨⟨fun g => T (c.val g),ht⟩,rfl⟩

theorem stable_B (a b : G) : Stable (B a b) := by
  rintro T hT u ⟨v,rfl⟩
  refine ⟨T v,?_⟩
  change (T v - regular G a (T v),T v - regular G b (T v)) =
    (T (v - regular G a v), T (v - regular G b v))
  simp only [map_sub,hT]

theorem closed_F (x : G) : IsClosed (F x : Set (Pair G)) :=
  (isClosed_eq ((regular G x).continuous.comp continuous_fst) continuous_fst).inter
    (isClosed_eq continuous_snd continuous_const)

private theorem c_inv {c : G → H G} (hc : Cocycle (regular G) c) (x : G) :
    c x⁻¹ = -(regular G x⁻¹ (c x)) :=
  eq_neg_of_add_eq_zero_left (by rw [← hc,inv_mul_cancel,cocycle_one hc])

theorem closed_Z {a b : G} (hgen : Subgroup.closure ({a,b} : Set G) = ⊤) :
    IsClosed (Z a b : Set (Pair G)) := by
  apply IsSeqClosed.isClosed
  intro u v hu hv
  choose c hc using (show ∀ n : ℕ, ∃ d, evaluation a b d = u n from hu)
  have hv' : Tendsto (fun n => evaluation a b (c n)) atTop (𝓝 v) := by
    simpa only [hc] using hv
  have he (n : ℕ) : Cocycle (regular G) (c n).val := (c n).property
  have hl (g : G) : ∃ w : H G, Tendsto (fun n => (c n).val g) atTop (𝓝 w) := by
    have hg : g ∈ Subgroup.closure ({a,b} : Set G) := by rw [hgen]; exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      rcases (show g=a ∨ g=b from by simpa using h) with rfl|rfl
      · exact ⟨v.1,hv'.fst_nhds⟩
      · exact ⟨v.2,hv'.snd_nhds⟩
    | one =>
      refine ⟨0, ?_⟩
      simp only [fun n => cocycle_one (he n)]
      exact tendsto_const_nhds
    | mul x y _ _ hx hy =>
      obtain ⟨w, hw⟩ := hx
      obtain ⟨z, hz⟩ := hy
      refine ⟨w + regular G x z, ?_⟩
      simp_rw [fun n => he n x y]
      exact hw.add (((regular G x).continuous.tendsto z).comp hz)
    | inv x _ hx =>
      obtain ⟨w, hw⟩ := hx
      refine ⟨-(regular G x⁻¹ w), ?_⟩
      simp_rw [fun n => c_inv (he n) x]
      exact (((regular G x⁻¹).continuous.tendsto w).comp hw).neg
  choose d hd using hl
  have h : Cocycle (regular G) d := by
    intro x y
    apply tendsto_nhds_unique (hd (x*y))
    simp_rw [fun n => he n x y]
    exact (hd x).add (((regular G x).continuous.tendsto (d y)).comp (hd y))
  refine ⟨⟨d,h⟩,Prod.ext ?_ ?_⟩
  · exact tendsto_nhds_unique (hd a) (hv'.fst_nhds)
  · exact tendsto_nhds_unique (hd b) (hv'.snd_nhds)

/-- The von Neumann dimension rules used below. On spaces that are
not closed, the intended value is the dimension of the closure.
All uses of these rules are explicit theorem premises. In particular
the intersection lower bound is used only for closed subspaces. -/
structure Dimension (G : Type*) [Group G] where
  dim : Space G → ℝ
  mono : Monotone dim
  join : ∀ U V : Space G, Stable U → Stable V → dim (U ⊔ V) ≤ dim U + dim V
  meet : ∀ U V : Space G, Stable U → Stable V →
    IsClosed (U : Set (Pair G)) → IsClosed (V : Set (Pair G)) →
    dim U + dim V ≤ 2 + dim (U ⊓ V)
  trace : ∀ U : Space G, Stable U → IsClosed (U : Set (Pair G)) →
    ∀ u ∈ U, ∀ v ∈ U,
      (∀ w ∈ U, ⟪u.1,w.1⟫ + ⟪u.2,w.2⟫ = w.1 1) →
      (∀ w ∈ U, ⟪v.1,w.1⟫ + ⟪v.2,w.2⟫ = w.2 1) →
      dim U = u.1 1 + v.2 1
  image : ∀ T : H G →ₗ[ℝ] Pair G, Continuous T →
    (∀ L : H G →L[ℝ] H G, (∀ g v, L (regular G g v) = regular G g (L v)) →
      ∀ x, T (L x) = (L (T x).1,L (T x).2)) → dim T.range ≤ 1

variable (D : Dimension G)

theorem Dimension.zero : D.dim ⊥ = 0 := by
  have hs : Stable (⊥ : Space G) := by
    intro T _ u hu
    simp [show u = 0 from hu]
  have hc : IsClosed ((⊥ : Space G) : Set (Pair G)) := by simp
  simpa using D.trace _ hs hc 0 (by simp) 0 (by simp) (by simp) (by simp)

theorem Dimension.bound_B (a b : G) : D.dim (B a b) ≤ 1 := by
  apply D.image ((evaluation a b).comp (coboundary (regular G)))
  · exact (continuous_id.sub (regular G a).continuous).prodMk
      (continuous_id.sub (regular G b).continuous)
  · intro T hT v
    change (T v - regular G a (T v),T v - regular G b (T v)) =
      (T (v - regular G a v),T (v - regular G b v))
    simp only [map_sub,hT]

theorem fixed_pow (x : G) (v : H G) (h : regular G x v = v) (i : ℕ) :
    regular G (x^i) v = v := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,rep_mul,h,ih]

theorem Dimension.fixed (x : G) {l : ℕ} (hl : 0 < l) (hx : orderOf x = l) :
    D.dim (F x) = 1 / (l:ℝ) := by
  classical
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  let δ : H G := lp.single 2 (1:G) (1:ℝ)
  let f (i : ℕ) := regular G (x^i) δ
  let v : H G := (l:ℝ)⁻¹ • ∑ i ∈ range l, f i
  have hv : (v,0) ∈ F x := by
    refine ⟨?_,rfl⟩
    change regular G x v = v
    dsimp only [v]
    rw [map_smul,map_sum]
    congr 1
    apply sub_eq_zero.mp
    have hh (i : ℕ) : regular G x (f i) = f (i+1) := by
      dsimp only [f]
      rw [pow_succ',rep_mul]
    simp only [hh,← sum_sub_distrib,sum_range_sub]
    dsimp only [f]
    rw [← hx,pow_orderOf_eq_one,pow_zero,sub_self]
  have ht (w : Pair G) (hw : w ∈ F x) : ⟪v,w.1⟫ + ⟪(0:H G),w.2⟫ = w.1 1 := by
    have he (i : ℕ) : ⟪f i,w.1⟫ = w.1 1 := by
      calc
        _ = ⟪regular G (x^i) δ,regular G (x^i) w.1⟫ := by rw [fixed_pow x w.1 hw.1 i]
        _ = _ := by
          rw [LinearIsometryEquiv.inner_map_map]
          simp [δ,lp.inner_single_left]
    dsimp only [v]
    rw [inner_zero_left,add_zero,real_inner_smul_left,sum_inner]
    simp only [he,sum_const,card_range,nsmul_eq_mul,inv_mul_cancel_left₀ hl'.ne']
  have hv1 : v 1 = 1 / (l:ℝ) := by
    dsimp only [v]
    rw [lp.coeFn_smul,Pi.smul_apply,lp.coeFn_sum,Finset.sum_apply,sum_eq_single_of_mem 0
      (mem_range.mpr hl)]
    · simp [f,δ,one_div]
    intro i hi hne
    have hh : x^i ≠ 1 := pow_ne_one_of_lt_orderOf hne (hx.symm ▸ mem_range.mp hi)
    dsimp only [f,δ]
    rw [regular_apply,mul_one, lp.single_apply_ne _ _ _ (inv_ne_one.mpr hh)]
  rw [D.trace (F x) (stable_F _) (closed_F _) _ hv 0 (zero_mem _) ht (by
    intro w hw; simp [show w.2 = 0 from hw.2])]
  simp only [hv1,Prod.snd_zero,lp.coeFn_zero,Pi.zero_apply,add_zero]

end GroupBetti.MW.BP
