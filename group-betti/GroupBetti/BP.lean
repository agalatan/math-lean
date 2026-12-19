-- group-betti/GroupBetti/BP.lean
import GroupBetti.BPSpaces

/-! A regular affine action on a two-generator torsion group that is
unbounded and not metrically proper. The quantitative input and the
dimension rules used in Proposition 17 are explicit hypotheses. -/
noncomputable section
namespace GroupBetti.MW.BP
open Burnside Finset Filter
open scoped lp RealInnerProductSpace Topology

variable {G : Type*} [Group G] {a b x : G} {c : G → H G}

/-- Restricting to a finite subgroup always gives a coboundary. -/
private theorem finite_restriction (hc : Cocycle (regular G) c)
    {K : Subgroup G} (hK : (K : Set G).Finite) :
    ∃ v : H G, ∀ g ∈ K, c g = v - regular G g v := by
  obtain ⟨C,hC⟩ := (hK.image (fun g => ‖c g‖)).bddAbove
  let π := (regular G).comp K.subtype
  let d : K → H G := fun g => c g
  have hd : Cocycle π d := fun g h => hc g h
  obtain ⟨v,hv⟩ := bounded_inner hd (C := C) (fun g => hC ⟨g,g.property,rfl⟩)
  exact ⟨v,fun g hg => hv ⟨g,hg⟩⟩

theorem fixed_of_zero (hc : Cocycle (regular G) c) (hx : c x = 0)
    (hax : x * a = a * x) : regular G x (c a) = c a := by
  have h := hc x a
  rw [hax,hc,hx,map_zero,add_zero,zero_add] at h
  exact h.symm

theorem zero_of_fixed (hc : Cocycle (regular G) c) {l m : ℕ}
    (hl : 0 < l) (hx : x^l = 1) (hm : x = a^m)
    (ha : regular G x (c a) = c a) : c x = 0 := by
  have h : regular G x (c x) = c x := by
    have hsum : c x = ∑ i ∈ range m, regular G (a^i) (c a) := hm ▸ cocycle_pow_sum hc a m
    rw [hsum,map_sum]
    refine sum_congr rfl fun i _ => ?_
    have he : x * a^i = a^i * x := by rw [hm,← pow_add,← pow_add,Nat.add_comm]
    rw [← rep_mul,he,rep_mul,ha]
  have hs := cyclic_sum hc hx
  simp only [fixed_pow x (c x) h,sum_const,card_range,← Nat.cast_smul_eq_nsmul ℝ] at hs
  exact (smul_eq_zero.mp hs).resolve_left (by positivity)

theorem vanishes (hc : Cocycle (regular G) c) (hx : c x = 0) (hb : c b = 0) :
    ∀ g ∈ Subgroup.closure ({x,b} : Set G), c g = 0 := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    rcases (show g=x ∨ g=b from by simpa using h) with rfl|rfl <;> assumption
  | one => exact cocycle_one hc
  | mul u v _ _ hu hv => rw [hc,hu,hv,map_zero,zero_add]
  | inv u _ hu =>
    have h := hc u⁻¹ u
    rw [inv_mul_cancel,cocycle_one hc,hu,map_zero,add_zero] at h
    exact h.symm

/-- If the candidate subgroup were finite, every cocycle pair would
belong to the sum of the coboundary space and the cyclic fixed subspace. -/
theorem finite_forces_inclusion (hax : x*a = a*x)
    (hfin : (Subgroup.closure ({x,b} : Set G) : Set G).Finite) :
    Z a b ≤ B a b ⊔ F x := by
  rintro u ⟨c,rfl⟩
  have hc : Cocycle (regular G) c.val := c.property
  obtain ⟨v,hv⟩ := finite_restriction hc hfin
  let d := coboundary (regular G) v
  let e := c - d
  have he : Cocycle (regular G) e.val := e.property
  have hz (g : G) (hg : g ∈ ({x,b} : Set G)) : e.val g = 0 := by
    change c.val g - (v - regular G g v) = 0
    exact sub_eq_zero.mpr (hv g (Subgroup.subset_closure hg))
  refine Submodule.mem_sup.mpr ⟨evaluation a b d,⟨v,rfl⟩,evaluation a b e,?_,?_⟩
  · exact ⟨fixed_of_zero he (hz x (by simp)) hax,hz b (by simp)⟩
  · rw [← map_add,show d+e=c by dsimp [e]; abel]

/-- Every nonzero regular cocycle vanishing on an infinite set is unbounded. -/
theorem no_bound (hc : Cocycle (regular G) c)
    (hzero : {g | c g = 0}.Infinite) (hne : ∃ g, c g ≠ 0) :
    ∀ C : ℝ, ∃ g, C < ‖c g‖ := by
  intro C
  by_contra! h
  obtain ⟨v,hv⟩ := bounded_inner hc h
  have hv0 : v ≠ 0 := by
    obtain ⟨g,hg⟩ := hne
    exact fun h => hg (by rw [hv,h,map_zero,sub_zero])
  have hp : 0 < ⟪v,v⟫ := by rw [real_inner_self_eq_norm_sq]; positivity
  have hf : {g | ¬ ⟪regular G g v,v⟫ < ⟪v,v⟫}.Finite :=
    (regular_mixing G v v).eventually (gt_mem_nhds hp)
  apply hzero
  refine hf.subset (fun g hg => ?_)
  have he : regular G g v = v := (sub_eq_zero.mp ((hv g).symm.trans hg)).symm
  simp [he]

/-- The cocycle vanishes identically on an infinite subgroup. -/
def BadRegular (G : Type*) [Group G] : Prop :=
  ∃ (K : Subgroup G) (c : G → H G), (K : Set G).Infinite ∧
    Cocycle (regular G) c ∧ Mixing (regular G) ∧ (∀ g ∈ K, c g = 0) ∧
    (∀ C : ℝ, ∃ g, C < ‖c g‖) ∧ ¬Proper c

universe u

/-- Bounded or metrically proper for every affine Hilbert action
whose linear part is mixing. -/
def BPzero (G : Type u) [Group G] : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (π : Rep G E) (c : G → E), Mixing π → Cocycle π c →
      (∃ C : ℝ, ∀ g, ‖c g‖ ≤ C) ∨ Proper c

theorem BadRegular.not_BPzero (h : BadRegular G) : ¬ BPzero G := by
  obtain ⟨K,c,_,hc,hm,_,hu,hp⟩ := h
  intro hbp
  rcases hbp _ (regular G) c hm hc with ⟨C,hC⟩|h
  · obtain ⟨g,hg⟩ := hu C
    exact (hC g).not_gt hg
  · exact hp h

variable (D : Dimension G) {l : ℕ}

theorem first_not_one
    (hgen : Subgroup.closure ({a,b} : Set G) = ⊤)
    (hd : 1 < D.dim (Z a b)) : a ≠ 1 := by
  intro ha
  have h0 : Z a b ⊓ F (1:G) = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro w hw
    obtain ⟨c,rfl⟩ := hw.1
    have hc : Cocycle (regular G) c.val := c.property
    exact Prod.ext (show c.val a = 0 by rw [ha,cocycle_one hc]) hw.2.2
  have h := D.meet _ _ (stable_Z a b) (stable_F (1:G)) (closed_Z hgen) (closed_F _)
  rw [h0,D.zero,D.fixed _ (Nat.zero_lt_succ 0) orderOf_one] at h
  norm_num at h
  linarith

/-- A strict threshold suffices. For a two-generator p-group it
corresponds to first ℓ²-Betti number strictly greater than 1−1/p. -/
theorem large_pair (hp : l.Prime) (hg : IsPGroup l G)
    (hgen : Subgroup.closure ({a,b} : Set G) = ⊤)
    (hd : 2 - 1 / (l:ℝ) < D.dim (Z a b)) :
    BadRegular G := by
  have : Fact l.Prime := ⟨hp⟩
  have hl : (2:ℝ) ≤ l := by exact_mod_cast hp.two_le
  have hl' : 0 < (l:ℝ) := by linarith
  have hq : 1 / (l:ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hl
  have ha := first_not_one D hgen (by linarith)
  obtain ⟨n,hn⟩ := hg.exists_orderOf_eq_pow a
  have hne : orderOf a ≠ 0 := hn.symm ▸ pow_ne_zero _ hp.ne_zero
  let m := orderOf a / l
  let x := a ^ m
  have hx : orderOf x = l := orderOf_pow_orderOf_div hne (hg.dvd_orderOf ha)
  have hdim := D.fixed x hp.pos hx
  have hax : x*a = a*x := by dsimp [x]; rw [← pow_succ,← pow_succ']
  let K := Subgroup.closure ({x,b} : Set G)
  have hK : (K : Set G).Infinite := by
    intro hfin
    have h := (D.mono (finite_forces_inclusion hax hfin)).trans
      (D.join _ _ (stable_B a b) (stable_F x))
    linarith only [h,hdim,D.bound_B a b,hd,hq]
  have hne : Z a b ⊓ F x ≠ ⊥ := by
    intro h0
    have h := D.meet _ _ (stable_Z a b) (stable_F x) (closed_Z hgen) (closed_F x)
    rw [h0,D.zero] at h
    linarith only [h,hdim,hd]
  rw [Ne,Submodule.eq_bot_iff] at hne
  push Not at hne
  obtain ⟨w,hw,hnw⟩ := hne
  obtain ⟨c,rfl⟩ := hw.1
  have hc : Cocycle (regular G) c.val := c.property
  have hca : c.val a ≠ 0 := fun h => hnw (Prod.ext h hw.2.2)
  have hcx : c.val x = 0 :=
    zero_of_fixed hc hp.pos (by rw [← hx,pow_orderOf_eq_one]) (m := m) rfl hw.2.1
  have hz : ∀ g ∈ K, c.val g = 0 := vanishes hc hcx hw.2.2
  have hzero : {g | c.val g = 0}.Infinite := hK.mono (fun g hg => hz g hg)
  refine ⟨K,c.val,hK,hc,regular_mixing G,hz,no_bound hc hzero ⟨a,hca⟩,?_⟩
  intro h
  exact hzero ((h 0).subset (fun g hg => by simp [show c.val g = 0 from hg]))

/-- The two-generator numerical input of Lück–Osin for epsilon = 1/(2l),
expressed in the generator-pair model. The real regular dimension is
the parameter in this formulation. The existence of the dimension
calculus itself is part of the input. -/
def LuckOsinInput (l : ℕ) : Prop :=
  ∃ (G : Type u) (_ : Group G), Group.ResiduallyFinite G ∧ IsPGroup l G ∧
    ∃ (a b : G) (D : Dimension G), Subgroup.closure ({a,b} : Set G) = ⊤ ∧
      2 - 1 / (2 * (l:ℝ)) ≤ D.dim (Z a b)

/-- Proposition 17 conditional on the explicit Lück–Osin and dimension input. -/
theorem torsion_counterexample (hp : l.Prime) (hlo : LuckOsinInput.{u} l) :
    ∃ (G : Type u) (_ : Group G), Group.ResiduallyFinite G ∧ IsPGroup l G ∧
      (∃ a b : G, Subgroup.closure ({a,b} : Set G) = ⊤) ∧ BadRegular G ∧ ¬BPzero G := by
  obtain ⟨G,inst,hr,hg,a,b,D,hgen,hd⟩ := hlo
  have hl : 0 < (l:ℝ) := by exact_mod_cast hp.pos
  have hh : 1 / (2 * (l:ℝ)) < 1 / (l:ℝ) := one_div_lt_one_div_of_lt hl (by linarith)
  have hc := large_pair D hp hg hgen (by linarith)
  exact ⟨G,inst,hr,hg,⟨a,b,hgen⟩,hc,hc.not_BPzero⟩

end GroupBetti.MW.BP
