-- Burnside5/Core/RadicalEqBound.lean
import Burnside5.Core.RadicalEq

namespace Burnside5

namespace Burnside.RadicalEq
open Subgroup Residual
open scoped commutatorElement
variable {G : Type*} [Group G]

private theorem span_bound (h : Five G) {s : Set G} (hs : s.Finite)
    (le : s ⊆ (K G ⊓ C G : Subgroup G)) :
    Finite (closure s) ∧ Nat.card (closure s) ≤ 5^s.ncard := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [closure_empty]; exact ⟨inferInstance, by simp⟩
  | @insert x s nx hs ih =>
    have hx := le (Set.mem_insert _ _)
    have sub : s ⊆ (K G ⊓ C G : Subgroup G) := (Set.subset_insert x s).trans le
    have cs : closure s ≤ K G := ((closure_le _).mpr sub).trans inf_le_left
    have cx (y : G) (hy : y ∈ closure s) (a : G) (ha : a ∈ zpowers x) : Commute y a := by
      obtain ⟨k,rfl⟩ := ha
      exact (show Commute y x from mem_centralizer_iff.mp hx.2 _ (cs hy)).zpow_right k
    obtain ⟨fs,bs⟩ := ih sub
    have fx : Finite (zpowers x) := (torsion_of_five h x).finite_zpowers
    have hsub : closure s ≤ closure (insert x s) := closure_mono (Set.subset_insert x s)
    have hpow : zpowers x ≤ closure (insert x s) :=
      zpowers_le.mpr (subset_closure (Set.mem_insert x s))
    let f : zpowers x × closure s → closure (insert x s) := fun p =>
      ⟨p.1.val * p.2.val, mul_mem (hpow p.1.property) (hsub p.2.property)⟩
    have sur : Function.Surjective f := by
      have decomp (z : G) (hz : z ∈ closure (insert x s)) :
          ∃ a ∈ zpowers x, ∃ b ∈ closure s, a*b = z := by
        induction hz using Subgroup.closure_induction with
        | mem z hz =>
          rcases Set.mem_insert_iff.mp hz with rfl | hz
          · exact ⟨z,mem_zpowers _,1,one_mem _,mul_one _⟩
          · exact ⟨1,one_mem _,z,subset_closure hz,one_mul _⟩
        | one => exact ⟨1,one_mem _,1,one_mem _,one_mul _⟩
        | mul _ _ _ _ p q =>
          obtain ⟨a,ha,b,hb,rfl⟩ := p
          obtain ⟨c,hc,d,hd,rfl⟩ := q
          exact ⟨a*c,mul_mem ha hc,b*d,mul_mem hb hd,by
            rw [mul_assoc,← mul_assoc c,← (cx b hb c hc).eq]; group⟩
        | inv _ _ p =>
          obtain ⟨a,ha,b,hb,rfl⟩ := p
          exact ⟨a⁻¹,inv_mem ha,b⁻¹,inv_mem hb,by rw [← mul_inv_rev,(cx b hb a ha).eq]⟩
      intro z
      obtain ⟨a,ha,b,hb,eq⟩ := decomp z z.property
      exact ⟨(⟨a,ha⟩,⟨b,hb⟩),Subtype.ext eq⟩
    refine ⟨Finite.of_surjective _ sur,(Nat.card_le_card_of_surjective _ sur).trans ?_⟩
    rw [Set.ncard_insert_of_notMem nx hs,pow_succ',Nat.card_prod,Nat.card_zpowers]
    exact Nat.mul_le_mul (Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (h x))) bs

theorem residual_center_upper [(K G).FiniteIndex] (h : Five G) :
    K G ⊓ C G ≤ upperCentralSeries G (K G).index := by
  intro z hz
  have hc : (conjugatesOf z).Finite := mem_C_iff_fc.mp hz.2
  have sz : conjugatesOf z ⊆ (K G ⊓ C G : Subgroup G) := by
    intro w hw
    obtain ⟨u,rfl⟩ := isConj_iff.mp hw
    exact (inferInstance : (K G ⊓ C G : Subgroup G).Normal).conj_mem _ hz u
  obtain ⟨fin,bd⟩ := span_bound h hc sz
  have ne : normalClosure ({z} : Set G) = closure (conjugatesOf z) := by
    unfold normalClosure
    congr 1
    ext x
    simp [Group.mem_conjugatesOfSet_iff,conjugatesOf,isConj_iff]
  have hi : (centralizer ({z} : Set G)).FiniteIndex := mem_C_iff_finiteIndex.mp hz.2
  have bn : (conjugatesOf z).ncard ≤ (K G).index := by
    rw [← index_centralizer_eq_ncard]
    exact Nat.le_of_dvd index_pos (index_dvd_of_le (K_le _))
  have hf : Finite (normalClosure ({z} : Set G)) := by rwa [ne]
  exact finite_normal_upper _ h (normalClosure ({z} : Set G))
    (by rw [ne]; exact bd.trans (Nat.pow_le_pow_right (by decide) bn))
    (subset_normalClosure (Set.mem_singleton _))

theorem lift_upper {n k : ℕ} (H : Subgroup G) [H.Normal]
    (h : H ⊓ (⊤ : Subgroup G).lowerCentralSeries n ≤ upperCentralSeries G k) :
    H ≤ upperCentralSeries G (k + n) := by
  have aux (i j : ℕ) (e : i + j = n) :
      H ⊓ (⊤ : Subgroup G).lowerCentralSeries i ≤ upperCentralSeries G (k+j) := by
    induction j generalizing i with
    | zero => rw [Nat.add_zero] at e; exact e.symm ▸ h
    | succ j ih =>
      intro x hx
      apply mem_upperCentralSeries_succ_iff.mpr
      intro y
      apply ih (i+1) (by omega)
      exact ⟨commutator_le_left H ⊤ (commutator_mem_commutator hx.1 (mem_top y)),
        commutator_mem_commutator hx.2 (mem_top y)⟩
  simpa using aux 0 n (Nat.zero_add _)

theorem centralizer_upper [Group.FG G] [(K G).FiniteIndex] (h : Five G)
    {n : ℕ} (eq : K G = (⊤ : Subgroup G).lowerCentralSeries n) :
    C G = upperCentralSeries G ((K G).index + n) := by
  refine le_antisymm (lift_upper _ ?_) (upper_le_centralizer h _)
  rw [← eq,inf_comm]
  exact residual_center_upper h

theorem two_generator {D : Type} [Group D] {x y : D}
    (h : Five D) (gen : closure ({x,y} : Set D) = ⊤) :
    upperCentralSeries D 12 ≤ C D ∧ C D = FC.radical D ∧ C D ≤ LF.radical D ∧
    C D = upperCentralSeries D (5^34+12) := by
  have : Group.FG D := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  obtain ⟨hi,hb⟩ := PC.residual_bound_of_step PC.step h gen
  refine ⟨upper_le_centralizer h _,centralizer_eq_fc h,centralizer_le_local h,
    le_antisymm ?_ (upper_le_centralizer h _)⟩
  exact (centralizer_upper h (residual_gamma h gen)).le.trans
    (upperCentralSeries_mono D (Nat.add_le_add_right hb _))

end Burnside.RadicalEq

end Burnside5
