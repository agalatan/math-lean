-- group-betti/GroupBetti/LOTowerStep.lean
import GroupBetti.LOBase

/-! # Finite p-models with preserved witnesses and exact relation orders

At each word, keep a witness to nontriviality if one exists. If all models
satisfy a sufficiently large p-power, no new rule is needed. Otherwise
include a violating model in the product and impose the exact order there.
-/
noncomputable section
namespace GroupBetti.MW.LO
open Filter Finset
open scoped Classical
variable {l : ℕ}

private theorem prodPow {U V : Type} [Group U] [Group V] (x : U) (y : V) (n : ℕ) :
    (x,y)^n = (x^n,y^n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ,ih,pow_succ,pow_succ]; rfl

private def both (M N : Model l) : Model l where
  Q := M.Q × N.Q
  φ := M.φ.prod N.φ
  isp := by
    rintro ⟨x,y⟩
    obtain ⟨m,hm⟩ := M.isp x
    obtain ⟨n,hn⟩ := N.isp y
    refine ⟨m+n,?_⟩
    rw [prodPow,pow_add,pow_mul,hm,one_pow,mul_comm,pow_mul,hn,one_pow]
    rfl

private theorem both_exact {M N : Model l} {D : Rules} (h : Exact D M)
    (hN : Sat D N) : Exact D (both M N) := by
  intro r hr
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    change (M.φ r.1,N.φ r.1)^r.2 = 1
    have hm : M.φ r.1 ^ r.2 = 1 := by rw [← h r hr]; exact pow_orderOf_eq_one _
    rw [prodPow,hm,hN r hr]
    rfl
  · rw [← h r hr]
    apply orderOf_dvd_of_pow_eq_one
    have hv : (M.φ r.1,N.φ r.1)^orderOf ((both M N).φ r.1) = 1 := pow_orderOf_eq_one (M.φ r.1,N.φ r.1)
    rw [prodPow] at hv
    exact congrArg Prod.fst hv

theorem sat_exact {M : Model l} {D : Rules} (h : Exact D M) : Sat D M := by
  intro r hr
  rw [← h r hr]
  exact pow_orderOf_eq_one _

structure Stage (l : ℕ) where
  D : Rules
  M : Model l
  exactOrder : Exact D M

def initial (l : ℕ) : Stage l where
  D := ∅
  M := {Q := PUnit, isp := fun _ => ⟨0,Subsingleton.elim _ _⟩, φ := 1}
  exactOrder := fun _ hr => (notMem_empty _ hr).elim

structure Progress (X Y : Stage l) (w : F) (B : ℕ) : Prop where
  rules : X.D ⊆ Y.D
  maps : ∀ u : F, Y.M.φ u = 1 → X.M.φ u = 1
  decide : Y.M.φ w = 1 → Forced l X.D w
  bound : ∃ k : ℕ, ∀ N : Model l, Sat Y.D N → N.φ w ^ (l^k) = 1
  small : cost Y.D ≤ cost X.D + 1/(B:ℝ)

private theorem witness (X : Stage l) (w : F) :
    ∃ N : Model l, Sat X.D N ∧ (N.φ w = 1 → Forced l X.D w) := by
  by_cases h : Forced l X.D w
  · exact ⟨X.M,sat_exact X.exactOrder,fun _ => h⟩
  unfold Forced at h
  push Not at h
  obtain ⟨N,hN,hw⟩ := h
  exact ⟨N,hN,fun he => (hw he).elim⟩

private theorem cost_add (D : Rules) (w : F) (e B : ℕ) (hB : 0 < B) (he : B ≤ e) :
    cost (insert (w,e) D) ≤ cost D + 1/(B:ℝ) := by
  by_cases hm : (w,e) ∈ D
  · rw [insert_eq_of_mem hm]
    exact le_add_of_nonneg_right (by positivity)
  unfold cost
  rw [sum_insert hm,add_comm]
  exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr he))

theorem step (hp : l.Prime) (X : Stage l) (w : F) (B : ℕ) (hB : 0 < B) :
    ∃ Y : Stage l, Progress X Y w B := by
  by_cases h : ∀ N : Model l, Sat X.D N → N.φ w ^ (l^B) = 1
  · obtain ⟨N,hN,hw⟩ := witness X w
    refine ⟨⟨X.D,both X.M N,both_exact X.exactOrder hN⟩,subset_rfl,
      fun u hu => ?_,fun hu => ?_,⟨B,h⟩,le_add_of_nonneg_right (by positivity)⟩
    · exact congrArg (fun p : X.M.Q × N.Q => p.1) hu
    · exact hw (congrArg (fun p : X.M.Q × N.Q => p.2) hu)
  push Not at h
  obtain ⟨N,hN,hw⟩ := h
  let M := both X.M N
  have hh : M.φ w ^ (l^B) ≠ 1 := by
    intro he
    have hh : (X.M.φ w,N.φ w)^(l^B) = 1 := he
    rw [prodPow] at hh
    exact hw (congrArg Prod.snd hh)
  have : Fact l.Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := M.isp.exists_orderOf_eq_pow (M.φ w)
  have hlt : B < k := by
    by_contra! hle
    exact hh (orderOf_dvd_iff_pow_eq_one.mp (hk.symm ▸ Nat.pow_dvd_pow l hle))
  have hle : B ≤ l^k := le_trans hlt.le (le_trans Nat.lt_two_pow_self.le
    (Nat.pow_le_pow_left hp.two_le k))
  let D := insert (w,l^k) X.D
  have he : Exact D M := by
    intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact hk
    · exact both_exact X.exactOrder hN r hr
  refine ⟨⟨D,M,he⟩,subset_insert _ _,fun u hu => ?_,fun hu => ?_,
    ⟨k,fun P hp => hp _ (mem_insert_self _ _)⟩,cost_add _ _ _ _ hB hle⟩
  · exact congrArg (fun p : X.M.Q × N.Q => p.1) hu
  · change M.φ w = 1 at hu
    exact (hh (by rw [hu,one_pow])).elim

end GroupBetti.MW.LO
