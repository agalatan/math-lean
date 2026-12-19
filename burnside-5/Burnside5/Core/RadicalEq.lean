-- Burnside5/Core/RadicalEq.lean
import Burnside5.Core.LFOrbit

namespace Burnside5

/-!
Comparison between the FC-centre, the centralizer of the finite residual,
the upper central series, and the locally finite radical.
-/
namespace Burnside.RadicalEq
open Subgroup Residual
open scoped commutatorElement
variable {G : Type*} [Group G]

theorem centralizer_eq_fc [(K G).FiniteIndex] (h : Five G) :
    C G = FC.radical G := by
  ext x
  exact mem_C_iff_finiteIndex.trans (FC.radical_iff_finiteIndex h x).symm

theorem centralizer_le_local [(K G).FiniteIndex] (h : Five G) :
    C G ≤ LF.radical G := by
  rw [centralizer_eq_fc h]
  rintro x ⟨M,_,_,hm⟩
  exact LF.le_radical (LF.local_of_finite M) hm

theorem upper_le_centralizer [Group.FG G] [(K G).FiniteIndex] (h : Five G) (n : ℕ) :
    upperCentralSeries G n ≤ C G := by
  have : Group.IsPerfect (K G) := perfect h
  induction n with
  | zero => rw [upperCentralSeries_zero]; exact bot_le
  | succ n ih =>
    apply centralizer_lift
    exact (commutator_mono le_rfl le_top).trans ((commutator_upperCentralSeries_top_le G n).trans ih)

private theorem shrink (h : Five G) (M : Subgroup G) [M.Normal] [Finite M] [Nontrivial M] :
    5 * Nat.card (M.map (QuotientGroup.mk' (center G))) ≤ Nat.card M := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have p : IsPGroup 5 G := fun z => ⟨1,by simpa only [pow_one] using h z⟩
  have dvd : 5 ∣ Nat.card M := by
    obtain ⟨n,hn,he⟩ := (p.to_subgroup M).nontrivial_iff_card.mp inferInstance
    rw [he]; exact dvd_pow_self _ hn.ne'
  obtain ⟨z,hz,ne⟩ := (p.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point M
    dvd (a := 1) (fun g => smul_one g)
  have hc : z.val ∈ center G := by
    apply mem_center_iff.mpr
    intro g
    apply mul_inv_eq_iff_eq_mul.mp
    exact congrArg Subtype.val (hz (ConjAct.toConjAct g))
  let q := QuotientGroup.mk' (center G)
  let f := q.subgroupMap M
  have hk : z ∈ f.ker := MonoidHom.mem_ker.mpr (Subtype.ext ((QuotientGroup.eq_one_iff _).mpr hc))
  have nt : Nontrivial f.ker := ⟨⟨1,⟨z,hk⟩,fun e => ne (congrArg Subtype.val e)⟩⟩
  obtain ⟨n,hn,he⟩ := ((p.to_subgroup M).to_subgroup f.ker).nontrivial_iff_card.mp nt
  have hl : 5 ≤ Nat.card f.ker := by
    rw [he]; exact Nat.le_self_pow hn.ne' _
  exact (Nat.mul_le_mul_right _ hl).trans_eq
    (Subgroup.card_ker_mul_card_of_surjective (q.subgroupMap_surjective M))

/-- A finite normal subgroup of size at most 5^n lies in the nth upper
central term, even when the ambient exponent-five group is infinite. -/
theorem finite_normal_upper (n : ℕ) (h : Five G) (M : Subgroup G) [M.Normal] [Finite M]
    (bound : Nat.card M ≤ 5^n) : M ≤ upperCentralSeries G n := by
  induction n generalizing G with
  | zero =>
    by_contra hn
    rw [upperCentralSeries_zero,le_bot_iff] at hn
    have := M.nontrivial_iff_ne_bot.mpr hn
    exact (Nat.not_lt_of_ge bound) (by simpa only [pow_zero] using (Finite.one_lt_card (α := M)))
  | succ n ih =>
    by_cases hm : M = ⊥
    · rw [hm]; exact bot_le
    have := M.nontrivial_iff_ne_bot.mpr hm
    let q := QuotientGroup.mk' (center G)
    have hq := QuotientGroup.mk'_surjective (center G)
    have := Finite.of_surjective _ (q.subgroupMap_surjective M)
    have := Subgroup.Normal.map inferInstance q hq
      (H := M)
    rw [← comap_upperCentralSeries_quotient_center]
    apply map_le_iff_le_comap.mp
    apply ih (five_of_surjective h q hq)
    rw [pow_succ'] at bound
    exact Nat.le_of_mul_le_mul_left ((shrink h M).trans bound) (by decide)

theorem centralizer_eq_hypercentre [Group.FG G] [(K G).FiniteIndex] (h : Five G) :
    C G = ⨆ n, upperCentralSeries G n := by
  refine le_antisymm ?_ (iSup_le (upper_le_centralizer h))
  rw [centralizer_eq_fc h]
  rintro x ⟨M,_,_,hm⟩
  have p : IsPGroup 5 G := fun z => ⟨1,by simpa only [pow_one] using h z⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨n,he⟩ := IsPGroup.iff_card.mp (p.to_subgroup M)
  exact ((finite_normal_upper n h M he.le).trans (le_iSup _ n)) hm

end Burnside.RadicalEq

end Burnside5
