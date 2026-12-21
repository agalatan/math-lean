-- codex-2f29
import Burnside5.Core.Free
import Burnside5.Core.LiftGenerating

/-! Detectability of the single-coset test by finite labels on fifth-power roots. -/
namespace Burnside5.Burnside.RootLabels
open Subgroup
variable {G P : Type} [Group G] [Group P]

def fifths (H : Subgroup G) : Subgroup G :=
  closure ((fun x : G => x ^ 5) '' (H : Set G))

theorem fifth_mem {H : Subgroup G} {x : G} (h : x ∈ H) : x ^ 5 ∈ fifths H :=
  subset_closure ⟨x, h, rfl⟩

abbrev N (G : Type) [Group G] := fifths (⊤ : Subgroup G)

theorem power (x : G) : x ^ 5 ∈ N G := fifth_mem (mem_top x)

instance normalN : (N G).Normal := by
  constructor
  intro x hx g
  have hc : N G ≤ (N G).comap (MulAut.conj g).toMonoidHom := by
    refine (closure_le _).mpr ?_
    rintro _ ⟨a, _, rfl⟩
    change MulAut.conj g (a ^ 5) ∈ N G
    rw [map_pow]
    exact power _
  exact hc hx

/-- The selected subgroup reaches every finite label once fifth powers may be used. -/
theorem lift_label [Finite P] (π : G →* P) (H : Subgroup G)
    (gen : H ⊔ _root_.commutator G = ⊤) (x : G) :
    ∃ r ∈ H ⊔ N G, π r = π x := by
  let L := N G ⊔ π.ker
  have : L.Normal := by unfold L; infer_instance
  have : L.FiniteIndex := finiteIndex_of_le (show π.ker ≤ L from le_sup_right)
  let q := QuotientGroup.mk' L
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective L
  have five : Five (G ⧸ L) := by
    intro z
    obtain ⟨g, rfl⟩ := sur z
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ((show N G ≤ L from le_sup_left) (power g))
  have a : H.map q ⊔ _root_.commutator (G ⧸ L) = ⊤ := by
    have e := congrArg (Subgroup.map q) gen
    rw [Subgroup.map_sup, _root_.map_commutator_eq, Subgroup.map_top, MonoidHom.range_eq_top.mpr sur] at e
    exact e
  have s := Residual.finite_frattini five a
  obtain ⟨h,hh,he⟩ := mem_map.mp (show q x ∈ H.map q by rw [s]; exact mem_top _)
  have lh : h⁻¹ * x ∈ N G ⊔ π.ker := QuotientGroup.eq.mp he
  obtain ⟨n,hn,k,hk,e⟩ := mem_sup_of_normal_right.mp lh
  refine ⟨h * n, mul_mem_sup hh hn, ?_⟩
  have eq : h * n * k = x := by rw [mul_assoc, e, mul_inv_cancel_left]
  simpa only [map_mul, MonoidHom.mem_ker.mp hk, mul_one] using congrArg π eq

/-- Every coatom of a finite 5-group contains all fifth powers. -/
private theorem fifth_coatom [Finite G] (p : IsPGroup 5 G)
    (M : Subgroup G) (hm : IsCoatom M) (x : G) : x ^ 5 ∈ M := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Group.IsNilpotent G := p.isNilpotent
  have : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hm
  obtain ⟨n, hn⟩ := p.index M
  have hp := M.isCoatom_iff_index_prime.mp hm
  have hdiv : M.index ∣ 5 := hp.dvd_of_dvd_pow (dvd_of_eq hn)
  have e : M.index = 5 := (Nat.dvd_prime Nat.prime_five).mp hdiv |>.resolve_left hp.ne_one
  simpa only [e] using M.pow_index_mem x

/-- A finite-index subgroup of a group of bounded 5-power exponent cannot
generate together with the fifth powers unless it is already the whole group. -/
private theorem dense_fifths (T : Subgroup G) [T.FiniteIndex] (k : ℕ)
    (p : ∀ x : G, x ^ (5 ^ k) ∈ T.normalCore)
    (gen : T ⊔ N G = ⊤) : T = ⊤ := by
  let q := QuotientGroup.mk' T.normalCore
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hp : IsPGroup 5 (G ⧸ T.normalCore) := by
    intro y
    obtain ⟨x, rfl⟩ := sur y
    refine ⟨k, ?_⟩
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (p x)
  obtain h | ⟨M, hm, le⟩ := eq_top_or_exists_le_coatom (T.map q)
  · have e := congrArg (Subgroup.comap q) h
    rw [comap_map_eq, comap_top, show q.ker = T.normalCore from QuotientGroup.ker_mk' _,
      sup_eq_left.mpr T.normalCore_le] at e
    exact e
  · have u : T ⊔ N G ≤ M.comap q := by
      refine sup_le (map_le_iff_le_comap.mp le) ((closure_le _).mpr ?_)
      rintro _ ⟨x, _, rfl⟩
      change q (x ^ 5) ∈ M
      rw [map_pow]
      exact fifth_coatom hp M hm _
    rw [gen] at u
    exfalso
    apply hm.1
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := sur y
    exact u (mem_top x)

private theorem finite_sup (H K : Subgroup G) (n : ℕ) (idx : K.relIndex (N G) = 5 ^ n) :
    ((H ⊔ K).subgroupOf (H ⊔ N G)).FiniteIndex := by
  let V := H ⊔ N G
  let T := (H ⊔ K).subgroupOf V
  have : (K.subgroupOf (N G)).FiniteIndex := ⟨by
    change K.relIndex (N G) ≠ 0
    rw [idx]
    exact pow_ne_zero _ (by decide)⟩
  let i : N G →* V := inclusion (show N G ≤ V from le_sup_right)
  let f : (N G ⧸ K.subgroupOf (N G)) → (V ⧸ T) :=
    Quotient.lift (fun x : N G => (↑(i x) : V ⧸ T)) (by
      intro a b hab
      apply QuotientGroup.eq.mpr
      have m : a⁻¹ * b ∈ K.subgroupOf (N G) := QuotientGroup.leftRel_apply.mp hab
      exact (show K ≤ H ⊔ K from le_sup_right) m)
  have s : Function.Surjective f := by
    intro w
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective w
    have e : (v : G) ∈ N G ⊔ H := sup_comm H (N G) ▸ v.property
    obtain ⟨a, ha, b, hb, h⟩ := mem_sup_of_normal_left.mp e
    refine ⟨QuotientGroup.mk (⟨a,ha⟩ : N G), ?_⟩
    change (↑(i ⟨a,ha⟩) : V ⧸ T) = ↑v
    apply QuotientGroup.eq.mpr
    change a⁻¹ * (v : G) ∈ H ⊔ K
    rw [← h, inv_mul_cancel_left]
    exact (show H ≤ H ⊔ K from le_sup_left) hb
  exact finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective f s)

/-- Finite labels can be arbitrary. The quotient they detect on the
fifth-power subgroup is required to be a finite 5-group. -/
theorem join_eq [Finite P] (π : G →* P) (H K : Subgroup G) [K.Normal]
    (gen : H ⊔ _root_.commutator G = ⊤)
    (visible : ∀ a b, π a = π b → (a ^ 5)⁻¹ * b ^ 5 ∈ K)
    (n : ℕ) (idx : K.relIndex (N G) = 5 ^ n) :
    H ⊔ N G ≤ H ⊔ K := by
  let V := H ⊔ N G
  let T := (H ⊔ K).subgroupOf V
  have : T.FiniteIndex := finite_sup H K n idx
  have vk : K.subgroupOf V ≤ T := fun _ h => (show K ≤ H ⊔ K from le_sup_right) h
  have p (v : V) : v ^ (5 ^ (n + 1)) ∈ T.normalCore := by
    have j : K.subgroupOf V ≤ T.normalCore := normal_le_normalCore.mpr vk
    apply j
    rw [pow_succ', pow_mul]
    have h := (K.subgroupOf (N G)).pow_index_mem (⟨(v : G)^5, power (v : G)⟩ : N G)
    rw [show (K.subgroupOf (N G)).index = 5 ^ n from idx] at h
    exact h
  let D := T ⊔ N V
  have sub : V ≤ D.map V.subtype := by
    apply sup_le
    · intro h hh
      exact ⟨⟨h, (show H ≤ V from le_sup_left) hh⟩, (show T ≤ D from le_sup_left)
        ((show H ≤ H ⊔ K from le_sup_left) hh), rfl⟩
    · refine (closure_le _).mpr ?_
      rintro _ ⟨x, _, rfl⟩
      obtain ⟨r, hr, e⟩ := lift_label π H gen x
      have hr5 : r ^ 5 ∈ D.map V.subtype :=
        ⟨(⟨r,hr⟩ : V)^5, (show N V ≤ D from le_sup_right) (power _), rfl⟩
      have m := visible r x e
      have u : (r ^ 5)⁻¹ * x ^ 5 ∈ V :=
        (show N G ≤ V from le_sup_right) (mul_mem (inv_mem (power _)) (power _))
      have l : (r ^ 5)⁻¹ * x ^ 5 ∈ D.map V.subtype :=
        ⟨⟨_,u⟩, (show T ≤ D from le_sup_left) (vk m), rfl⟩
      change x ^ 5 ∈ D.map V.subtype
      simpa only [mul_inv_cancel_left] using (D.map V.subtype).mul_mem hr5 l
  have top : D = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨z, hz, e⟩ := sub x.property
    exact (show z = x from Subtype.ext e) ▸ hz
  have all := dense_fifths T (n+1) p top
  intro x hx
  exact (show (⟨x,hx⟩ : V) ∈ T by rw [all]; exact mem_top _)

/-- The images of *powers of roots from H itself* fill the visible quotient.
Even the ordering of the profile may matter in the target 5-group. -/
theorem fill [Finite P] (π : G →* P) (H K : Subgroup G) [K.Normal]
    (gen : H ⊔ _root_.commutator G = ⊤)
    (visible : ∀ a b, π a = π b → (a ^ 5)⁻¹ * b ^ 5 ∈ K)
    (n : ℕ) (idx : K.relIndex (N G) = 5 ^ n) :
    N G ≤ fifths H ⊔ K := by
  let q := QuotientGroup.mk' K
  refine (closure_le _).mpr ?_
  rintro _ ⟨x, _, rfl⟩
  obtain ⟨r, hr, e⟩ := lift_label π H gen x
  obtain ⟨h,hh,k,hk,e'⟩ := mem_sup_of_normal_right.mp (join_eq π H K gen visible n idx hr)
  have a : q h = q r := by
    rw [← e', map_mul, show q k = 1 from (QuotientGroup.eq_one_iff _).mpr hk, mul_one]
  have b : q (r ^ 5) = q (x ^ 5) := QuotientGroup.eq.mpr (visible r x e)
  have m : (h ^ 5)⁻¹ * x ^ 5 ∈ K := by
    apply QuotientGroup.eq.mp
    change q (h ^ 5) = q (x ^ 5)
    rw [← b, map_pow, map_pow, a]
  exact mem_sup_of_normal_right.mpr ⟨_, fifth_mem hh, _, m, mul_inv_cancel_left _ _⟩

#print axioms fill

end Burnside5.Burnside.RootLabels
