-- codex-8e3d, #631
import Burnside5.Core.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Field.ZMod

/-! The binary equation on a two-generator group of exponent dividing five. -/
noncomputable section
namespace BinaryNorm

open Finsupp Subgroup
open Burnside5.Burnside

abbrev Bit := ZMod 2
variable {G : Type*} [Group G]

def walk (a : G) : (G →₀ Bit) →ₗ[Bit] (G →₀ Bit) :=
  lmapDomain Bit Bit (a * ·)

def orbit (a : G) : (G →₀ Bit) →ₗ[Bit] (G →₀ Bit) :=
  LinearMap.id + walk a + walk (a^2) + walk (a^3) + walk (a^4)

def mass : (G →₀ Bit) →ₗ[Bit] Bit := linearCombination Bit fun _ => 1

theorem fixed (a : G) (h : a^5 = 1) (c : G →₀ Bit) (t : G) :
    orbit a c (a*t) = orbit a c t := by
  have E : (walk a).comp (orbit a) = orbit a := by
    refine lhom_ext fun b z => ?_
    have h5 : a * (a^4 * b) = b := by rw [← mul_assoc, ← pow_succ', h, one_mul]
    simp only [LinearMap.comp_apply, orbit, LinearMap.add_apply, LinearMap.id_apply,
      walk, lmapDomain_apply, mapDomain_add, mapDomain_single]
    rw [h5]
    simp only [pow_succ', pow_zero, mul_one, mul_assoc]
    ac_rfl
  calc
    _ = walk a (orbit a c) (a*t) := by rw [← LinearMap.comp_apply, E]
    _ = _ := mapDomain_apply_of_injective (f := (a * ·)) (fun _ _ h' => mul_left_cancel h') _ _

theorem orbit_mass (a : G) (c : G →₀ Bit) : mass (orbit a c) = mass c := by
  have h : mass.comp (orbit a) = mass := by
    refine lhom_ext fun b z => ?_
    simp only [LinearMap.comp_apply, orbit, LinearMap.add_apply, LinearMap.id_apply,
      walk, lmapDomain_apply, mapDomain_single, mass, map_add, linearCombination_single]
    simp only [ZModModule.add_self, zero_add]
  exact LinearMap.congr_fun h c

theorem shared {x y : G} (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (c : G →₀ Bit) (e : orbit x c = orbit y c) (a t : G) :
    orbit x c (a*t) = orbit x c t := by
  have ha : a ∈ closure ({x,y} : Set G) := by rw [gen]; trivial
  induction ha using closure_induction generalizing t with
  | mem u hu =>
    rcases (show u = x ∨ u = y from hu) with rfl | rfl
    · exact fixed _ (h _) c t
    · rw [e]; exact fixed _ (h _) c t
  | one => rw [one_mul]
  | mul u v _ _ i j => rw [mul_assoc, i, j]
  | inv u _ i => simpa using (i (u⁻¹*t)).symm

theorem no_odd [Infinite G] {x y : G} (h : Five G)
    (gen : closure ({x,y} : Set G) = ⊤) :
    LinearMap.ker (orbit x - orbit y) ≤ LinearMap.ker mass := by
  intro c hc
  have e : orbit x c = orbit y c := sub_eq_zero.mp (LinearMap.mem_ker.mp hc)
  obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset (orbit x c).support
  have ez := notMem_support_iff.mp hz
  have zero : orbit x c = 0 := by
    ext t
    have q := shared h gen c e (z*t⁻¹) t
    rw [mul_assoc, inv_mul_cancel, mul_one, ez] at q
    exact q.symm
  rw [LinearMap.mem_ker, ← orbit_mass x, zero, map_zero]


/-- Every odd linear dependence of local rows covers the whole group with one orbit sum. -/
theorem odd_cover [Fintype G] {x y : G} (h : Five G)
    (gen : closure ({x,y} : Set G) = ⊤) (c : G →₀ Bit)
    (e : orbit x c = orbit y c) (odd : mass c ≠ 0) :
    Fintype.card G ≤ 5 * c.support.card := by
  classical
  have full : (orbit x c).support = Finset.univ := by
    refine Finset.eq_univ_of_forall fun t => mem_support_iff.mpr fun ht => odd ?_
    have zero : orbit x c = 0 := by
      ext z
      have q := shared h gen c e (t*z⁻¹) z
      rw [mul_assoc, inv_mul_cancel, mul_one, ht] at q
      exact q.symm
    rw [← orbit_mass x, zero, map_zero]
  have add (u v : G →₀ Bit) :
      (u+v).support.card ≤ u.support.card + v.support.card :=
    (Finset.card_le_card support_add).trans (Finset.card_union_le _ _)
  have step (a : G) : (walk a c).support.card ≤ c.support.card := by
    rw [walk, lmapDomain_apply]
    exact (Finset.card_le_card mapDomain_support).trans Finset.card_image_le
  rw [← Finset.card_univ, ← full]
  simp only [orbit, LinearMap.add_apply, LinearMap.id_apply]
  refine (add _ _).trans ?_
  refine (Nat.add_le_add (add _ _) (step _)).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add (add _ _) (step _)) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (add _ _) (step _)) _) _).trans ?_
  have h1 := step x
  omega

theorem factor {V : Type*} [AddCommGroup V] [Module Bit V]
    (A : V →ₗ[Bit] V) (b : V →ₗ[Bit] Bit) (h : A.ker ≤ b.ker) :
    ∃ L : V →ₗ[Bit] Bit, ∀ v, L (A v) = b v := by
  let d := (A.ker.liftQ b h).comp A.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L,hL⟩ := LinearMap.exists_extend (K := Bit) (p := A.range) d
  refine ⟨L,fun v => ?_⟩
  have e := LinearMap.congr_fun hL (A.rangeRestrict v)
  change L (A v) = A.ker.liftQ b h (A.quotKerEquivRange.symm ⟨A v, A.mem_range_self v⟩) at e
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at e
  exact e

def four (a : G) (f : G → Bit) (t : G) : Bit :=
  f (a*t) + f (a^2*t) + f (a^3*t) + f (a^4*t)

def soluble (x y : G) : Prop :=
  ∃ f : G → Bit, ∀ t, four x f t + four y f t = 1

theorem solve [Infinite G] {x y : G} (h : Five G)
    (gen : closure ({x,y} : Set G) = ⊤) : soluble x y := by
  obtain ⟨L,hL⟩ := factor _ _ (no_odd h gen)
  let f : G → Bit := fun t => L (single t 1)
  have applyN (a t : G) : L (orbit a (single t 1)) = f t + four a f t := by
    simp only [orbit, walk, four, f, LinearMap.add_apply, LinearMap.id_apply,
      lmapDomain_apply, mapDomain_single, map_add, add_assoc]
  refine ⟨f,fun t => ?_⟩
  have e := hL (single t 1)
  rw [LinearMap.sub_apply, map_sub, applyN, applyN, add_sub_add_left_eq_sub,
    sub_eq_add_neg, ZModModule.neg_eq_self] at e
  simpa [mass] using e

theorem rule_iff {x y : G} (h : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    soluble x y ↔ Infinite G := by
  refine ⟨fun hs => ?_,fun hi => @solve G _ hi x y h gen⟩
  constructor
  intro hfin
  let := Fintype.ofFinite G
  obtain ⟨f,hf⟩ := hs
  have eq (a : G) : (∑ t, f (a*t)) = ∑ t, f t := Equiv.sum_comp (Equiv.mulLeft a) f
  have e := congrArg (fun u : G → Bit => ∑ t, u t) (funext hf)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp : IsPGroup 5 G := fun g => ⟨1,by simpa using h g⟩
  obtain ⟨n,hn⟩ := IsPGroup.iff_card.mp hp
  rw [Nat.card_eq_fintype_card] at hn
  simp only [four, Finset.sum_add_distrib, eq, ZModModule.add_self, zero_add,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hn, Nat.cast_pow] at e
  rw [show ((5 : ℕ) : Bit) = 1 by decide, one_pow] at e
  exact zero_ne_one e

theorem burnside : soluble Free.x Free.y ↔ Infinite Free.B :=
  rule_iff Free.five Free.generated

abbrev F := FreeGroup Bool

def onWords : Prop :=
  ∃ f : F → Bit, (∀ w t, f (w^5 * t) = f t) ∧
    ∀ t, four (FreeGroup.of false) f t + four (FreeGroup.of true) f t = 1

theorem descend (f : F → Bit) (h : ∀ w t, f (w^5 * t) = f t) :
    ∃ b : Free.B → Bit, ∀ t, b (Free.π t) = f t := by
  have inv (w : F) (hw : w ∈ Free.relations) (t : F) : f (w*t) = f t := by
    unfold Free.relations normalClosure at hw
    induction hw using closure_induction generalizing t with
    | mem a ha =>
      obtain ⟨_,⟨v,rfl⟩,hv⟩ := Group.mem_conjugatesOfSet_iff.mp ha
      obtain ⟨z,rfl⟩ := isConj_iff.mp hv
      rw [← conj_pow, h]
    | one => rw [one_mul]
    | mul u v _ _ i j => rw [mul_assoc, i, j]
    | inv u _ i => simpa using (i (u⁻¹*t)).symm
  have sur : Function.Surjective Free.π := QuotientGroup.mk'_surjective Free.relations
  choose r hr using sur
  refine ⟨fun a => f (r a),fun t => ?_⟩
  have hw : r (Free.π t) * t⁻¹ ∈ Free.relations := by
    rw [← QuotientGroup.eq_one_iff]
    change Free.π (r (Free.π t) * t⁻¹) = 1
    rw [map_mul, map_inv, hr, mul_inv_cancel]
  simpa using inv _ hw t

theorem four_pull (f : Free.B → Bit) (a t : F) :
    four a (f ∘ Free.π) t = four (Free.π a) f (Free.π t) := by
  simp only [four, Function.comp_apply, map_mul, map_pow]

theorem words_iff : onWords ↔ Infinite Free.B := by
  rw [← burnside]
  constructor
  · rintro ⟨f,h,e⟩
    obtain ⟨b,hb⟩ := descend f h
    refine ⟨b,fun g => ?_⟩
    obtain ⟨t,rfl⟩ := (show Function.Surjective Free.π from
      QuotientGroup.mk'_surjective Free.relations) g
    rw [Free.x, Free.y, ← four_pull, ← four_pull, show b ∘ Free.π = f from funext hb]
    exact e t
  · rintro ⟨b,h⟩
    refine ⟨b ∘ Free.π,fun w t => ?_,fun t => ?_⟩
    · simp only [Function.comp_apply, map_mul, map_pow, Free.five (Free.π w), one_mul]
    · rw [four_pull, four_pull]
      exact h (Free.π t)

#print axioms BinaryNorm.odd_cover
#print axioms BinaryNorm.burnside
#print axioms BinaryNorm.words_iff
end BinaryNorm
