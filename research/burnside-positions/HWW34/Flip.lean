-- codex-2f29
import Burnside5.Core.FortyTwo
namespace Burnside5.Burnside.Last
open Subgroup Residual FortyTwo
variable {G : Type*} [Group G]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem flip_word (a b : G) : word a⁻¹ b⁻¹ = cj (word a b)⁻¹ (a⁻¹*b⁻¹*a⁻¹) := by
  rw [expansion, expansion]
  unfold r cm cj
  group
  simp only [zpow_ofNat, sq, ← mul_assoc]

theorem no_inverse (h : Five G) {u v : G} (e : cj u v = u⁻¹) : u = 1 := by
  have two : cj u (v^2) = u := by
    calc
      _ = cj (cj u v) v := by rw [sq]; unfold cj; group
      _ = u := by rw [e, show cj u⁻¹ v = (cj u v)⁻¹ by unfold cj; group, e, inv_inv]
  have eq : u = u⁻¹ := by
    calc
      _ = cj u (v^5) := by rw [h]; simp [cj]
      _ = cj (cj (cj u (v^2)) (v^2)) v := by unfold cj; group
      _ = u⁻¹ := by rw [two,two,e]
  have sqr : u^2 = 1 := by rw [sq, mul_eq_one_iff_eq_inv]; exact eq
  have t : u^5 = u := by
    rw [show (5:ℕ) = 2*2+1 by rfl, pow_succ, pow_mul, sqr, one_pow, one_mul]
  exact t.symm.trans (h u)

theorem recover (h : Five G) {u v w s : G}
    (p : u*v*w = 1) (q : v*u*cj w⁻¹ s = 1) : w = 1 := by
  have e : cj w u = cj w⁻¹ s := by
    apply mul_left_cancel (a := v*u)
    rw [q]
    calc
      _ = cj (u*v*w) u := by unfold cj; group
      _ = 1 := by rw [p]; simp [cj]
  apply no_inverse (v := u*s⁻¹) h
  calc
    _ = cj (cj w u) s⁻¹ := by unfold cj; group
    _ = w⁻¹ := by rw [e]; unfold cj; group

theorem finite_mod_center (h : Five G) {a b : G}
    (gen : closure ({a,b} : Set G) = ⊤)
    (hu : word a b ∈ center G) : Finite G := by
  let q := QuotientGroup.mk' (center G)
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have e : word (q a) (q b) = 1 := by
    rw [← naturality]
    exact (QuotientGroup.eq_one_iff _).mpr hu
  have hf := finite_of_zero (five_of_surjective h q sur) e
  rw [generated_of_surjective gen q sur] at hf
  have fq : Finite (G ⧸ center G) := Finite.of_surjective
    (⊤ : Subgroup (G ⧸ center G)).subtype (fun g => ⟨⟨g,mem_top g⟩,rfl⟩)
  have hi := finiteIndex_iff_finite_quotient.mpr fq
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  let : CommGroup (center G) := Group.commGroupOfCenterEqTop
    (center_eq_top_iff.mpr inferInstance)
  have fc : Finite (center G) := CommGroup.finite_of_fg_isMulTorsion _
    ((torsion_of_five h).subgroup _)
  exact (finite_iff_finite_and_finiteIndex _).mpr ⟨fc,hi⟩

/-- Both centrality assertions force the 42-letter word into the center. -/
theorem finite_of_two (h : Five G) {a b u v : G}
    (gen : closure ({a,b} : Set G) = ⊤)
    (hu : u*v*word a b ∈ center G) (hv : v*u*word a⁻¹ b⁻¹ ∈ center G) :
    Finite G := by
  apply finite_mod_center h gen
  let q := QuotientGroup.mk' (center G)
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have p : q (u*v*word a b) = 1 := (QuotientGroup.eq_one_iff _).mpr hu
  have t : q (v*u*word a⁻¹ b⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hv
  rw [map_mul,map_mul] at p
  rw [flip_word,map_mul,map_mul] at t
  have e : q (word a b) = 1 := by
    refine recover (five_of_surjective h q sur) (s := q (a⁻¹*b⁻¹*a⁻¹)) p ?_
    simpa only [cj, map_mul, map_inv] using t
  exact (QuotientGroup.eq_one_iff _).mp e

theorem central_image {H : Type*} [Group H] {f : G →* H}
    (sur : Function.Surjective f) {u : G} (e : u ∈ center G) : f u ∈ center H := by
  apply mem_center_iff.mpr
  intro t
  obtain ⟨b, rfl⟩ := sur t
  rw [← map_mul, ← map_mul, mem_center_iff.mp e b]

open Free in
def flipXY : B →* B := lift five x⁻¹ y⁻¹

open Free in
theorem flip_involutive : Function.Involutive flipXY := by
  have eq : flipXY.comp flipXY = MonoidHom.id B := by
    apply Free.hom_ext <;> simp [flipXY]
  intro a
  exact DFunLike.congr_fun eq a

open Free in
theorem finite_of_one (u : B)
    (e : u*flipXY u*word x y ∈ center B) : Finite B := by
  have t := central_image flip_involutive.surjective e
  rw [map_mul, map_mul, flip_involutive u, naturality] at t
  exact finite_of_two five generated e t

end Burnside5.Burnside.Last
