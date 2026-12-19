-- Burnside5/Core/SimpleResidual.lean
import Burnside5.Core.Residual

namespace Burnside5

/-!
A normal subgroup H that is perfect cannot have its nonabelian simple
quotient kernels permuted nontrivially by conjugation in an exponent-five
ambient group. Four distinct nonidentity translates have intersection
surjecting onto the original quotient. The fifth-power norm forces that
intersection into the kernel instead.
-/
namespace Burnside
open Subgroup

private theorem intersection_outside {H : Type*} [Group H] [Group.IsPerfect H]
    (M : Subgroup H) (hn : M.Normal) (hp : M ≠ ⊤)
    (max : ∀ N : Subgroup H, N.Normal → M ≤ N → N = ⊤ ∨ N = M)
    {U V : Subgroup H} [U.Normal] [V.Normal]
    (u : ¬ U ≤ M) (v : ¬ V ≤ M) : ¬ U ⊓ V ≤ M := by
  intro le
  have full (L : Subgroup H) [L.Normal] (h : ¬ L ≤ M) : L ⊔ M = ⊤ := by
    rcases max _ (inferInstance : (L ⊔ M).Normal) le_sup_right with e|e
    · exact e
    · exact (h (sup_eq_right.mp e)).elim
  have h : ⁅U ⊔ M,V ⊔ M⁆ ≤ M := by
    rw [commutator_sup_right,commutator_sup_left]
    exact sup_le (sup_le ((commutator_le_inf U V).trans le)
      (commutator_le_right U M)) (commutator_le_left M _)
  rw [full U u,full V v,← _root_.commutator_def,Group.IsPerfect.commutator_eq_top] at h
  exact hp (top_unique h)

variable {G : Type*} [Group G]

private theorem norm_in (five : Five G) (D : Subgroup G) (g u : G)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → cj u (g^i) ∈ D) : u ∈ D := by
  let v := cj u (g^4) * cj u (g^3) * cj u (g^2) * cj u (g^1)
  have hv : v ∈ D := D.mul_mem (D.mul_mem (D.mul_mem
    (h 4 (by decide) (by decide)) (h 3 (by decide) (by decide)))
    (h 2 (by decide) (by decide))) (h 1 (by decide) (by decide))
  have e : v*u = 1 := by
    calc
      _ = (g^5)⁻¹ * (g*u)^5 := by unfold v cj; simp only [pow_succ,pow_zero]; group
      _ = 1 := by rw [five,five,inv_one,one_mul]
  rw [← mul_eq_one_iff_inv_eq.mp e]
  exact D.inv_mem hv

private theorem translated_not_le (five : Five G) (D : Subgroup G) (g : G)
    (h : ¬ ∀ z ∈ D, g*z*g⁻¹ ∈ D) (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 4) :
    ¬ ∀ z ∈ D, g^i*z*(g^i)⁻¹ ∈ D := by
  intro hi'
  have all (n : ℕ) (z : G) (hz : z ∈ D) : (g^i)^n * z * ((g^i)^n)⁻¹ ∈ D := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ',show g^i*(g^i)^n*z*(g^i*(g^i)^n)⁻¹ =
        g^i * ((g^i)^n * z * ((g^i)^n)⁻¹) * (g^i)⁻¹ by group]
      exact hi' _ ih
  obtain ⟨n,e⟩ : ∃ n : ℕ, (g^i)^n = g := by
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl
    · exact ⟨1,by simp⟩
    · exact ⟨3,by rw [← pow_mul,show 2*3=5+1 by decide,pow_succ,five,one_mul]⟩
    · exact ⟨2,by rw [← pow_mul,show 3*2=5+1 by decide,pow_succ,five,one_mul]⟩
    · exact ⟨4,by rw [← pow_mul,show 4*4=5*3+1 by decide,pow_succ,pow_mul,five,one_pow,one_mul]⟩
  apply h
  intro z hz
  simpa only [e] using all n z hz

theorem maximal_normal_lifts (five : Five G) (H : Subgroup G) [H.Normal]
    [Group.IsPerfect H] (M : Subgroup H) (hn : M.Normal) (hp : M ≠ ⊤)
    (max : ∀ N : Subgroup H, N.Normal → M ≤ N → N = ⊤ ∨ N = M) :
    (M.map H.subtype).Normal := by
  let D := M.map H.subtype
  have stable (g : G) : ∀ z ∈ D, g*z*g⁻¹ ∈ D := by
    by_contra fail
    let a : ℕ → MulAut H := fun i => MulAut.conjNormal (g^i)
    let L : ℕ → Subgroup H := fun i => M.map (a i).toMonoidHom
    have norm (i : ℕ) : (L i).Normal := hn.map _ (a i).surjective
    have out (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 4) : ¬ L i ≤ M := by
      intro le
      apply translated_not_le five D g fail i lo hi
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨a i z, le (mem_map_of_mem _ hz), MulAut.conjNormal_apply _ _⟩
    have o₁ := out 1 (by decide) (by decide)
    have o₂ := out 2 (by decide) (by decide)
    have o₃ := out 3 (by decide) (by decide)
    have o₄ := out 4 (by decide) (by decide)
    have outside := intersection_outside M hn hp max
      (intersection_outside M hn hp max o₁ o₂) (intersection_outside M hn hp max o₃ o₄)
    apply outside
    intro z hz
    have h : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → cj z.val (g^i) ∈ D := by
      intro i lo hi
      have zi : z ∈ L i := by
        rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl
        · exact hz.1.1
        · exact hz.1.2
        · exact hz.2.1
        · exact hz.2.2
      obtain ⟨v,hv,rfl⟩ := Subgroup.mem_map.mp zi
      refine ⟨v,hv,?_⟩
      change v.val = cj ((MulAut.conjNormal (g^i)) v).val (g^i)
      rw [MulAut.conjNormal_apply,cj]
      group
    obtain ⟨w,hw,eq⟩ := norm_in five D g z.val h
    exact (show w = z from Subtype.ext eq) ▸ hw
  exact ⟨fun z hz g => stable g z hz⟩

end Burnside

end Burnside5
