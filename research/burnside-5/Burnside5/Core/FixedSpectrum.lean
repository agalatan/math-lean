-- burnside-5/Burnside5/Core/FixedSpectrum.lean
import Burnside5.Core.CompactCRT

/-! Fixed points modulo the intersection of maximal normal subgroups.
The map need only preserve the individual congruences and the identity. -/
namespace Burnside5.Burnside.Fibers
open Subgroup
variable {R : Type} [Group R]

def radical (R : Type) [Group R] : Subgroup R :=
  Spectrum.ideal (Set.univ : Set (Spectrum R))

variable (f : R → R)
    (compatible : ∀ M : Spectrum R, ∀ u v : R, u⁻¹*v ∈ M.ker → (f u)⁻¹*f v ∈ M.ker)
    (hc : CompactSpace (Spectrum R))

include compatible in
private theorem transfer (M : Spectrum R) {u v : R} (e : u⁻¹*v ∈ M.ker)
    (h : u⁻¹*f u ∈ M.ker) : v⁻¹*f v ∈ M.ker := by
  simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,
    inv_mul_cancel_left] using
      M.ker.mul_mem (M.ker.inv_mem e) (M.ker.mul_mem h (compatible M u v e))

variable [Group.IsPerfect R] [Group.FG R]

include compatible hc in
/-- Each fixed residue has a representative fixed modulo the whole radical. -/
theorem patch_fixed (one : f 1 = 1) (M : Spectrum R) (u : R)
    (fix : u⁻¹*f u ∈ M.ker) :
    ∃ k : R, u⁻¹*k ∈ M.ker ∧ k⁻¹*f k ∈ radical R := by
  let U := {N : Spectrum R | u⁻¹*f u ∈ N.ker}
  obtain ⟨k,p,q⟩ := Spectrum.patch hc (Spectrum.cylinder (u⁻¹*f u)) u 1
  refine ⟨k,p M fix,Subgroup.mem_iInf.mpr ?_⟩
  intro N
  by_cases a : N.val ∈ U
  · exact transfer f compatible _ (p N.val a) a
  · exact transfer f compatible _ (q N.val a) (by simp [one])

include compatible hc in
/-- When all the simple quotients have a nontrivial fixed point, one
representative fixed modulo the radical normally generates the group. -/
theorem fixed_generator
    (hit : ∀ M : Spectrum R, ∃ u : R, u ∉ M.ker ∧ u⁻¹*f u ∈ M.ker) :
    ∃ k : R, normalClosure ({k} : Set R) = ⊤ ∧ k⁻¹*f k ∈ radical R := by
  let U (u : R) := {M : Spectrum R | u ∈ M.ker}ᶜ ∩ {M | u⁻¹*f u ∈ M.ker}
  obtain ⟨k,p⟩ := Spectrum.glue hc U (fun u =>
    (Spectrum.cylinder u).compl.inter (Spectrum.cylinder _)) hit
  refine ⟨k,?_,Subgroup.mem_iInf.mpr ?_⟩
  · by_contra fail
    obtain ⟨P,hP,h⟩ := JI.maximal_extension _ inferInstance fail
    let M : Spectrum R := ⟨P,hP⟩
    obtain ⟨a,ha,e⟩ := p M
    have mem : k ∈ M.ker := h (subset_normalClosure (Set.mem_singleton _))
    exact ha.1 (by simpa using M.ker.mul_mem mem (M.ker.inv_mem e))
  · intro N
    obtain ⟨a,ha,e⟩ := p N.val
    exact transfer f compatible _ e ha.2

include compatible hc in
theorem fixed_free (one : f 1 = 1) (fp : ∀ u, f u = u → u = 1) (sep : radical R = ⊥)
    (M : Spectrum R) (u : R) (eq : u⁻¹*f u ∈ M.ker) : u ∈ M.ker := by
  obtain ⟨k,p,h⟩ := patch_fixed f compatible hc one M u eq
  rw [sep,mem_bot,inv_mul_eq_one] at h
  rw [fp _ h.symm,mul_one] at p
  exact M.ker.inv_mem_iff.mp p

end Burnside5.Burnside.Fibers
