-- codex-2f29, from two nonzero actions on one simple module to an inverse obstruction
import Compression
import Mathlib.RingTheory.SimpleModule.Basic

namespace Paired
variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

theorem fixed_bad {u : M} {z : R} (ne : u ≠ 0) (fix : z • u = u) : ¬ Left (1-z) := by
  rintro ⟨p,hp⟩
  apply ne
  calc
    u = (p*(1-z)) • u := by rw [hp,one_smul]
    _ = 0 := by rw [mul_smul,sub_smul,one_smul,fix,sub_self,smul_zero]

variable [IsSimpleModule R M] {S : Set R} {X Y : R}

/-- The cover is the additive spanning property of group representatives times Y. -/
theorem detect (cover : ∀ a : R, a*Y ∈ AddSubmonoid.closure ((fun g ↦ g*Y) '' S))
    (D : AddSubmonoid M) {u v : M} (hy : Y • u ≠ 0) (hx : X • v ∉ D) :
    ∃ g ∈ S, X • (g • (Y • u)) ∉ D ∧ ∃ q : R, ¬ Left (1-q*X*g*Y) := by
  obtain ⟨a,ha⟩ := IsSimpleModule.toSpanSingleton_surjective R hy v
  change a • Y • u = v at ha
  have single : ∃ g ∈ S, X • (g • (Y • u)) ∉ D := by
    by_contra fail
    have kill (r : R) (h : r ∈ AddSubmonoid.closure ((fun g ↦ g*Y) '' S)) :
        X • (r • u) ∈ D := by
      induction h using AddSubmonoid.closure_induction with
      | zero => simp
      | mem t ht =>
        obtain ⟨g,hg,rfl⟩ := ht
        rw [mul_smul]
        exact of_not_not fun h ↦ fail ⟨g,hg,h⟩
      | add r s _ _ hr hs => rw [add_smul,smul_add]; exact D.add_mem hr hs
    have eq := kill _ (cover a)
    rw [mul_smul,ha] at eq
    exact hx eq
  obtain ⟨g,hg,ng⟩ := single
  have ne : X • (g • (Y • u)) ≠ 0 := fun h ↦ ng (h.symm ▸ D.zero_mem)
  obtain ⟨q,hq⟩ := IsSimpleModule.toSpanSingleton_surjective R ne u
  refine ⟨g,hg,ng,q,fixed_bad (u := u) (fun h ↦ hy (by rw [h,smul_zero])) ?_⟩
  simp only [mul_smul]
  exact hq

variable [StarRing R] [CharP R 5]

/-- The factor, group representative and plane are retained after symmetrization.
The detected vector can be required to avoid any specified proper additive
subspace of the image of X. -/
theorem module_test (D : AddSubmonoid M)
    (cover : ∀ a : R, a*Y ∈ AddSubmonoid.closure ((fun g ↦ g*Y) '' S))
    (trace : R → R) (sand : ∀ a : R, Y*a*Y = trace a*Y)
    (hx : star X = X) (hy : star Y = Y) {u v : M} (ny : Y • u ≠ 0) (nx : X • v ∉ D) :
    ∃ g ∈ S, X • (g • (Y • u)) ∉ D ∧
      ∃ c : R, ¬ Left (1-trace (c*X*g + star g*X*star c)) := by
  obtain ⟨g,hg,ng,q,bad⟩ := detect cover D ny nx
  obtain ⟨c,_,hb⟩ := linear_test hx hy q g bad
  exact ⟨g,hg,ng,c,plane (sand _) hb⟩

#print axioms detect
#print axioms module_test
end Paired
