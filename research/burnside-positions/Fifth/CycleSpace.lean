-- codex-2f29. Binary cycle equations for two generators.
import Burnside5.Core.EngelCriterion
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
namespace Burnside5.Burnside.Cycles
open Free Subgroup
noncomputable section
abbrev Bit := ZMod 2
abbrev R (G : Type) [Group G] := MonoidAlgebra Bit G
variable {G : Type} [Group G]
def e : G →* R G := MonoidAlgebra.of Bit G
def stab (z : R G) : Subgroup G where
  carrier := {g | z * e g = z}
  one_mem' := by change z * e 1 = z; rw [map_one,mul_one]
  mul_mem' := by
    intro g h hg hh
    change z * e g = z at hg
    change z * e (g*h) = z
    rw [map_mul,← mul_assoc,hg]
    exact hh
  inv_mem' := by
    intro g hg
    change z * e g = z at hg
    change z * e g⁻¹ = z
    calc
      _ = z * e g * e g⁻¹ := by rw [hg]
      _ = z := by rw [mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]


def fixed (a : G) : Submodule Bit (R G) where
  carrier := {z | z * e a = z}
  zero_mem' := zero_mul _
  add_mem' := by
    intro x y hx hy
    exact (add_mul x y (e a)).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := by
    intro c x hx
    exact (smul_mul_assoc c x (e a)).trans (congrArg (c • ·) hx)

/-- Any nonzero common vector is supported on the whole group. -/
theorem full_support {a b : G} (gen : closure ({a,b} : Set G) = ⊤)
    {z : R G} (ha : z ∈ fixed a) (hb : z ∈ fixed b) (nz : z ≠ 0) :
    ∀ g, g ∈ z.coeff.support := by
  have sub : closure ({a,b} : Set G) ≤ stab z :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨ha,hb⟩)
  rw [gen] at sub
  have v : ∃ t, z.coeff t ≠ 0 := by
    by_contra! h
    apply nz
    apply MonoidAlgebra.coeff_injective
    ext t
    exact h t
  obtain ⟨t,ht⟩ := v
  intro g
  have eq : z * e (g⁻¹*t) = z := sub (mem_top _)
  have u := congrArg (fun w : R G => w.coeff t) eq
  simp only [e,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_mul_single_apply,mul_one,
    mul_inv_rev,inv_inv,mul_inv_cancel_left] at u
  rw [Finsupp.mem_support_iff,u]
  exact ht

theorem separate {a b : G} (gen : closure ({a,b} : Set G) = ⊤)
    (inf : ¬ Finite G) (l r : R G →ₗ[Bit] Bit) :
    ∃ φ : R G →ₗ[Bit] Bit, (∀ z ∈ fixed a, φ z = l z) ∧ (∀ z ∈ fixed b, φ z = r z) := by
  let L := (fixed a).subtype.coprod (fixed b).subtype
  have inj : L.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨u,v⟩ eq
    change u.val + v.val = 0 at eq
    have hu : u.val = 0 := by
      by_contra ne
      have h : u.val ∈ fixed b := by rw [eq_neg_of_add_eq_zero_left eq]; exact (fixed b).neg_mem v.property
      have f := full_support gen u.property h ne
      exact inf (Finite.of_injective (fun t => (⟨t,f t⟩ : ↥u.val.coeff.support))
        (fun _ _ h => congrArg Subtype.val h))
    rw [hu,zero_add] at eq
    exact Prod.ext (Subtype.ext hu) (Subtype.ext eq)
  obtain ⟨k,hk⟩ := LinearMap.exists_leftInverse_of_injective (K := Bit) L inj
  let T := (l.comp (fixed a).subtype).coprod (r.comp (fixed b).subtype)
  refine ⟨T.comp k,?_,?_⟩
  · intro z hz
    have p : k (z+0) = (⟨z,hz⟩,0) :=
      DFunLike.congr_fun hk ((⟨z,hz⟩ : fixed a),0)
    rw [add_zero] at p
    simp [p,T]
  · intro z hz
    have p : k (0+z) = (0,⟨z,hz⟩) :=
      DFunLike.congr_fun hk (0,(⟨z,hz⟩ : fixed b))
    rw [zero_add] at p
    simp [p,T]

def eval (f : G → Bit) : R G →ₗ[Bit] Bit :=
  (Finsupp.linearCombination Bit f).comp (MonoidAlgebra.coeffLinearEquiv Bit).toLinearMap

theorem eval_basis (f : G → Bit) (g : G) : eval f (e g) = f g := by
  change Finsupp.linearCombination Bit f (Finsupp.single g 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

def cycle (a : G) (f : G → Bit) (g : G) : Bit :=
  f g + f (g*a) + f (g*a^2) + f (g*a^3) + f (g*a^4)

def row (a g : G) : R G :=
  e g + e (g*a) + e (g*a^2) + e (g*a^3) + e (g*a^4)

theorem row_mem (law : Five G) (a g : G) : row a g ∈ fixed a := by
  change row a g * e a = row a g
  simp only [row,add_mul,← map_mul,mul_assoc,← pow_succ,← sq,law a,mul_one]
  abel

theorem simultaneous {a b : G} (law : Five G) (gen : closure ({a,b} : Set G) = ⊤)
    (inf : ¬ Finite G) (l r : G → Bit) :
    ∃ f, cycle a f = cycle a l ∧ cycle b f = cycle b r := by
  obtain ⟨φ,h,k⟩ := separate gen inf (eval l) (eval r)
  refine ⟨fun g => φ (e g),funext fun g => ?_,funext fun g => ?_⟩
  · simpa only [row,cycle,map_add,eval_basis] using h _ (row_mem law a g)
  · simpa only [row,cycle,map_add,eval_basis] using k _ (row_mem law b g)

end
#print axioms full_support
#print axioms separate
#print axioms eval_basis
#print axioms row_mem
#print axioms simultaneous
end Burnside5.Burnside.Cycles
