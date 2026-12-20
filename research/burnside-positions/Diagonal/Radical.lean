-- codex-2f29. The binary form detects every class except the two gauges.
import Area

namespace Burnside5.Burnside.Cycles
noncomputable section
variable {G : Type} [Group G]

def faces (a b : G) : R G →ₗ[Bit] R G :=
  (Finsupp.linearCombination Bit (fun g => row (a*b) g + row (a*b) (g*a⁻¹))).comp
    (MonoidAlgebra.coeffLinearEquiv Bit).toLinearMap

theorem faceBasis (a b g : G) :
    faces a b (e g) = row (a*b) g + row (a*b) (g*a⁻¹) := by
  change Finsupp.linearCombination Bit (fun k : G => row (a*b) k + row (a*b) (k*a⁻¹))
    (Finsupp.single g 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

theorem faceShift (law : Five G) (z g : G) : row z (g*z) = row z g := by
  have eq : row z g * e z = row z g := row_mem law z g
  rw [← eq]
  simp only [row, add_mul, ← map_mul, mul_assoc, ← pow_succ, ← sq, ← pow_succ', law z, mul_one]

theorem factorMask (T : R G →ₗ[Bit] R G) (f : R G →ₗ[Bit] Bit)
    (h : ∀ x, T x = 0 → f x = 0) : ∃ l : R G →ₗ[Bit] Bit, ∀ x, l (T x) = f x := by
  have sub : T.ker ≤ f.ker := fun x hx => h x hx
  let k := (T.ker.liftQ f sub).comp T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨l,hl⟩ := LinearMap.exists_extend k
  refine ⟨l,fun x => ?_⟩
  have e := DFunLike.congr_fun hl (T.quotKerEquivRange (Submodule.Quotient.mk x))
  simpa only [k,LinearMap.comp_apply,Submodule.subtype_apply,
    LinearMap.quotKerEquivRange_apply_mk,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
    Submodule.liftQ_apply] using e

def areaRow (a : G) (u h : G → Bit) : R G →ₗ[Bit] Bit :=
  eval (fun g => (u g+h g) + (u (g*a⁻¹)+h (g*a⁻¹)))

private theorem splitBits (u v h k i j l : Bit)
    (e : i+j = (v+k)+(u+h)) (f : h+l = u+v) :
    v+k+i = u+h+j ∧ k+i = l+j := by
  revert u v h k i j l
  decide

theorem areaRadical (law : Five G) (a b : G) (u h : G → Bit)
    (prim : ∀ g, h g + h (g*(a*b)) = u g + u (g*a))
    (rad : ∀ v, faces a b v = 0 → areaRow a u h v = 0) :
    ∃ r s : G → Bit, (∀ g, r (g*a) = r g) ∧ (∀ g, s (g*b) = s g) ∧
      ∀ g, u g = r g + s g := by
  obtain ⟨l,hl⟩ := factorMask _ _ rad
  let d := fun g => l (row (a*b) g)
  let r := fun g => u g+h g+d g
  let s := fun g => h g+d g
  have step (g : G) : r (g*a) = r g ∧ s (g*a) = s (g*(a*b)) := by
    have eq := hl (e (g*a))
    rw [faceBasis,map_add,areaRow,eval_basis,mul_inv_cancel_right] at eq
    have t := splitBits _ _ _ _ _ _ _ eq (prim g)
    simpa only [r,s,d,faceShift law] using t
  refine ⟨r,s,fun g => (step g).1,fun g => ?_,fun g => ?_⟩
  · have hg := (step (g*a⁻¹)).2
    rw [inv_mul_cancel_right,← mul_assoc,inv_mul_cancel_right] at hg
    exact hg.symm
  · have cancel : ∀ x y z : Bit, x = x+y+z+(y+z) := by decide
    exact cancel _ _ _

end
#print axioms faceBasis
#print axioms faceShift
#print axioms factorMask
#print axioms areaRadical
end Burnside5.Burnside.Cycles
