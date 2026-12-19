-- codex-2f29. Two projective directions cannot suffice.
import Model
namespace Burnside5.Burnside.Cover
open InnerMatches

def shear (k : K) : F →* F := FreeGroup.lift fun b => cond b (x^k.val*y) x

theorem same (k : K) (j : ℕ) : shear k (third x y j) = third x y j := by
  rw [map_third]
  have hx : shear k x = x := FreeGroup.lift_apply_of
  have hy : shear k y = x^k.val*y := FreeGroup.lift_apply_of
  have e : cj x (x^k.val*y) = cj x y := by unfold cj; group
  simp only [hx,hy,third,mark,e]

theorem shear_sum (k : K) (w : F) :
    ex (shear k w) = ex w + k*ey w ∧ ey (shear k w) = ey w := by
  induction w using FreeGroup.induction_on with
  | one => simp [ex,ey]
  | of b =>
    cases b <;> simp [shear,x,y,ex,ey,char,map_pow,FreeGroup.lift_apply_of]
  | inv_of b ih =>
    simp only [map_inv]
    have a (v : F) : ex v⁻¹ = -ex v := by rw [ex,map_inv]; rfl
    have d (v : F) : ey v⁻¹ = -ey v := by rw [ey,map_inv]; rfl
    rw [a,d,a,d,ih.1,ih.2]
    exact ⟨by ring,rfl⟩
  | mul u v ih ik =>
    have e (a b : F) : ex (a*b) = ex a + ex b := by rw [ex,map_mul]; rfl
    have d (a b : F) : ey (a*b) = ey a + ey b := by rw [ey,map_mul]; rfl
    rw [map_mul,e,d,e,d,ih.1,ih.2,ik.1,ik.2]
    exact ⟨by ring,rfl⟩

def narrow (k l : K) (w : F) : Prop :=
  ex w + k*ey w = 0 ∨ ey w = l*(ex w + k*ey w)

def fifths (L : List F) := (L.map (fun w => w^5)).prod

theorem restricted (k l : K) (L : List F) (h : ∀ w ∈ L, narrow k l w) :
    Flat l (model l (shear k (fifths L))) := by
  induction L with
  | nil => simpa [fifths] using flat_one l
  | cons w t ih =>
    have s := shear_sum k w
    have d := data l (shear k w)
    have f : Flat l ((model l (shear k w))^5) := by
      rcases h w (List.mem_cons_self ..) with p|p
      · rw [zero_shift _ (d.1.trans (s.1.trans p))]
        exact flat_one l
      · apply flat_power l _ d.2.2.2
        · rw [d.2.1,s.1,s.2,p.symm,sub_self]
        · rw [d.2.2.1,s.1,s.2,p.symm,sub_self,mul_zero]
    have g := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simpa only [fifths,List.map_cons,List.prod_cons,map_mul,map_pow] using f.mul g

/-- All pairs of directions are covered by this parametrization. The first
line has equation x+k y=0. The second has equation y=l(x+k y). -/
theorem two_lines (k l : K) (j : Fin 2) (L : List F) (h : ∀ w ∈ L, narrow k l w) :
    third x y j.val ≠ fifths L := by
  intro eq
  have f := restricted k l L h
  have hx : model l x = X l := FreeGroup.lift_apply_of
  have hy : model l y = Y l := FreeGroup.lift_apply_of
  rw [← eq,same,map_third,hx,hy] at f
  exact bad l j f

#print axioms same
#print axioms shear_sum
#print axioms restricted
#print axioms two_lines
end Burnside5.Burnside.Cover
