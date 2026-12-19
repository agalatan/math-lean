-- Burnside5/Pentagon/Index.lean
import Burnside5.Pentagon.Heisenberg
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.SetTheory.Cardinal.Finite

namespace Burnside5

namespace Pentagon.Plane
open Subgroup
variable {G L H : Type*} [Group G] [Group L] [Group H] {π : G →* L} {a b s : G}

def NormalForm (x y g : H) := ∃ i j k : ℕ, g = (Z x y)⁻¹ ^ k * x^i * y^j

theorem nf_one (x y : H) : NormalForm x y 1 := ⟨0,0,0,by simp⟩

theorem move_y {x y : H} (hx : Commute (Z x y) x) (i : ℕ) :
    y * x^i = (Z x y)⁻¹ ^ i * x^i * y := by
  have t : MulAut.conj y x = (Z x y)⁻¹ * x := by rw [MulAut.conj_apply,Z]; group
  have w := congrArg (fun g => g ^ i) t
  change (MulAut.conj y x)^i = ((Z x y)⁻¹ * x)^i at w
  rw [← map_pow,MulAut.conj_apply,hx.inv_left.mul_pow,mul_inv_eq_iff_eq_mul] at w
  exact w

theorem center_five {x y : H} (hx : Commute (Z x y) x) (tx : x ^ 5 = 1) :
    (Z x y)⁻¹ ^ 5 = 1 := by
  have u := move_y hx 5
  rw [tx,mul_one,mul_one] at u
  exact mul_right_cancel (u.symm.trans (one_mul y).symm)

theorem nf_x {x y g : H} (hx : Commute (Z x y) x) (hg : NormalForm x y g) :
    NormalForm x y (x*g) := by
  obtain ⟨i,j,k,rfl⟩ := hg
  refine ⟨i+1,j,k,?_⟩
  rw [pow_succ',← mul_assoc,← mul_assoc,(hx.inv_left.pow_left k).symm.eq,mul_assoc]
  simp only [mul_assoc]

theorem nf_y {x y g : H} (hx : Commute (Z x y) x) (hy : Commute (Z x y) y)
    (hg : NormalForm x y g) : NormalForm x y (y*g) := by
  obtain ⟨i,j,k,rfl⟩ := hg
  refine ⟨i,j+1,k+i,?_⟩
  rw [← mul_assoc,← mul_assoc,(hy.inv_left.pow_left k).symm.eq,mul_assoc _ y (x^i),move_y hx,pow_add,pow_succ']
  simp only [mul_assoc]

theorem quotient_nf (h : Cover π a b s) (f : U a s →* H)
    (hf : (K a s).subgroupOf (U a s) ≤ f.ker) (w : U a s) :
    NormalForm (f (P a s)) (f (T a s)) (f w) := by
  obtain ⟨hx,hy⟩ := class_two h f hf
  have tD : f (D a s) = 1 := hf (show u a s 2 ∈ K a s from subset_closure (by simp))
  have tR : f (R a s) = 1 := hf (show u a s 4 ∈ K a s from subset_closure (by simp))
  have tQ : f (P a s * (Q a s)⁻¹) = 1 := hf (show u a s 0 * (u a s 1)⁻¹ ∈ K a s
    from subset_closure (by simp))
  rw [map_mul,map_inv,mul_inv_eq_one] at tQ
  let X : Set G := {u a s 0,u a s 1,u a s 2,u a s 3,u a s 4}
  let N := NormalForm (f (P a s)) (f (T a s))
  have d : ∀ x : G, ∀ hx' : x ∈ X, ∀ g, N g → N (f ⟨x,subset_closure hx'⟩ * g) := by
    intro x h' g hg
    simp only [X,Set.mem_insert_iff,Set.mem_singleton_iff] at h'
    rcases h' with rfl|rfl|rfl|rfl|rfl
    · exact nf_x hx hg
    · change N (f (Q a s) * g)
      rw [← tQ]; exact nf_x hx hg
    · change N (f (D a s) * g)
      rwa [tD,one_mul]
    · exact nf_y hx hy hg
    · change N (f (R a s) * g)
      rwa [tR,one_mul]
  have z : ∀ x ∈ X, x^5 = 1 := by
    intro x h'
    simp only [X,Set.mem_insert_iff,Set.mem_singleton_iff] at h'
    rcases h' with rfl|rfl|rfl|rfl|rfl <;> exact u_torsion h.toShear _
  refine closure_induction_left (s := X) (p := fun g hg => N (f ⟨g,hg⟩)) ?_ ?_ ?_ w.property
  · change N (f 1)
    rw [map_one]; exact nf_one _ _
  · intro x h' g hg ih
    change N (f ((⟨x,subset_closure h'⟩ : U a s) * ⟨g,hg⟩))
    rw [map_mul]
    exact d x h' _ ih
  · intro x h' g hg ih
    let r : U a s := ⟨x,subset_closure h'⟩
    have e : r^5 = 1 := Subtype.ext (z x h')
    have t : r⁻¹ = r^4 := by
      rw [show (5:ℕ)=4+1 by rfl,pow_succ] at e
      exact (eq_inv_of_mul_eq_one_left e).symm
    change N (f (r⁻¹ * ⟨g,hg⟩))
    rw [t,map_mul,map_pow]
    simp only [pow_succ,pow_zero,one_mul,mul_assoc]
    exact d x h' _ (d x h' _ (d x h' _ (d x h' _ ih)))

theorem card_bound (h : Cover π a b s) (f : U a s →* H)
    (hf : (K a s).subgroupOf (U a s) ≤ f.ker) (hs : Function.Surjective f) :
    Finite H ∧ Nat.card H ≤ 125 := by
  let x := f (P a s)
  let y := f (T a s)
  have tx : x^5 = 1 := by
    have e : P a s ^ 5 = 1 := Subtype.ext (u_torsion h.toShear 0)
    rw [show x = f (P a s) by rfl,← map_pow,e,map_one]
  have ty : y^5 = 1 := by
    have e : T a s ^ 5 = 1 := Subtype.ext (u_torsion h.toShear 3)
    rw [show y = f (T a s) by rfl,← map_pow,e,map_one]
  have tz := center_five (class_two h f hf).1 tx
  have red : ∀ v : H, v^5 = 1 → ∀ i : ℕ, v^(i%5) = v^i := by
    intro v hv i
    calc _ = v ^ (i % 5 + 5 * (i / 5)) := by rw [pow_add,pow_mul,hv,one_pow,mul_one]
         _ = _ := by rw [Nat.mod_add_div]
  let g : Fin 5 × Fin 5 × Fin 5 → H :=
    fun m => (Z x y)⁻¹ ^ m.2.2.val * x^m.1.val * y^m.2.1.val
  have t : Function.Surjective g := by
    intro v
    obtain ⟨w,rfl⟩ := hs v
    obtain ⟨i,j,k,eq⟩ := quotient_nf h f hf w
    refine ⟨(⟨i%5,by omega⟩,⟨j%5,by omega⟩,⟨k%5,by omega⟩),?_⟩
    change (Z x y)⁻¹ ^ (k%5) * x^(i%5) * y^(j%5) = _
    rw [red _ tx,red _ ty,red _ tz]
    exact eq.symm
  refine ⟨Finite.of_surjective _ t,(Nat.card_le_card_of_surjective g t).trans ?_⟩
  simp

theorem index_bound (h : Cover π a b s) :
    letI := K_normal h
    let V := (U a s) ⧸ (K a s).subgroupOf (U a s)
    Finite V ∧ Nat.card V ≤ 125 := by
  let := K_normal h
  exact card_bound h (QuotientGroup.mk' _) (by rw [QuotientGroup.ker_mk']) (QuotientGroup.mk'_surjective _)

end Pentagon.Plane

end Burnside5
