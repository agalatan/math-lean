-- Combined.lean
import Palindrome
import Linear

namespace Combined
open Burnside Subgroup
variable {G : Type*} [Group G]

def delta (x y : G) := Palindrome.L x y * Palindrome.L y x
def phi (x y : G) := Engel.seq (PalindromeStep.pal y x) x 3
def theta (x y : G) := delta x y * (phi x y * (phi y x)⁻¹)⁻¹

theorem inverse_pair (h : Five G) (a b : G) (k : b*a = (a*b)⁻¹) : a*b = 1 := by
  let z := a*b
  have E : a⁻¹*z*a=z⁻¹ := by unfold z; rw [←k]; group
  have E2 : (a^2)⁻¹*z*a^2=z := by
    calc
      _ = a⁻¹*(a⁻¹*z*a)*a := by rw [pow_two];group
      _ = z := by rw [E,show a⁻¹*z⁻¹*a=(a⁻¹*z*a)⁻¹ by group,E,inv_inv]
  have E4 : (a^4)⁻¹*z*a^4=z := by
    calc
      _ = (a^2)⁻¹*((a^2)⁻¹*z*a^2)*a^2 := by group
      _ = z := by rw [E2,E2]
  have i : z = z⁻¹ := by
    calc
      z = (a^5)⁻¹*z*a^5 := by rw [h];simp
      _ = a⁻¹*((a^4)⁻¹*z*a^4)*a := by group
      _ = z⁻¹ := by rw [E4,E]
  have z2 : z^2=1 := by rw [pow_two,mul_eq_one_iff_eq_inv];exact i
  exact (PalindromeStep.square h z).symm.trans (by rw [z2,one_pow])

theorem both (h : Five G) (x y : G) (a : theta x y = 1) (b : theta y x = 1) :
    delta x y = 1 := by
  rw [theta,mul_inv_eq_one] at a b
  apply inverse_pair h
  change delta y x = (delta x y)⁻¹
  rw [a,b,mul_inv_rev,inv_inv]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem rotation (x y : G) :
    delta x y = x * FortyTwo.r (y⁻¹*x) (cj (y⁻¹*x) x) * x⁻¹ := by
  unfold delta Palindrome.L FortyTwo.r cj
  group

theorem finite_delta (h : Five G) (x y : G) (a : delta x y = 1) :
    Finite (closure ({x,y} : Set G)) := by
  let u := y⁻¹*x
  let v := cj u x
  rw [rotation,mul_inv_eq_one,mul_eq_left] at a
  have A : Reversal.Rev u (u⁻¹*v) := (FortyTwo.to_rev u _).mp (by rw [mul_inv_cancel_left];exact a)
  have gen : closure ({x,y} : Set G) = closure ({u,x} : Set G) := by
    apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
    · have hx : x ∈ closure ({u,x} : Set G) := subset_closure (by simp)
      have hu : u ∈ closure ({u,x} : Set G) := subset_closure (by simp)
      exact ⟨hx,by simpa [u] using mul_mem hx (inv_mem hu)⟩
    · exact ⟨mul_mem (inv_mem (subset_closure (by simp))) (subset_closure (by simp)),
        subset_closure (by simp)⟩
  rw [gen,← Single.adjacent h]
  let S := closure ({u,v} : Set G)
  let p : S := ⟨u,subset_closure (Set.mem_insert _ _)⟩
  let q : S := ⟨v,subset_closure (by simp)⟩
  have generators : closure ({p,q} : Set S) = ⊤ := by
    apply (Subgroup.map_injective S.subtype_injective)
    rw [MonoidHom.map_closure, Set.image_insert_eq,Set.image_singleton,Subgroup.map_top,
      Subgroup.range_subtype]
    rfl
  apply Axis.finite (fun g : S => Subtype.ext (h g.val)) generators (i := true)
  have ea : Reversal.Rev p (p⁻¹*q) := by unfold Reversal.Rev; exact Subtype.ext A
  simpa only [mul_inv_cancel_left] using (Reversal.axis p (p⁻¹*q)).mpr ea

theorem finite (h : Five G) (x y : G) (a : theta x y = 1) (b : theta y x = 1) :
    Finite (closure ({x,y} : Set G)) :=
  finite_delta h x y (both h x y a b)

#print axioms both
#print axioms finite
end Combined
