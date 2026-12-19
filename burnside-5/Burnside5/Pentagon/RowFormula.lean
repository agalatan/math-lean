-- burnside-5/Burnside5/Pentagon/RowFormula.lean
import Burnside5.Pentagon.InnerPeriod

namespace Burnside5

/-! The fourth iterate on a commuting orbit of the second letter. -/
namespace Pentagon.Period
open Burnside Subgroup
set_option maxHeartbeats 1500000

def double {G : Type} [Group G] (a b : G) := b * cj b a

private theorem row_aux {G M : Type} [Group G] [CommGroup M] (h : Five G)
    (a : G) (f : M →* G) (B C D E F : M)
    (r0 : cj (f B) a = f C) (r1 : cj (f C) a = f D) (r2 : cj (f D) a = f E)
    (r3 : cj (f E) a = f F) (r4 : cj (f F) a = f B) :
    T^[4] (a,f B) = (a * cj (double a (double a (f B))) (a^2),f B) := by
  let W (i j k l r : ℕ) := f (B^i * C^j * D^k * E^l * F^r)
  have reduce (g : G) (i : ℕ) : g^(i%5) = g^i := by
    calc
      _ = g^(i%5+5*(i/5)) := by rw [pow_add,pow_mul,h,one_pow,mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  have add (i j k l r u v w x y : ℕ) :
      W i j k l r * W u v w x y = W (i+u) (j+v) (k+w) (l+x) (r+y) := by
    unfold W
    rw [← map_mul]
    apply congrArg f
    simp only [pow_add]
    ac_rfl
  have rot (i j k l r : ℕ) : cj (W i j k l r) a = W r i j k l := by
    let A := (MulAut.conj a⁻¹).toMonoidHom.comp f
    have H (z : M) : A z = cj (f z) a := by simp [A,cj]
    calc
      _ = A (B^i * C^j * D^k * E^l * F^r) := (H _).symm
      _ = f (C^i * D^j * E^k * F^l * B^r) := by
        simp only [map_mul A,map_pow A,H,r0,r1,r2,r3,r4,map_mul f,map_pow f]
      _ = _ := by unfold W; rw [mul_comm _ (B^r)]; simp only [mul_assoc]
  have rot' (z : G) (n : ℕ) : cj z (a^(n+1)) = cj (cj z (a^n)) a := by
    unfold cj
    rw [pow_succ]
    group
  let R (m i j k l r : ℕ) := (a^m * W i j k l r,(f B)^m)
  have step (m i j k l r u v w x y : ℕ)
      (sh : cj (W (i+m) j k l r) (a^m) = W u v w x y) :
      T (R m i j k l r) =
      R ((m*2)%5) ((u+(i+m))%5) ((v+j)%5) ((w+k)%5) ((x+l)%5) ((y+r)%5) := by
    have p : W i j k l r * (f B)^m = W (i+m) j k l r := by
      simpa only [W,pow_zero,mul_one,map_pow,add_zero] using add i j k l r m 0 0 0 0
    have q : R ((m*2)%5) ((u+(i+m))%5) ((v+j)%5) ((w+k)%5) ((x+l)%5) ((y+r)%5) =
        R (m*2) (u+(i+m)) (v+j) (w+k) (x+l) (y+r) := by
      simp only [R,W,map_mul,map_pow,reduce]
    rw [q]
    apply Prod.ext
    · change (a^m * W i j k l r * (f B)^m)^2 = a^(m*2) * _
      rw [mul_assoc,p,← add,← sh,pow_mul]
      unfold cj
      simp only [pow_two]
      group
    · exact (pow_mul _ _ _).symm
  have s0 : (a,f B) = R 1 0 0 0 0 0 := by simp [R,W]
  have s1 : T (R 1 0 0 0 0 0) = R 2 1 1 0 0 0 := by
    exact step 1 0 0 0 0 0 0 1 0 0 0 (by rw [pow_one,rot])
  have s2 : T (R 2 1 1 0 0 0) = R 4 3 1 3 1 0 := by
    exact step 2 1 1 0 0 0 0 0 3 1 0 (by rw [rot' _ 1,pow_one,rot,rot])
  have s3 : T (R 4 3 1 3 1 0) = R 3 3 4 4 1 2 := by
    exact step 4 3 1 3 1 0 1 3 1 0 7 (by
      rw [rot' _ 3,rot' _ 2,rot' _ 1,pow_one,rot,rot,rot,rot])
  have s4 : T (R 3 3 4 4 1 2) = R 1 0 0 1 2 1 := by
    exact step 3 3 4 4 1 2 4 1 2 6 4 (by
      rw [rot' _ 2,rot' _ 1,pow_one,rot,rot,rot])
  have base : f B = W 1 0 0 0 0 := by simp [W]
  have dbl : double a (double a (f B)) = W 1 2 1 0 0 := by
    rw [double,double,base,rot,add,rot,add]
  change T (T (T (T (a,f B)))) = _
  rw [s0,s1,s2,s3,s4,dbl,rot' _ 1,pow_one,rot,rot]
  simp only [R,pow_one]

theorem row_formula {G : Type} [Group G] (h : Five G) (a b : G)
    (adj : Commute b (cj b a)) :
    T^[4] (a,b) = (a * cj (double a (double a b)) (a^2),b) := by
  let M := Normalizer.N a b
  have ab : IsMulCommutative M := Fibonacci.commuting_row h adj
  let : CommGroup M := Group.commGroupOfCenterEqTop (center_eq_top_iff.mpr ab)
  let B : M := ⟨b,subset_closure (by simp)⟩
  let C : M := ⟨Normalizer.b a b,subset_closure (by simp)⟩
  let D : M := ⟨Normalizer.c a b,subset_closure (by simp)⟩
  let E : M := ⟨Normalizer.f a b,subset_closure (by simp)⟩
  let F : M := ⟨Normalizer.e a b,subset_closure (by simp)⟩
  apply row_aux h a M.subtype B C D E F
  · rfl
  · change cj (cj b a) a = cj b (a^2)
    unfold cj; rw [pow_two]; group
  · change cj (cj b (a^2)) a = cj b (a^3)
    unfold cj; group
  · change cj (cj b (a^3)) a = cj b (a^4)
    unfold cj; group
  · change cj (cj b (a^4)) a = b
    calc
      _ = cj b (a^5) := by unfold cj; group
      _ = _ := by rw [h]; simp [cj]

end Pentagon.Period

end Burnside5
