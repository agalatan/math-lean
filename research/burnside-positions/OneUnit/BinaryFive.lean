-- codex-2f29. A two-term fifth power detects commutation in arbitrary groups of exponent five.
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.NoncommRing
import Mathlib.GroupTheory.OrderOfElement

namespace BinaryFive
noncomputable section
open scoped Classical
variable {G : Type*} [Group G]
abbrev R (G : Type*) [Group G] := MonoidAlgebra (ZMod 5) G
def e : G →* R G := MonoidAlgebra.of _ _
def pairs (u v : G) : Finset G := {u*u,u*v,v*u,v*v}

private theorem bits (a b c d : ZMod 5)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hd : d = 0 ∨ d = 1) (s : a+b+c+d = -1) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;>
    revert s <;> decide

variable (five : ∀ a : G, a ^ 5 = 1) (u v : G)
include five

private theorem coeff_sq (nc : ¬ Commute u v) (g : G) :
    ((e u + e v)^2).coeff g = if g ∈ pairs u v then 1 else 0 := by
  have n : u ≠ v := by rintro rfl; exact nc (Commute.refl _)
  have d : u*u ≠ v*v := by
    intro h
    have root (a : G) : (a*a)^3 = a := by
      rw [← sq,← pow_mul,show (2:ℕ)*3 = 5+1 by decide,pow_add,five,one_mul,pow_one]
    exact n ((root u).symm.trans (by rw [h,root]))
  have q : u*v ≠ v*u := nc
  rw [sq,add_mul,mul_add,mul_add,← map_mul,← map_mul,← map_mul,← map_mul]
  simp only [MonoidAlgebra.coeff_add,Finsupp.add_apply,e,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply,
    pairs,Finset.mem_insert,Finset.mem_singleton]
  by_cases a : u*u = g
  · subst g; simp [n,Ne.symm n,Ne.symm d]
  by_cases b : u*v = g
  · subst g; simp [n,Ne.symm n,Ne.symm q]
  by_cases c : v*u = g
  · subst g; simp [n,Ne.symm n,q]
  simp only [a,b,c,ite_false,Ne.symm a,Ne.symm b,Ne.symm c,false_or,zero_add]
  rw [show v*v = g ↔ g = v*v from eq_comm]

private theorem uniform (nc : ¬ Commute u v) (x : G)
    (h : ((e u + e v)^4).coeff x = -1) (a : G) (ha : a ∈ pairs u v) :
    a⁻¹*x ∈ pairs u v ∧ x*a⁻¹ ∈ pairs u v := by
  let s := (e u + e v)^2
  have sqe : s = e (u*u) + e (u*v) + (e (v*u) + e (v*v)) := by
    unfold s; rw [sq,add_mul,mul_add,mul_add]; simp only [map_mul]
  have z : (s*s).coeff x = -1 := by unfold s; rw [← pow_add];exact h
  have ok (g) : s.coeff g = 0 ∨ s.coeff g = 1 := by
    unfold s; rw [coeff_sq five u v nc];split <;> simp
  have use (g) (hg : s.coeff g = 1) : g ∈ pairs u v := by
    by_contra hn
    unfold s at hg
    simp only [coeff_sq five u v nc,hn,ite_false] at hg
    exact (by decide : (0:ZMod 5) ≠ 1) hg
  have aux (F : G → G)
      (hs : s.coeff (F (u*u)) + s.coeff (F (u*v)) +
        (s.coeff (F (v*u)) + s.coeff (F (v*v))) = -1) : F a ∈ pairs u v := by
    rw [← add_assoc] at hs
    obtain ⟨h1,h2,h3,h4⟩ := bits _ _ _ _ (ok _) (ok _) (ok _) (ok _) hs
    simp only [pairs,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact use _ h1
    · exact use _ h2
    · exact use _ h3
    · exact use _ h4
  constructor
  · apply aux (fun g => g⁻¹*x)
    nth_rw 1 [sqe] at z
    simpa only [add_mul,e,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_add,
      Finsupp.add_apply,MonoidAlgebra.coeff_single_mul_apply,one_mul] using z
  · apply aux (fun g => x*g⁻¹)
    nth_rw 2 [sqe] at z
    simpa only [mul_add,e,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_add,
      Finsupp.add_apply,MonoidAlgebra.coeff_mul_single_apply,mul_one] using z

private theorem fourth (h : (e u + e v)^5 = 1+1) :
    let z := u⁻¹*v
    (e u + e v)^4 = (1-e z+e z^2-e z^3+e z^4)*e u⁻¹ := by
  intro z
  let a := e u + e v
  let b := (1-e z+e z^2-e z^3+e z^4)*e u⁻¹
  have inv : b*a = 1+1 := by
    have q : e u⁻¹*a = 1+e z := by
      unfold a z
      rw [mul_add,← map_mul,← map_mul,inv_mul_cancel,map_one]
    have big : (1-e z+e z^2-e z^3+e z^4)*(1+e z) = 1+e z^5 := by noncomm_ring
    unfold b
    rw [mul_assoc,q,big,← map_pow,five,map_one]
  have two : a^4+a^4 = b+b := by
    calc
      _ = (1+1)*a^4 := by rw [add_mul,one_mul]
      _ = b+b := by rw [← inv,mul_assoc,← pow_succ',show a^5=1+1 from h,mul_add,mul_one]
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro x
  have q := congrArg (fun r : R G => r.coeff x) two
  simp only [MonoidAlgebra.coeff_add,Finsupp.add_apply] at q
  exact (by decide : ∀ a b : ZMod 5, a+a=b+b → a=b) _ _ q

private theorem distinct (z : G) (nz : z ≠ 1) {i j : ℕ} (hi : i < 5) (hj : j < 5)
    (eq : z^i = z^j) : i = j := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ord := orderOf_eq_prime (five z) nz
  have le (k l : ℕ) (hl : l < 5) (e : z^k = z^l) : l ≤ k := by
    by_contra ng
    have ne : l-k ≠ 0 := by omega
    apply pow_ne_one_of_lt_orderOf ne (show l-k < orderOf z by omega)
    apply mul_right_cancel (b := z^k)
    rw [← pow_add,Nat.sub_add_cancel (by omega),one_mul,e]
  exact Nat.le_antisymm (le j i hi eq.symm) (le i j hj eq)

private theorem negative (h : (e u + e v)^5 = 1+1) (nz : u⁻¹*v ≠ 1)
    (j : ℕ) (hj : j = 1 ∨ j = 3) :
    ((e u + e v)^4).coeff ((u⁻¹*v)^j*u⁻¹) = -1 := by
  let z := u⁻¹*v
  have ne (i : ℕ) (hi : i < 5) (d : i ≠ j) : z^i ≠ z^j :=
    fun m => d (distinct five z nz hi (by omega) m)
  have ex : (e u + e v)^4 =
      (e (z^0)-e (z^1)+e (z^2)-e (z^3)+e (z^4))*e u⁻¹ := by
    rw [fourth five u v h]; simp only [map_pow,pow_zero,pow_one,map_one,z]
  change ((e u + e v)^4).coeff (z^j*u⁻¹) = -1
  rw [ex]
  simp only [e,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_mul_single_apply,
    mul_one,mul_inv_cancel_right,MonoidAlgebra.coeff_add,MonoidAlgebra.coeff_sub,
    Finsupp.add_apply,Finsupp.sub_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply]
  rcases hj with rfl|rfl <;>
    simp only [ne 0 (by decide) (by decide),ne 2 (by decide) (by decide),
      ne 4 (by decide) (by decide),ite_false,ite_true,zero_sub,add_zero]
  · simp only [ne 3 (by decide) (by decide),ite_false,sub_zero]
  · simp only [ne 1 (by decide) (by decide),ite_false,neg_zero,zero_sub]

theorem commute_of_fifth (h : (e u + e v)^5 = 1+1) : Commute u v := by
  by_contra nc
  let z := u⁻¹*v
  have nz : z ≠ 1 := by
    intro w
    have m : u = v := inv_mul_eq_one.mp w
    exact nc (m ▸ Commute.refl u)
  let a := z^1*u⁻¹
  let b := z^3*u⁻¹
  have ab : b ≠ a := fun e => (by decide : (3:ℕ) ≠ 1)
    (distinct five z nz (by decide) (by decide) (mul_right_cancel e))
  let r := b*a⁻¹
  have nr : r ≠ 1 := fun e => ab (mul_inv_eq_one.mp e)
  have invariant (x : G) (hx : x ∈ pairs u v) : r*x ∈ pairs u v := by
    have m : x⁻¹*a ∈ pairs u v :=
      (uniform five u v nc _ (negative five u v h nz 1 (.inl rfl)) x hx).1
    have l : b*(x⁻¹*a)⁻¹ ∈ pairs u v :=
      (uniform five u v nc _ (negative five u v h nz 3 (.inr rfl)) _ m).2
    simpa only [r,mul_inv_rev,inv_inv,mul_assoc] using l
  have orb (i : ℕ) : r^i * (u*u) ∈ pairs u v := by
    induction i with
    | zero => simp [pairs]
    | succ i ih => rw [pow_succ',mul_assoc];exact invariant _ ih
  let F : Fin 5 → ↥(pairs u v) := fun i => ⟨_,orb i.val⟩
  have inj : Function.Injective F := by
    intro i j k
    exact Fin.ext (distinct five r nr i.isLt j.isLt (mul_right_cancel (congrArg Subtype.val k)))
  have ge := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_coe] at ge
  have ub : (pairs u v).card ≤ 4 := by
    unfold pairs
    exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right
      (le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (Finset.card_le_two) 1)) 1)
  omega

theorem fifth_iff : (e u + e v)^5 = 1+1 ↔ Commute u v := by
  refine ⟨commute_of_fifth five u v,fun h => ?_⟩
  let m : ZMod 5 →+* R G := MonoidAlgebra.singleOneRingHom
  have inj : Function.Injective m := by
    intro a b eq
    have q := congrArg (fun x : R G => x.coeff 1) eq
    simpa [m,MonoidAlgebra.singleOneRingHom,MonoidAlgebra.coeff_single] using q
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : CharP (R G) 5 := ⟨fun n => by
    rw [← map_natCast m,← map_zero m,inj.eq_iff,CharP.cast_eq_zero_iff (ZMod 5) 5]⟩
  rw [add_pow_char_of_commute 5 (h.map e),← map_pow,← map_pow,five,five,map_one]

#print axioms commute_of_fifth
#print axioms fifth_iff
end
end BinaryFive
