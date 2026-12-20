-- codex-2f29. Three- and four-term comparisons among conjugates.
import CubeBase
import Burnside5.Core.WeightedCases

namespace Burnside5.Burnside.UniversalTrace
open Free CubeBase Subgroup
noncomputable section

scoped instance freeFive : Fact (Five B) := ⟨five⟩

section General
variable {G : Type} [Group G]

def row (a t : G) (i : ℕ) := t^i * a * (t^i)⁻¹
abbrev Small (a t : G) := Finite (closure ({a,t} : Set G))

variable {a t : G}

theorem init (a t : G) : row a t 0 = a := by simp [row]

theorem shift (a t : G) (i j : ℕ) : row (row a t i) t j = row a t (j+i) := by
  unfold row
  rw [pow_add]
  group

theorem row_sqr (a t : G) (i : ℕ) : row (a^2) t i = row a t i ^ 2 := by
  unfold row
  rw [sq,sq]
  group

private theorem pull {b s : G} (fin : Small b s)
    (h : ∀ L : Subgroup G, b ∈ L → s ∈ L → a ∈ L ∧ t ∈ L) : Small a t := by
  have le : closure ({a,t} : Set G) ≤ closure ({b,s} : Set G) :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr
      (h _ (subset_closure (by simp)) (subset_closure (by simp))))
  exact Finite.of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)

variable [Fact (Five G)]

private theorem unsquare (L : Subgroup G) (h : a^2 ∈ L) : a ∈ L := by
  have g := L.pow_mem h 3
  rwa [← pow_mul, show 2*3=(5:ℕ)+1 by decide, pow_succ, (Fact.out : Five G), one_mul] at g

theorem unshift_square (i : ℕ) (h : Small ((row a t i)^2) t) : Small a t := by
  refine pull h (fun L u v ↦ ⟨?_,v⟩)
  have p := L.pow_mem v i
  have k := L.mul_mem (L.mul_mem (L.inv_mem p) (unsquare L u)) p
  simpa only [row, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] using k

private theorem recover (i : ℕ) (hi : i%5 ≠ 0) : ∃ j : ℕ, ∀ b : G, (b^i)^j = b := by
  have u : ∀ k : Fin 5, k.val ≠ 0 → ∃ j : Fin 5, k.val*j.val%5 = 1 := by decide
  obtain ⟨j,hj⟩ := u ⟨i%5,Nat.mod_lt _ (by decide)⟩ hi
  change i%5*j.val%5 = 1 at hj
  rw [Nat.mod_mul_mod] at hj
  refine ⟨j.val, fun b ↦ ?_⟩
  rw [← pow_mul, ← Nat.mod_add_div (i*j.val) 5, pow_add, pow_mul, (Fact.out : Five G),
    one_pow, mul_one, hj, pow_one]

private theorem scale (i : ℕ) (hi : i%5 ≠ 0) (h : Small a (t^i)) : Small a t := by
  obtain ⟨j,e⟩ := recover (G:=G) i hi
  exact pull h (fun L v w ↦ ⟨v, by simpa only [e] using L.pow_mem w j⟩)

private theorem adjacent (h : Commute a (row a t 1)) : Small a t := by
  have q : Small a t⁻¹ := by
    apply Fibonacci.finite_pair (Fact.out : Five G)
    simpa only [row, cj, pow_one, inv_inv] using h
  exact pull q (fun L v w ↦ ⟨v, L.inv_mem_iff.mp w⟩)

theorem one (i n : ℕ) (hi : i%5 ≠ 0) (hn : n%5 ≠ 0)
    (h : Commute a (row a t i ^ n)) : Small a t := by
  obtain ⟨j,e⟩ := recover (G:=G) n hn
  apply scale i hi
  apply adjacent
  have v := h.pow_right j
  rw [e] at v
  simpa only [row, pow_one] using v

private theorem opposite (h : row a t 1 * row a t 4 = a^2) : Small a t := by
  have inv : t^4 = t⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, (Fact.out : Five G)])
  have e : Commute (a*t⁻¹) (t⁻¹*a) := by
    change a*t⁻¹*(t⁻¹*a) = t⁻¹*a*(a*t⁻¹)
    unfold row at h
    rw [pow_one, inv, inv_inv] at h
    calc
      _ = t⁻¹ * (t*a*t⁻¹*(t⁻¹*a*t)) * t⁻¹ := by group
      _ = _ := by rw [h, sq]; group
  have f : Small (a*t⁻¹) t⁻¹ := by
    apply adjacent
    simpa only [row, pow_one, mul_assoc, inv_inv, inv_mul_cancel, mul_one] using e
  exact pull f (fun L v w ↦ ⟨by simpa using L.mul_mem v (L.inv_mem w), L.inv_mem_iff.mp w⟩)


private theorem residue (a : G) (i : ℕ) : a^i = a^(i%5) := by
  conv => lhs; arg 2; rw [← Nat.mod_add_div i 5]
  rw [pow_add, pow_mul, (Fact.out : Five G), one_pow, mul_one]

private theorem ratio (q r : ℕ) (nz : q%5 ≠ 0) (nz' : r%5 ≠ 0) :
    ∃ k : ℕ, k < 5 ∧ k ≠ 0 ∧ q*k%5 = r%5 := by
  have inv : ∀ i j : Fin 5, i.val ≠ 0 → j.val ≠ 0 →
      ∃ k : Fin 5, k.val ≠ 0 ∧ i.val*k.val%5 = j.val := by decide
  obtain ⟨k,hn,e⟩ := inv ⟨q%5,Nat.mod_lt _ (by decide)⟩
    ⟨r%5,Nat.mod_lt _ (by decide)⟩ nz nz'
  refine ⟨k.val,k.isLt,hn,?_⟩
  change q%5*k.val%5 = r%5 at e
  rwa [Nat.mod_mul_mod] at e

private theorem as_row (p q r : ℕ) (h : a^p*t*a^q*t*a^r*t^3 = 1) :
    a^p * (row a t 1)^q * (row a t 2)^r = 1 := by
  have pow (i n : ℕ) : row a t i ^ n = row (a^n) t i := by
    simpa only [row, MulAut.conj_apply] using (map_pow (MulAut.conj (t^i)) a n).symm
  rw [pow,pow]
  have z : t^3 = (t^2)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact (Fact.out : Five G) t)
  calc
    _ = a^p*t*a^q*t*a^r*t^3 := by
      unfold row
      rw [z,pow_one,sq t]
      group
    _ = _ := h

private theorem force_ratio (inf : ¬Small a t) (p q r : ℕ)
    (h : a^p*t*a^q*t*a^r*t^3 = 1) : r%5 = q*2%5 := by
  have g := as_row p q r h
  rw [mul_assoc] at g
  have c : Commute a ((row a t 1)^q * (row a t 2)^r) := by
    rw [eq_inv_of_mul_eq_one_right g]
    exact ((Commute.refl a).pow_right _).inv_right
  by_cases q0 : q%5 = 0
  · rw [residue _ q,q0,pow_zero,one_mul] at c
    by_cases r0 : r%5 = 0
    · rw [← Nat.mod_mul_mod, q0, r0]
    exact (inf (one 2 r (by decide) r0 c)).elim
  by_cases r0 : r%5 = 0
  · rw [residue _ r,r0,pow_zero,mul_one] at c
    exact (inf (one 1 q (by decide) q0 c)).elim
  obtain ⟨k,lt,nz,e⟩ := ratio q r q0 r0
  have pow (i : ℕ) : cj (a^q) ((t⁻¹)^i) = row a t i ^ q := by
    simpa only [cj, row, inv_pow, inv_inv, MulAut.conj_apply] using
      map_pow (MulAut.conj (t^i)) a q
  have d : Commute (a^q) (cj (a^q) t⁻¹ * cj (a^q) ((t⁻¹)^2)^k) := by
    have d1 := pow 1
    rw [pow_one] at d1
    rw [d1,pow,← pow_mul,residue _ (q*k),e,← residue]
    exact c.pow_left q
  rcases Fibonacci.consecutive_cases (Fact.out : Five G) (a^q) t⁻¹ k lt nz d with x | ⟨rfl,_⟩
  · obtain ⟨j,hj⟩ := recover (G:=G) q q0
    exact (inf (pull (Fibonacci.finite_pair (Fact.out : Five G) x)
      (fun L v w ↦ ⟨by simpa only [hj] using L.pow_mem v j,L.inv_mem_iff.mp w⟩))).elim
  exact e.symm

/-- An infinite pair admits no nontrivial relation on three consecutive
conjugates with one power per conjugate. -/
theorem triple (inf : ¬Small a t) (p q r : ℕ) (h : a^p*t*a^q*t*a^r*t^3 = 1) :
    p%5=0 ∧ q%5=0 ∧ r%5=0 := by
  have le := force_ratio inf p q r h
  have inv : ¬ Small a⁻¹ t⁻¹ := fun fin ↦
    inf (pull fin (fun L v w ↦ ⟨L.inv_mem_iff.mp v,L.inv_mem_iff.mp w⟩))
  have re : p%5 = q*2%5 := by
    apply force_ratio inv r q p
    have z := congrArg (fun x : G ↦ t^3*x⁻¹*(t^3)⁻¹) h
    simpa only [mul_inv_rev, inv_one, mul_one, mul_inv_cancel_left, inv_pow, mul_assoc,
      mul_inv_cancel] using z
  by_cases q0 : q%5=0
  · rw [← Nat.mod_mul_mod, q0] at le re
    exact ⟨re,q0,le⟩
  have g := as_row p q r h
  have un (b : G) (i : ℕ) (e : i%5=q*2%5) : b^i = (b^q)^2 := by
    rw [residue _ i,e,← residue,pow_mul]
  rw [un _ p re, un _ r le, mul_eq_one_comm, ← mul_assoc] at g
  let b := a^q
  have shiftq (i : ℕ) : row a t i ^ q = row b t i := by
    simpa only [row, b, MulAut.conj_apply] using (map_pow (MulAut.conj (t^i)) a q).symm
  rw [shiftq, shiftq] at g
  have v : Small b t := by
    apply unshift_square 1
    apply opposite
    rw [row_sqr, row_sqr, shift, shift, show (4:ℕ)+1=5 by decide,
      show row b t 5 = b by rw [row,(Fact.out : Five G),one_mul,inv_one,mul_one]]
    apply mul_right_cancel (b:=row b t 1)
    rw [g, ← pow_mul, ← pow_succ]
    exact ((Fact.out : Five G) _).symm
  obtain ⟨j,hj⟩ := recover (G:=G) q q0
  exact (inf (pull v (fun L w z ↦ ⟨by simpa only [b,hj] using L.pow_mem w j,z⟩))).elim


end General

variable {a t : B}

private theorem sq_cube (a : B) : (a^2)^3 = a := by
  rw [← pow_mul,show 2*3=(5:ℕ)+1 by decide,pow_succ,five,one_mul]

private theorem avoid (inf : ¬Small a t) (j l : ℕ)
    (h : t*a*t^j*a*t*a*t^l*a^2=1) : False := by
  let s := t*a
  have inv : ¬Small t (s^2) := by
    intro fin
    apply inf
    refine pull fin (fun L u v ↦ ⟨?_,u⟩)
    have z := L.mul_mem (L.inv_mem u) (unsquare L v)
    simpa only [s,inv_mul_cancel_left] using z
  have q : t^4*s^2*t^(j+4)*s^2*t^(l+4)*(s^2)^3=1 := by
    have e : t^4=t⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ,five])
    rw [sq_cube, pow_add, pow_add, e]
    unfold s
    calc
      _ = a * (t*a*t^j*a*t*a*t^l*a^2) * a⁻¹ := by simp only [sq]; group
      _ = _ := by rw [h,mul_one,mul_inv_cancel]
  exact (by decide : (4:ℕ)%5 ≠ 0) (triple inv 4 (j+4) (l+4) q).1

theorem unique (inf : ¬Small a t) (i j k l : ℕ)
    (hi : i ≤ 1) (hj : j < 5) (hk : k ≤ 1) (hl : l < 5)
    (h : t^i*a*t^j*a*t^k*a*t^l*a^2=1) : i=0 ∧ j=0 ∧ k=0 ∧ l=0 := by
  have sw : ¬Small t a := fun fin ↦ inf (pull fin (fun _ x y ↦ ⟨y,x⟩))
  by_cases i0 : i=0
  · rw [i0, pow_zero, one_mul] at h
    have q : t^j*a*t^k*a*t^l*a^3 = 1 := by
      calc
        _ = a⁻¹ * (a*t^j*a*t^k*a*t^l*a^2) * a := by group
        _ = _ := by rw [h,mul_one,inv_mul_cancel]
    obtain ⟨v,w,z⟩ := triple sw j k l q
    omega
  by_cases k0 : k=0
  · rw [k0, pow_zero, mul_one] at h
    have q : t^j*a^2*t^l*a^2*t^i*(a^2)^3 = 1 := by
      rw [sq_cube]
      calc
        _ = (t^i*a)⁻¹ * (t^i*a*t^j*a*a*t^l*a^2) * (t^i*a) := by simp only [sq]; group
        _ = _ := by rw [h,mul_one,inv_mul_cancel]
    have v := triple (t:=a^2) (a:=t)
      (fun fin ↦ sw (scale 2 (by decide) fin)) j l i q
    omega
  rw [show i=1 by omega, show k=1 by omega,pow_one] at h
  exact (avoid inf j l h).elim


private def tr : A →+ ZMod 5 where
  toFun x := x.coeff 1
  map_zero' := by rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  map_add' x y := by rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]

private def block (u t : B) (i : ℕ) :=
  ∑ j ∈ Finset.range 5, f (t^i*u*t^j)

variable {u t : B}

private theorem piece (inf : ¬Small u t)
    (i j k l : ℕ) (hi : i ≤ 1) (hj : j < 5) (hk : k ≤ 1) (hl : l < 5) :
    tr (f (t^i*u*t^j)*f u*f (t^k*u*t^l)*f u^2) =
      if i=0 ∧ j=0 ∧ k=0 ∧ l=0 then 1 else 0 := by
  classical
  have e : t^i*u*t^j*u*t^k*u*t^l*u^2=1 ↔ i=0 ∧ j=0 ∧ k=0 ∧ l=0 := by
    refine ⟨unique inf i j k l hi hj hk hl, ?_⟩
    rintro ⟨rfl,rfl,rfl,rfl⟩
    simp only [pow_zero, one_mul, mul_one]
    rw [← sq,← pow_succ,← pow_add]
    exact five u
  rw [← map_pow, ← map_mul, ← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc]
  change (f _).coeff 1 = _
  rw [f, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [e]

private theorem pair (inf : ¬Small u t)
    (i k : ℕ) (hi : i ≤ 1) (hk : k ≤ 1) :
    tr (block u t i * f u * block u t k * f u^2) =
      if i=0 ∧ k=0 then 1 else 0 := by
  unfold block
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, map_sum]
  calc
    _ = ∑ j ∈ Finset.range 5, ∑ l ∈ Finset.range 5,
          (if i=0 ∧ j=0 ∧ k=0 ∧ l=0 then 1 else 0 : ZMod 5) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum, Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro l hl
      exact piece inf i j k l hi (Finset.mem_range.mp hj) hk (Finset.mem_range.mp hl)
    _ = _ := by
      by_cases i0 : i=0 <;> by_cases k0 : k=0 <;> simp [i0,k0,ite_and]

def defect (u t : B) : A := (f t-1)*f u*(1 + f t + f t^2 + f t^3 + f t^4)

private theorem split (u t : B) : defect u t = block u t 1 - block u t 0 := by
  have m (i : ℕ) : block u t i = f t^i*f u*(1 + f t + f t^2 + f t^3 + f t^4) := by
    unfold block
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_mul, map_pow,
      pow_one, pow_zero, mul_add, mul_one]
  rw [m,m,pow_zero,pow_one,defect,sub_mul,sub_mul]

/-- The quadratic coefficient is exactly one for every infinite marked pair. -/
theorem universal_scalar (u t : B) (inf : ¬Small u t) :
    (((f t-1)*f u*(1 + f t + f t^2 + f t^3 + f t^4)) * f u *
      ((f t-1)*f u*(1 + f t + f t^2 + f t^3 + f t^4)) * f u^2).coeff 1 = 1 := by
  change tr (defect u t * f u * defect u t * f u^2) = 1
  rw [split]
  simp only [sub_mul, mul_sub, map_sub,
    pair inf 1 1 (by decide) (by decide), pair inf 0 1 (by decide) (by decide),
    pair inf 1 0 (by decide) (by decide), pair inf 0 0 (by decide) (by decide)]
  simp

#print axioms init
#print axioms shift
#print axioms row_sqr
#print axioms unshift_square
#print axioms one
#print axioms triple
#print axioms unique
#print axioms universal_scalar
end
end Burnside5.Burnside.UniversalTrace
