-- burnside-5/Burnside5/Core/BalancedRows.lean
import Burnside5.Core.Weighted

namespace Burnside5.Burnside.BalancedRows
open Subgroup
variable {G : Type*} [Group G] {a b : G}

private theorem mod5 (h : Five G) (a : G) (n : ℕ) : a^(n%5) = a^n := by
  calc
    _ = a^(n%5) * (a^5)^(n/5) := by rw [h,one_pow,mul_one]
    _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

private theorem at_power (h : Five G) (a t : G) (k : ℕ) :
    cj a (t^k) ∈ Normalizer.N t a := by
  rw [← mod5 h t k]
  have lt := Nat.mod_lt k (by decide : 0 < 5)
  generalize k % 5 = j at *
  apply subset_closure
  interval_cases j <;> simp [Normalizer.b,Normalizer.c,Normalizer.f,Normalizer.e,cj]

private theorem diagonal_mem (h : Five G) (a b : G) (r : ℕ) :
    a^r*b^r ∈ Normalizer.N b (a*b) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show a^(r+1)*b^(r+1) = a^r*b^r*cj (a*b) (b^r) by
      rw [pow_succ,pow_succ' b]; unfold cj; group]
    exact mul_mem ih (at_power h _ _ r)

private theorem adjacent (c : Commute (a*b) (b*a)) : Commute (a*b) (cj (a*b) b) := by
  have t := (Triangle.cj_comm c b).symm
  rwa [show cj (b*a) b = a*b by unfold cj; group] at t

theorem all_powers (h : Five G) (c : Commute (a*b) (b*a)) (r s : ℕ) :
    Commute (a^r*b^r) (b^s*a^s) := by
  have inv (x : G) : x^(4*s) = (x^s)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add,show 4*s+s = 5*s by omega,pow_mul,h,one_pow]
  have e : b^s*a^s = (a^(4*s)*b^(4*s))⁻¹ := by rw [inv,inv,mul_inv_rev,inv_inv,inv_inv]
  rw [e]
  have t := Fibonacci.commuting_row h (adjacent c)
  exact congrArg Subtype.val (isMulCommutative_iff.mp t
    ⟨_,diagonal_mem h a b r⟩ ⟨_,inv_mem (diagonal_mem h a b (4*s))⟩)

private theorem recover (h : Five G) {r : ℕ} (hr : r%5 ≠ 0)
    (c : Commute (a^r*b^r) (b^r*a^r)) : Commute (a*b) (b*a) := by
  have inv : ∀ i : Fin 5, i.val ≠ 0 → ∃ j : Fin 5, i.val*j.val%5 = 1 := by decide
  obtain ⟨j,hj⟩ := inv ⟨r%5,Nat.mod_lt _ (by decide)⟩ hr
  change r%5*j.val%5 = 1 at hj
  rw [Nat.mod_mul_mod] at hj
  have e (x : G) : (x^r)^j.val = x := by rw [← pow_mul,← mod5 h,hj,pow_one]
  simpa only [e] using all_powers h c j.val j.val

private theorem double {u v : G} (c : Commute (u*v) (u^2*v^2)) :
    Commute (u*v) (v*u) := by
  rw [show u^2*v^2 = (u*v)*cj (u*v) v by rw [pow_two,pow_two]; unfold cj; group] at c
  have e : Commute (u*v) (cj (u*v) v) := by
    simpa only [inv_mul_cancel_left] using (Commute.refl (u*v)).inv_right.mul_right c
  have t := (Triangle.cj_comm e v⁻¹).symm
  rwa [show cj (cj (u*v) v) v⁻¹ = u*v by unfold cj;group,
    show cj (u*v) v⁻¹ = v*u by unfold cj;group] at t

private theorem opposite (h : Five G) {r s : ℕ} (hr : r%5 ≠ 0)
    (d : (2*r+s)%5 = 0) (c : Commute (a^r*b^r) (b^s*a^s)) : Commute (a*b) (b*a) := by
  have e (x : G) : (x^s)⁻¹ = (x^r)^2 := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_mul,← pow_add,mul_comm r,← mod5 h,d,pow_zero]
  have cc := c.inv_right
  rw [mul_inv_rev,e,e] at cc
  exact recover h hr (double cc)

theorem powers_iff (h : Five G) (a b : G) (r s : ℕ)
    (hr : r%5 ≠ 0) (hs : s%5 ≠ 0) (nz : (r+s)%5 ≠ 0) :
    Commute (a^r*b^r) (b^s*a^s) ↔ Commute (a*b) (b*a) := by
  refine ⟨fun c => ?_,fun c => all_powers h c r s⟩
  have cases : r%5 = s%5 ∨ (2*r+s)%5 = 0 ∨ (2*s+r)%5 = 0 := by
    have chk : ∀ i j : Fin 5, i.val ≠ 0 → j.val ≠ 0 → (i.val+j.val)%5 ≠ 0 →
        i.val = j.val ∨ (2*i.val+j.val)%5 = 0 ∨ (2*j.val+i.val)%5 = 0 := by decide
    have eq := chk ⟨r%5,Nat.mod_lt _ (by decide)⟩ ⟨s%5,Nat.mod_lt _ (by decide)⟩ hr hs
    change (r%5+s%5)%5 ≠ 0 → r%5 = s%5 ∨
      (2*(r%5)+s%5)%5 = 0 ∨ (2*(s%5)+r%5)%5 = 0 at eq
    rw [← Nat.add_mod] at eq
    have e (u v : ℕ) : (2*(u%5)+v%5)%5 = (2*u+v)%5 := by
      rw [← Nat.mod_add_mod (2*(u%5)) 5 (v%5),Nat.mul_mod_mod,← Nat.add_mod]
    rw [e,e] at eq
    exact eq nz
  rcases cases with e|d|d
  · rw [← mod5 h b s,← mod5 h a s,← e,mod5 h,mod5 h] at c
    exact recover h hr c
  · exact opposite h hr d c
  · exact (opposite h hs d c.symm).symm

private theorem transform (a b : G) (r s : ℕ) :
    (cj a (b^s))^r * (cj a (b^r)⁻¹)^s = a^(r+s) ↔
      Commute (a^r*b^r) (b^s*a^s) := by
  have E (u : G) (n : ℕ) : (cj a u)^n = cj (a^n) u := by
    simpa only [MulAut.conj_apply,inv_inv,cj] using (map_pow (MulAut.conj u⁻¹) a n).symm
  rw [E,E,pow_add,Commute,SemiconjBy]
  unfold cj
  rw [inv_inv]
  constructor
  · intro l
    calc
      _ = b^s * (((b^s)⁻¹ * a^r * b^s) * (b^r * a^s * (b^r)⁻¹)) * b^r := by
        rw [mul_assoc (a^r), ← mul_assoc (b^r), (((Commute.refl b).pow_left r).pow_right s).eq]; group
      _ = _ := by rw [l]; group
  · intro l
    calc
      _ = (b^s)⁻¹ * (a^r*b^r*(b^s*a^s)) * (b^r)⁻¹ := by
        rw [mul_assoc (a^r) (b^r),← mul_assoc (b^r), (((Commute.refl b).pow_left r).pow_right s).eq];group
      _ = _ := by rw [l]; group

/-- A balanced equality depends only on the ratio k of the first
translate index to the second weight, modulo five. -/
theorem balanced_iff (h : Five G) (a t : G) (i j r s k : ℕ)
    (hr : r%5 ≠ 0) (hs : s%5 ≠ 0) (nz : (r+s)%5 ≠ 0)
    (hi : i%5 = k*s%5) (hj : (j + k*r)%5 = 0) :
    (cj a (t^i))^r * (cj a (t^j))^s = a^(r+s) ↔ Commute (a*t^k) (t^k*a) := by
  have E : t^i = (t^k)^s := by rw [← pow_mul,← mod5 h t i,hi,mod5 h]
  have F : t^j = ((t^k)^r)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_mul,← pow_add,← mod5 h,hj,pow_zero]
  rw [E,F,transform,powers_iff h _ _ r s hr hs nz]

private theorem pass (h : Five G) {v t : G} (c : Commute v (cj v t)) (k : ℕ) :
    Commute v (cj v (t^k)) := by
  have ab := Fibonacci.commuting_row h c
  have a : v ∈ Normalizer.N t v := subset_closure (by simp)
  exact congrArg Subtype.val (isMulCommutative_iff.mp ab ⟨_,a⟩ ⟨_,at_power h v t k⟩)

private theorem power_inv (h : Five G) (t : G) {k : ℕ} (hk : k%5 ≠ 0) :
    ∃ j : ℕ, (t^k)^j = t := by
  have inv : ∀ i : Fin 5, i.val ≠ 0 → ∃ j : Fin 5, i.val*j.val%5 = 1 := by decide
  obtain ⟨j,hj⟩ := inv ⟨k%5,Nat.mod_lt _ (by decide)⟩ hk
  change k%5*j.val%5 = 1 at hj
  rw [Nat.mod_mul_mod] at hj
  exact ⟨j.val, by rw [← pow_mul,← mod5 h,hj,pow_one]⟩

theorem centralizer_iff (h : Five G) (a t : G) (k : ℕ) (hk : k%5 ≠ 0) :
    Commute (a*t^k) (t^k*a) ↔ Commute (cm a t) (t^k*a) := by
  let v := t^k*a
  have left : cj v (t^k) = a*t^k := by unfold cj v; group
  have right : cj v t = v * cm a t := by unfold v cm cj; group
  rw [← left]
  constructor
  · intro c
    obtain ⟨j,e⟩ := power_inv h t hk
    have d := pass h c.symm j
    rw [e,right] at d
    simpa only [inv_mul_cancel_left] using ((Commute.refl v).inv_left.mul_left d.symm)
  · intro c
    have d : Commute v (cj v t) := by rw [right]; exact (Commute.refl v).mul_right c.symm
    exact (pass h d k).symm

theorem two_slopes (h : Five G) (a t : G) (k l : ℕ)
    (hk : k%5 ≠ 0) (hl : l%5 ≠ 0) (ne : k%5 ≠ l%5)
    (p : Commute (a*t^k) (t^k*a)) (q : Commute (a*t^l) (t^l*a)) :
    Commute (cm a t) t ∧ Commute (cm a t) a ∧
      ∀ m : ℕ, Commute (a*t^m) (t^m*a) := by
  have x := (centralizer_iff h a t k hk).mp p
  have y := (centralizer_iff h a t l hl).mp q
  have d := x.mul_right y.inv_right
  have eq : t^k*a*(t^l*a)⁻¹ = t^(k+4*l) := by
    have e : t^4 = t⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ,h])
    rw [pow_add,pow_mul,e,inv_pow]
    group
  rw [eq] at d
  have nz : (k+4*l)%5 ≠ 0 := by
    intro z
    have r : k%5 = l%5 := by
      calc
        _ = (k+5*l)%5 := by rw [Nat.add_mul_mod_self_left]
        _ = (k+4*l+l)%5 := by congr 1; omega
        _ = _ := by rw [Nat.add_mod (k+4*l),z,zero_add,Nat.mod_mod]
    exact ne r
  obtain ⟨j,e⟩ := power_inv h t nz
  have ct := d.pow_right j
  rw [e] at ct
  have ca : Commute (cm a t) a := by
    simpa only [inv_mul_cancel_left] using (ct.pow_right k).inv_right.mul_right x
  refine ⟨ct,ca,fun m => ?_⟩
  by_cases z : m%5 = 0
  · rw [← mod5 h t m,z,pow_zero,one_mul,mul_one]
  exact (centralizer_iff h a t m z).mpr ((ct.pow_right m).mul_right ca)

/-- Every nonzero balanced tuple with distinct translate indices
has a nonzero slope. -/
theorem parameter (i j r s : Fin 5) (hi : i.val ≠ 0) (hj : j.val ≠ 0)
    (hr : r.val ≠ 0) (hs : s.val ≠ 0) (ne : i ≠ j)
    (bal : (i.val*r.val+j.val*s.val)%5 = 0) :
    (r.val+s.val)%5 ≠ 0 ∧
    ∃ k : Fin 5, k.val ≠ 0 ∧ i.val = k.val*s.val%5 ∧ (j.val+k.val*r.val)%5 = 0 := by
  revert i j r s
  decide +kernel

theorem finite_of_eq (h : Five G) (a t : G) (i j r s : ℕ)
    (hi : i%5 ≠ 0) (hj : j%5 ≠ 0) (ne : i%5 ≠ j%5)
    (hr : r%5 ≠ 0) (hs : s%5 ≠ 0) (balance : (i*r+j*s)%5 = 0)
    (z : (cj a (t^i))^r * (cj a (t^j))^s = a^(r+s)) :
    Finite (closure ({a,t} : Set G)) := by
  let v (n : ℕ) : Fin 5 := ⟨n%5,Nat.mod_lt _ (by decide)⟩
  have bal : ((v i).val*(v r).val+(v j).val*(v s).val)%5 = 0 := by
    change (i%5*(r%5)+j%5*(s%5))%5 = 0
    rw [Nat.add_mod,← Nat.mul_mod,← Nat.mul_mod,← Nat.add_mod]
    exact balance
  obtain ⟨nz,k,hk,e,f⟩ := parameter (v i) (v j) (v r) (v s) hi hj hr hs
    (fun p => ne (congrArg Fin.val p)) bal
  change (r%5+s%5)%5 ≠ 0 at nz
  change i%5 = k.val*(s%5)%5 at e
  change (j%5+k.val*(r%5))%5 = 0 at f
  rw [← Nat.add_mod] at nz
  rw [Nat.mul_mod_mod] at e
  rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod_mod, ← Nat.add_mod] at f
  have c := (balanced_iff h a t i j r s k.val hr hs nz e f).mp z
  have hk' : k.val%5 ≠ 0 := by rwa [Nat.mod_eq_of_lt k.isLt]
  let L := closure ({a*t^k.val,t^k.val} : Set G)
  have : Finite L := Fibonacci.finite_pair h (adjacent c)
  have h1 : t^k.val ∈ L := subset_closure (by simp)
  have h2 : a ∈ L := by
    simpa only [mul_inv_cancel_right] using L.mul_mem
      (show a*t^k.val ∈ L from subset_closure (by simp)) (L.inv_mem h1)
  obtain ⟨n,en⟩ := power_inv h t hk'
  have ht := L.pow_mem h1 n
  rw [en] at ht
  have sub : closure ({a,t} : Set G) ≤ L := (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨h2,ht⟩)
  exact Finite.of_injective _ (inclusion_injective sub)

end Burnside5.Burnside.BalancedRows
