-- burnside-5/Burnside5/Core/Weighted.lean
import Burnside5.Core.Short
import Burnside5.Core.WeightedCases
import Burnside5.Core.CenteredProduct

namespace Burnside5.Burnside.Fibonacci
open Subgroup
variable {G : Type*} [Group G]

private theorem weighted_mod (h : Five G) (x : G) (n : ℕ) : x^(n%5) = x^n := by
  calc
    _ = x^(n%5) * (x^5)^(n/5) := by rw [h,one_pow,mul_one]
    _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

private theorem weighted_ratio (r s : ℕ) (hr : r%5 ≠ 0) (hs : s%5 ≠ 0) :
    ∃ k : ℕ, k < 5 ∧ k ≠ 0 ∧ r*k%5 = s%5 := by
  have div : ∀ a b : Fin 5, a.val ≠ 0 → b.val ≠ 0 →
      ∃ c : Fin 5, c.val ≠ 0 ∧ a.val*c.val%5 = b.val := by decide
  obtain ⟨k,hk,e⟩ := div ⟨r%5,Nat.mod_lt _ (by decide)⟩ ⟨s%5,Nat.mod_lt _ (by decide)⟩ hr hs
  refine ⟨k.val,k.isLt,hk,?_⟩
  change r%5*k.val%5 = s%5 at e
  rwa [Nat.mod_mul_mod] at e

private theorem weighted_recover (h : Five G) {U : Subgroup G} {x : G} {i : ℕ}
    (hi : i%5 ≠ 0) (hx : x^i ∈ U) : x ∈ U := by
  obtain ⟨k,_,_,e⟩ := weighted_ratio i 1 hi (by decide)
  have f := U.pow_mem hx k
  rwa [← pow_mul,← weighted_mod h x,e,show 1%5 = 1 by rfl,pow_one] at f

/-- Raising the generators independently to nonzero powers preserves their subgroup. -/
theorem weighted_pair_eq (h : Five G) (x y : G) (r i : ℕ)
    (hr : r%5 ≠ 0) (hi : i%5 ≠ 0) :
    closure ({x^r,y^i} : Set G) = closure ({x,y} : Set G) := by
  apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
  · exact ⟨pow_mem (subset_closure (by simp)) r,pow_mem (subset_closure (by simp)) i⟩
  · exact ⟨weighted_recover h hr (subset_closure (by simp)),
           weighted_recover h hi (subset_closure (by simp))⟩

private theorem weighted_cj_pow (x y : G) (r : ℕ) :
    cj (x^r) y = (cj x y)^r := by
  simpa only [MulAut.conj_apply,inv_inv,cj] using map_pow (MulAut.conj y⁻¹) x r

/-- Only the opposite and consecutive cases with first weight one are needed. -/
theorem weighted_finite_of_normalized (h : Five G)
    (opp : ∀ (x y : G) (s : ℕ), s < 5 → s ≠ 0 →
      Commute x (cj x y * (cj x (y^4))^s) → Finite (closure ({x,y} : Set G)))
    (con : ∀ (x y : G) (s : ℕ), s < 5 → s ≠ 0 →
      Commute x (cj x y * (cj x (y^2))^s) → Finite (closure ({x,y} : Set G)))
    (x y : G) (i j r s : ℕ) (hi : i%5 ≠ 0) (hj : j%5 ≠ 0) (ne : i%5 ≠ j%5)
    (hr : r%5 ≠ 0) (hs : s%5 ≠ 0)
    (H : Commute x ((cj x (y^i))^r * (cj x (y^j))^s)) :
    Finite (closure ({x,y} : Set G)) := by
  have direct (a : G) (u v p q : ℕ) (hu : u%5 ≠ 0) (hp : p%5 ≠ 0) (hq : q%5 ≠ 0)
      (dir : v%5 = u*4%5 ∨ v%5 = u*2%5)
      (hc : Commute a ((cj a (y^u))^p * (cj a (y^v))^q)) :
      Finite (closure ({a,y} : Set G)) := by
    obtain ⟨k,lt,nz,e⟩ := weighted_ratio p q hp hq
    have hc' : Commute (a^p) (cj (a^p) (y^u) * (cj (a^p) (y^v))^k) := by
      rw [weighted_cj_pow,weighted_cj_pow,← pow_mul,← weighted_mod h _ (p*k),e,weighted_mod h]
      exact hc.pow_left p
    rw [← weighted_pair_eq h a y p u hp hu]
    rcases dir with d|d
    · rw [← weighted_mod h y v,d,weighted_mod h,pow_mul] at hc'
      exact opp _ _ k lt nz hc'
    · rw [← weighted_mod h y v,d,weighted_mod h,pow_mul] at hc'
      exact con _ _ k lt nz hc'
  have cases5 : ∀ a b : Fin 5, a.val ≠ 0 → b.val ≠ 0 → a.val ≠ b.val →
      (b.val = a.val*4%5 ∨ b.val = a.val*2%5) ∨
      (a.val = b.val*4%5 ∨ a.val = b.val*2%5) := by decide
  have dir : (j%5 = i*4%5 ∨ j%5 = i*2%5) ∨ (i%5 = j*4%5 ∨ i%5 = j*2%5) := by
    simpa only [Nat.mod_mul_mod] using
      cases5 ⟨i%5,Nat.mod_lt _ (by decide)⟩ ⟨j%5,Nat.mod_lt _ (by decide)⟩ hi hj ne
  rcases dir with d|d
  · exact direct x i j r s hi hr hs d H
  · have inv (a b : G) : cj a⁻¹ b = (cj a b)⁻¹ := by unfold cj; group
    have g := direct x⁻¹ j i s r hj hs hr d (by
      simpa only [inv,inv_pow,mul_inv_rev] using H.inv_left.inv_right)
    have E : closure ({x⁻¹,y} : Set G) = closure ({x,y} : Set G) := by
      apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
      · exact ⟨inv_mem (subset_closure (by simp)),subset_closure (by simp)⟩
      · exact ⟨inv_mem_iff.mp (subset_closure (by simp)),subset_closure (by simp)⟩
    rwa [E] at g

/-- Any weighted product of two distinct nonzero translates centralizing the seed
forces finiteness of the original marked pair. -/
theorem weighted_finite (h : Five G) (x y : G) (i j r s : ℕ)
    (hi : i%5 ≠ 0) (hj : j%5 ≠ 0) (ne : i%5 ≠ j%5)
    (hr : r%5 ≠ 0) (hs : s%5 ≠ 0)
    (H : Commute x ((cj x (y^i))^r * (cj x (y^j))^s)) :
    Finite (closure ({x,y} : Set G)) := by
  refine weighted_finite_of_normalized h ?_ ?_ x y i j r s hi hj ne hr hs H
  · intro a t k lt nz w
    rcases opposite_cases h a t k lt nz w with c|⟨_,c⟩
    · exact finite_pair h c
    rw [← weighted_pair_eq h a t 1 4 (by decide) (by decide),pow_one]
    apply finite_of_centered_product h
    rw [← pow_mul,← weighted_mod h t (4*4),show 4*4%5 = (1:ℕ) by decide,pow_one]
    exact c
  · intro a t k lt nz w
    rcases consecutive_cases h a t k lt nz w with c|⟨_,c⟩
    · exact finite_pair h c
    rw [← weighted_pair_eq h a t 1 2 (by decide) (by decide),pow_one]
    apply finite_of_centered_product h
    rw [← pow_mul,← weighted_mod h t (2*4),show 2*4%5 = (3:ℕ) by decide]
    exact c

/-- The two exponents may include one zero. -/
theorem two_powers (h : Five G) (a t : G) (r s : ℕ) (nz : r%5 ≠ 0 ∨ s%5 ≠ 0)
    (H : Commute a ((cj a t)^r * (cj a (t^2))^s)) : Finite (closure ({a,t} : Set G)) := by
  have one (u : G) (i : ℕ) (n : i%5 ≠ 0) (e : Commute a ((cj a u)^i)) :
      Finite (closure ({a,u} : Set G)) := by
    obtain ⟨k,_,_,eq⟩ := weighted_ratio i 1 n (by decide)
    have f := e.pow_right k
    rw [← pow_mul,← weighted_mod h _ (i*k),eq,show 1%5 = 1 by rfl,pow_one] at f
    exact finite_pair h f
  by_cases e : r%5 = 0
  · rw [← weighted_mod h _ r,e,pow_zero,one_mul] at H
    rw [← weighted_pair_eq h a t 1 2 (by decide) (by decide),pow_one]
    exact one _ _ (nz.resolve_left (not_not.mpr e)) H
  by_cases f : s%5 = 0
  · rw [← weighted_mod h _ s,f,pow_zero,mul_one] at H
    exact one _ _ e H
  apply weighted_finite h a t 1 2 r s (by decide) (by decide) (by decide) e f
  rwa [pow_one]

private theorem diff_pow (h : Five G) (x : G) (r s : ℕ)
    (b : r ≤ s+5) : x^(s+5-r) = (x^r)⁻¹*x^s := by
  apply mul_left_cancel (a := x^r)
  rw [← pow_add,Nat.add_sub_of_le b,pow_add,h,mul_one,mul_inv_cancel_left]

/-- The twenty-five left conjugates by c^s b^r are all distinct for an infinite pair. -/
theorem grid_injective (h : Five G) (a t : G) (inf : ¬Finite (closure ({a,t} : Set G))) :
    Function.Injective (fun p : Fin 5 × Fin 5 =>
      cj a ((cj a (t^2))^p.2.val * (cj a t)^p.1.val)⁻¹) := by
  rintro ⟨r,s⟩ ⟨m,n⟩ E
  let b := cj a t
  let c := cj a (t^2)
  let R := m.val+5-r.val
  let S := n.val+5-s.val
  let u := t*a^m.val
  let P := c^s.val*b^r.val
  let Q := c^n.val*b^m.val
  change cj a P⁻¹ = cj a Q⁻¹ at E
  have C : Commute a (P⁻¹*Q) := by
    calc
      _ = P⁻¹*cj a P⁻¹*Q := by unfold cj; group
      _ = _ := by rw [E]; unfold cj; group
  have f : cj a u = cj b (a^m.val) := by unfold u b cj; group
  have g : cj a (u^2) = cj c (b^m.val*a^m.val) := by
    unfold c u b
    rw [← weighted_cj_pow]
    unfold cj
    simp only [pow_two]
    group
  have F : (cj a u)^R*(cj a (u^2))^S = cj (P⁻¹*Q) (a^m.val) := by
    have d : b^R = (b^r.val)⁻¹*b^m.val :=
      diff_pow h b r.val m.val (by omega)
    have e : c^S = (c^s.val)⁻¹*c^n.val :=
      diff_pow h c s.val n.val (by omega)
    rw [f,g,← weighted_cj_pow b _ R,← weighted_cj_pow c _ S,d,e]
    unfold P Q cj
    group
  have D : Commute a ((cj a u)^R*(cj a (u^2))^S) := by
    rw [F]
    have K := Triangle.cj_comm C (a^m.val)
    rwa [show cj a (a^m.val) = a by unfold cj; group] at K
  by_contra ne
  have nz : R%5 ≠ 0 ∨ S%5 ≠ 0 := by
    by_contra p
    push Not at p
    have test : ∀ i j : Fin 5, (i.val+5-j.val)%5 = 0 → i = j := by decide
    exact ne (Prod.ext (test m r p.1).symm (test n s p.2).symm)
  have fau := two_powers h a u R S nz D
  let L := closure ({a,u} : Set G)
  have ja : a ∈ L := subset_closure (by simp)
  have jt : t ∈ L := by
    have ju : t*a^m.val ∈ L := subset_closure (by simp [u])
    simpa using L.mul_mem ju (L.inv_mem (L.pow_mem ja m.val))
  exact inf (Finite.of_injective
    (Subgroup.inclusion ((closure_le L).mpr (Set.pair_subset_iff.mpr ⟨ja,jt⟩)))
    (Subgroup.inclusion_injective _))

private theorem finite_engel_adj {H : Type} [Group H] (h : Five H) (a t : H) (n : ℕ)
    (f : Finite (closure ({a,t} : Set H))) :
    Commute (Engel.seq a t (n+3)) (cj (Engel.seq a t (n+3)) t) := by
  let z := Engel.seq a t (n+3)
  have e := (Short.commutator_iff h t (Engel.seq a t n)).mp
    (by rw [Set.pair_comm,Engel.iterate h]; exact f)
  change Commute z (z⁻¹*cj z t) at e
  simpa only [mul_inv_cancel_left] using (Commute.refl z).mul_right e

/-- Weighted conjugations on an Engel row have a dichotomy: either every index and
nonzero weight works, or even one instance is impossible. -/
theorem weighted_engel {G : Type} [Group G] (h : Five G) (a t : G) (n i j r s : ℕ)
    (hi : i%5 ≠ 0) (hj : j%5 ≠ 0) (ne : i%5 ≠ j%5)
    (hr : r%5 ≠ 0) (hs : s%5 ≠ 0) :
    Finite (closure ({a,t} : Set G)) ↔
      let z := Engel.seq a t (n+3)
      Commute z ((cj z (t^i))^r * (cj z (t^j))^s) := by
  let z := Engel.seq a t (n+3)
  constructor
  · intro f
    have k : Commute z (cj z t) := finite_engel_adj h a t n f
    have p (l : ℕ) (nz : l%5 ≠ 0) : Commute z (cj z (t^l)) := by
      have u := (difference_iff h z t 0 l (Ne.symm nz)).mpr k
      rw [pow_zero,show cj z 1 = z by simp [cj]] at u
      simpa only [mul_inv_cancel_left] using (Commute.refl z).mul_right u
    exact ((p i hi).pow_right r).mul_right ((p j hj).pow_right s)
  · intro H
    exact (Engel.iterate h a t (n+3)).mp (weighted_finite h z t i j r s hi hj ne hr hs H)

/-- Infinitude is equivalent to injectivity on this explicit five by five array. -/
theorem grid_iff {G : Type} [Group G] (h : Five G) (a t : G) (n : ℕ) :
    ¬ Finite (closure ({a,t} : Set G)) ↔
      let z := Engel.seq a t (n+3)
      Function.Injective (fun p : Fin 5 × Fin 5 =>
        cj z ((cj z (t^2))^p.2.val * (cj z t)^p.1.val)⁻¹) := by
  let z := Engel.seq a t (n+3)
  constructor
  · intro inf
    exact grid_injective h z t (fun f => inf ((Engel.iterate h a t (n+3)).mp f))
  · intro inj f
    have k : Commute z (cj z t) := finite_engel_adj h a t n f
    apply (by decide : ((0,0) : Fin 5 × Fin 5) ≠ (1,0))
    apply inj
    change cj z ((cj z (t^2))^0 * (cj z t)^0)⁻¹ =
      cj z ((cj z (t^2))^0 * (cj z t)^1)⁻¹
    rw [pow_zero,pow_zero,pow_one,one_mul,one_mul,inv_one,show cj z 1 = z by simp [cj]]
    change z = (cj z t)⁻¹⁻¹*z*(cj z t)⁻¹
    rw [inv_inv,← k.eq,mul_inv_cancel_right]

end Burnside5.Burnside.Fibonacci
