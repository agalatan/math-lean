-- codex-2f29, #164. A two-element centralizer detects projection to the identity.
import TwistLift

namespace Fifth.Transfer
open Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients
open Subgroup Residual Lamp
open scoped Classical
noncomputable section

variable {G : Type} [Group G]

private theorem powers (h : Five G) {z v : G} (n : ℕ) (nz : z^n ≠ 1)
    (comm : Commute (z^n) v) : Commute z v := by
  have r : z ^ n = z ^ (n % 5) := by
    conv => lhs; rw [← Nat.mod_add_div n 5,pow_add,pow_mul,h,one_pow,mul_one]
  rw [r] at nz comm
  have t : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases t with e|e|e|e|e <;> rw [e] at nz comm
  · exact (nz (pow_zero _)).elim
  · simpa only [pow_one] using comm
  · have c := comm.pow_left 3
    rw [← pow_mul,show (2:ℕ)*3 = 5+1 by rfl,pow_succ,h,one_mul] at c
    exact c
  · have c := comm.pow_left 2
    rw [← pow_mul,show (3:ℕ)*2 = 5+1 by rfl,pow_succ,h,one_mul] at c
    exact c
  · have c := comm.pow_left 4
    rw [← pow_mul,show (4:ℕ)*4 = 5*3+1 by rfl,pow_succ,pow_mul,h,one_pow,one_mul] at c
    exact c

theorem row_pair (h : Five G) (a u : G) :
    Finite (closure ({row u a,cj (row u a) a} : Set G)) ↔
      Finite (closure ({a,u} : Set G)) := by
  rw [Single.adjacent h]
  have r : closure ({row u a,a} : Set G) =
      closure ({a,cj a (cj a u)} : Set G) :=
    Fibonacci.stage_succ a (cj a u) 0
  rw [r,Single.adjacent h,Single.adjacent h]

theorem disjoint (h : Five G) {a u : G} (hi : ¬Finite (closure ({a,u} : Set G)))
    {p : G} (r : ∃ n : ℕ, p = row u a ^ n) (s : ∃ n : ℕ, p = cj (row u a) a ^ n) :
    p = 1 := by
  by_contra hp
  obtain ⟨i,ei⟩ := r
  obtain ⟨j,ej⟩ := s
  have c : Commute (row u a ^ i) (cj (row u a) a) := by
    rw [← ei,ej]
    exact (Commute.refl _).pow_left j
  have d := powers h i (by rwa [← ei]) c
  have f := Fibonacci.finite_pair h d
  have g : Finite (closure ({row u a,cj (row u a) a} : Set G)) :=
    (Single.adjacent h _ _).mpr f
  exact hi ((row_pair h a u).mp g)

variable (j : ℤ)
local notation "T" => TwistGroup j
local notation "A" => twistA j
local notation "S" => twistU j

theorem two_lines (hi : ¬Finite T) (v : Ext T) :
    Commute v (V j ^ 5) ∧ Commute (cj v (Y A)⁻¹) (V j ^ 5) ↔ v.g = 1 := by
  rw [row_center j hi v,row_center j hi _]
  have i : ¬Finite (closure ({A,S} : Set T)) := by
    rw [twistGroup_generated]
    exact fun f => hi (Finite.of_surjective (⊤ : Subgroup T).subtype
      (fun z => ⟨⟨z,mem_top z⟩,rfl⟩))
  have p : (cj v (Y A)⁻¹).g = A*v.g*A⁻¹ := by
    rw [cj,inv_inv,mul_g,mul_g]
    rfl
  rw [p]
  constructor
  · rintro ⟨e,⟨n,r⟩⟩
    apply disjoint (twistGroup_five j) i e
    refine ⟨n,?_⟩
    change v.g = cj (E j) A ^ n
    rw [show cj (E j) A ^ n = A⁻¹ * E j ^ n * A from
      (map_pow (MulAut.conj A⁻¹) (E j) n).symm.trans (by simp)]
    rw [← r]
    group
  · intro e
    exact ⟨⟨0,by rw [e,pow_zero]⟩,⟨0,by rw [e,pow_zero,mul_one,mul_inv_cancel]⟩⟩

/-- A mixed test. Both short lifts centralize the long fifth exactly on the finite branch. -/
theorem mixed :
    Commute (V j) (L j ^ 5) ∧ Commute (cj (V j) (Y A)) (L j ^ 5) ↔ Finite T := by
  constructor
  · rintro ⟨h,t⟩
    by_contra hi
    obtain ⟨m,hm⟩ := (centers j hi _).1.mp h
    obtain ⟨n,hn⟩ := (centers j hi _).1.mp t
    have e : (V j).g = E j := by
      change π T (cm (Y A) (cj (Y A) _)) = _
      simp only [cm,cj,map_inv,map_mul]
      rfl
    have f : (cj (V j) (Y A)).g = cj (E j) A := by
      rw [cj,mul_g,mul_g,e]
      rfl
    rw [e] at hm
    rw [f] at hn
    have c : Commute (E j) (cj (E j) A) := by
      rw [hn,hm]
      exact (Commute.refl _).pow_pow _ _
    have g := Fibonacci.finite_pair (twistGroup_five j) c
    have r := (row_pair (twistGroup_five j) A S).mp
      ((Single.adjacent (twistGroup_five j) _ _).mpr g)
    rw [twistGroup_generated] at r
    exact hi (Finite.of_surjective (⊤ : Subgroup T).subtype
      (fun z => ⟨⟨z,mem_top z⟩,rfl⟩))
  · intro fin
    have h := (both j).1.mpr ((both j).2.mpr ((twistGroup_finiteness_equiv j).1.mp fin))
    rw [h]
    exact ⟨Commute.one_right _,Commute.one_right _⟩

#print axioms row_pair
#print axioms disjoint
#print axioms two_lines
#print axioms mixed
end
end Fifth.Transfer
