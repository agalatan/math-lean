-- Collisions.lean
import Burnside.Short

open Burnside Subgroup
namespace Collisions
variable {G : Type*} [Group G]

def W (u t : G) (i : ℕ) := t^i * u * (t^i)⁻¹ * (t^i)⁻¹ * u * t^i

def side (u a c : G) := c⁻¹ * u * a⁻¹

theorem factor (u t : G) (i j : ℕ) :
    W u t i = t^i * t^j * (side u (t^i) (t^j) * side u (t^j) (t^i)) * (t^j*t^i) := by
  unfold W side
  group

theorem criterion (u t : G) (i j : ℕ) :
    W u t i = W u t j ↔
    Commute (side u (t^i) (t^j)) (cj (side u (t^i) (t^j)) ((t^j)⁻¹*t^i)) := by
  have H := ((Commute.refl t).pow_left i).pow_right j
  have E (a c : G) (e : Commute a c) :
      cj (side u a c) (c⁻¹*a) = side u c a := by
    unfold cj side
    calc
      _ = a⁻¹ * u * (a⁻¹*c⁻¹) * a := by group
      _ = _ := by rw [e.inv_left.inv_right.eq]; group
  rw [E _ _ H, factor u t i j, factor u t j i,H.eq,mul_right_cancel_iff,mul_left_cancel_iff]
  rfl

theorem mod_power (h : Five G) (t : G) (n : ℕ) : t^(n%5) = t^n := by
  calc
    _ = t^(n%5) * (t^5)^(n/5) := by rw [h,one_pow,mul_one]
    _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

theorem recover (h : Five G) (t : G) {i j : Fin 5} (d : i ≠ j) :
    ∃ k : ℕ, ((t^j.val)⁻¹*t^i.val)^k=t := by
  have tab : ∀ i j : Fin 5, i ≠ j → ∃ k : Fin 5,
      (i.val*k.val)%5=(1+j.val*k.val)%5 := by decide +kernel
  obtain ⟨k,e⟩ := tab i j d
  refine ⟨k.val,?_⟩
  have H := ((Commute.refl t).pow_left j.val).pow_right i.val
  rw [H.inv_left.mul_pow, inv_pow, ←pow_mul, ←pow_mul, ← mod_power h t (i.val*k.val),
    e,mod_power h,add_comm 1,pow_add,pow_one,inv_mul_cancel_left]

theorem finite_of_collision (h : Five G) (u t : G) {i j : Fin 5}
    (d : i ≠ j) (coll : W u t i.val = W u t j.val) :
    Finite (closure ({u,t} : Set G)) := by
  let p := side u (t^i.val) (t^j.val)
  let s := (t^j.val)⁻¹*t^i.val
  let H := closure ({p,s} : Set G)
  have f : Finite H := Fibonacci.finite_pair h ((criterion _ _ _ _).mp coll)
  obtain ⟨k,e⟩ := recover h t d
  have ht : t ∈ H := by
    have e' : s^k=t := e
    exact e' ▸ H.pow_mem (show s ∈ H from subset_closure (by simp)) k
  have hp : p ∈ H := subset_closure (by simp)
  have hu : u ∈ H := by
    have e' : t^j.val * p * t^i.val = u := by unfold p side; group
    rw [←e']
    exact H.mul_mem (H.mul_mem (H.pow_mem ht _) hp) (H.pow_mem ht _)
  have sub : closure ({u,t} : Set G) ≤ H :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hu,ht⟩)
  exact Finite.of_injective _ (Subgroup.inclusion_injective sub)

theorem four (h : Five G) (t : G) : t^4=t⁻¹ := by
  apply mul_right_cancel (b:=t)
  rw [←pow_succ, h, inv_mul_cancel]

theorem reversed (h : Five G) (u t : G) :
    W u t 1 = cj u t⁻¹ * cj u t ∧ W u t 4 = cj u t * cj u t⁻¹ := by
  unfold W cj
  rw [four h, pow_one]
  constructor <;> group

theorem swap (h : Five G) (u t : G) (adj : Commute u (cj u t)) :
    W u t 1 = W u t 4 := by
  have E := isMulCommutative_iff.mp (Fibonacci.commuting_row h adj)
    (⟨cj u t⁻¹, by rw [← four h]; exact subset_closure (by simp [Normalizer.e])⟩ : Normalizer.N t u)
    ⟨cj u t, subset_closure (by simp [Normalizer.b])⟩
  rw [(reversed h u t).1,(reversed h u t).2]
  exact congrArg Subtype.val E

theorem opposite_aux (h : Five G) (a b : G) :
    Finite (closure ({a*b,b*a} : Set G)) ↔ Finite (closure ({a,b} : Set G)) := by
  have e : closure ({a*b,a} : Set G) = closure ({a,b} : Set G) := by
    apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
    · exact ⟨mul_mem (subset_closure (by simp)) (subset_closure (by simp)),subset_closure (by simp)⟩
    · have ha : a ∈ closure ({a*b,a} : Set G) := subset_closure (by simp)
      have hab : a*b ∈ closure ({a*b,a} : Set G) := subset_closure (by simp)
      exact ⟨ha, by simpa using mul_mem (inv_mem ha) hab⟩
  rw [show b*a = cj (a*b) a by unfold cj; group, Single.adjacent h, e]

theorem opposite (h : Five G) (u t : G) :
    Finite (closure ({W u t 1, W u t 4} : Set G)) ↔ Finite (closure ({u,t} : Set G)) := by
  rw [(reversed h u t).1,(reversed h u t).2,opposite_aux h]
  have e : cj u t = cj (cj u t⁻¹) (t^2) := by unfold cj; group
  rw [e, Single.adjacent h]
  have r : (t^2)^3=t := by rw [←pow_mul, show (2:ℕ)*3=5+1 by rfl, pow_succ, h, one_mul]
  have eq : closure ({cj u t⁻¹, t^2} : Set G) = closure ({u,t} : Set G) := by
    apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
    · have hu : u ∈ closure ({u,t} : Set G) := subset_closure (by simp)
      have ht : t ∈ closure ({u,t} : Set G) := subset_closure (by simp)
      exact ⟨mul_mem (mul_mem (inv_mem (inv_mem ht)) hu) (inv_mem ht),pow_mem ht 2⟩
    · have ha : cj u t⁻¹ ∈ closure ({cj u t⁻¹,t^2} : Set G) := subset_closure (by simp)
      have hb : t^2 ∈ closure ({cj u t⁻¹,t^2} : Set G) := subset_closure (by simp)
      have ht := pow_mem hb 3
      rw [r] at ht
      refine ⟨?_,ht⟩
      have hh := mul_mem (mul_mem (inv_mem ht) ha) ht
      rwa [show t⁻¹*cj u t⁻¹*t=u by unfold cj; group] at hh
  rw [eq]

theorem engel_test {H : Type} [Group H] (h : Five H) (t y : H) :
    Finite (closure ({t,y} : Set H)) ↔
      ¬Function.Injective (fun i : Fin 5 => W (Engel.seq y t 3) t i.val) := by
  constructor
  · intro f
    have Hc := (Short.commutator_iff h t y).mp f
    let u := Engel.seq y t 3
    have adj : Commute u (cj u t) := by
      change Commute u (u⁻¹ * cj u t) at Hc
      simpa using (Commute.refl u).mul_right Hc
    intro inj
    exact (by decide : (1:Fin 5) ≠ 4) (inj (a₁:=1) (a₂:=4) (swap h u t adj))
  · intro Hn
    rw [Set.pair_comm, ← Engel.iterate h y t 3]
    by_contra nf
    apply Hn
    intro i j e
    by_contra ne
    exact nf (finite_of_collision h _ _ ne e)

#print axioms finite_of_collision
#print axioms opposite
#print axioms engel_test
end Collisions
