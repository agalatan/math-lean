-- PalindromeStep.lean
import Collisions
import PalTable
open Burnside Subgroup
namespace PalindromeStep
variable {G : Type*} [Group G]
def pal (x t : G) := (x * cj x t)^2 * x
def defect (y t : G) := pal (cm y t) t
def midpoint (a b : G) := a * (a⁻¹*b)^3

theorem square (h : Five G) (x : G) : (x^2)^3=x := by
  rw [←pow_mul, show (2:ℕ)*3=5+1 by rfl, pow_succ, h, one_mul]

theorem mid_form (h : Five G) (y t : G) :
    defect y t = (midpoint y (cj y (t^2)))⁻¹ * cj y t := by
  have E (w : G) : (w^3)⁻¹=w^2 := by
    symm; rw [←mul_eq_one_iff_eq_inv,←pow_add]; exact h w
  unfold defect pal cm midpoint
  rw [mul_inv_rev,E]
  unfold cj
  simp only [pow_two]
  group

theorem pal_finite (h : Five G) (x t : G) :
    Finite (closure ({pal x t,t} : Set G)) ↔ Finite (closure ({x,t} : Set G)) := by
  let m := pal x t
  let r := ((x * cj x t)^2)⁻¹
  let q := t * m⁻¹
  have rx : r*m=x := by unfold r m pal; group
  have r2 : r^2=x*cj x t := by
    unfold r
    rw [inv_pow, ←pow_mul, Collisions.four h, inv_inv]
  have qr : cj q r=m*t := by
    have e : r*m*t=q*r := by
      calc
        r*m*t = x*t := by rw [rx]
        _ = t*x⁻¹*r^2 := by rw [r2,cj]; group
        _ = q*r := by unfold q; rw [←rx]; group
    unfold cj
    rw [mul_assoc, ← e]; group
  have recov (H : Subgroup G) (a : q ∈ H) (b : cj q r ∈ H) : t ∈ H ∧ m ∈ H := by
    have t2 := H.mul_mem a b
    rw [qr,show q*(m*t)=t^2 by unfold q; rw [pow_two]; group] at t2
    have ht := H.pow_mem t2 3
    rw [square h] at ht
    have hm := H.mul_mem (H.inv_mem a) ht
    rw [show q⁻¹*t=m by unfold q; group] at hm
    exact ⟨ht,hm⟩
  have e1 : closure ({m,t} : Set G) = closure ({q,cj q r} : Set G) := by
    apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
    · exact (recov _ (subset_closure (by simp)) (subset_closure (by simp))).symm
    · let H := closure ({m,t} : Set G)
      have hm : m ∈ H := subset_closure (by simp)
      have ht : t ∈ H := subset_closure (by simp)
      rw [qr]
      exact ⟨H.mul_mem ht (H.inv_mem hm),H.mul_mem hm ht⟩
  have e2 : closure ({q,r} : Set G) = closure ({x,t} : Set G) := by
    apply le_antisymm <;> apply (closure_le _).mpr <;> apply Set.pair_subset_iff.mpr
    · let H := closure ({x,t} : Set G)
      have hx : x ∈ H := subset_closure (by simp)
      have ht : t ∈ H := subset_closure (by simp)
      have ha : cj x t ∈ H := H.mul_mem (H.mul_mem (H.inv_mem ht) hx) ht
      have hb := H.pow_mem (H.mul_mem hx ha) 2
      exact ⟨H.mul_mem ht (H.inv_mem (H.mul_mem hb hx)),H.inv_mem hb⟩
    · let H := closure ({q,r} : Set G)
      have a : q ∈ H := subset_closure (by simp)
      have b : r ∈ H := subset_closure (by simp)
      have rec' := recov H a (H.mul_mem (H.mul_mem (H.inv_mem b) a) b)
      exact ⟨by rw [←rx]; exact H.mul_mem b rec'.2,rec'.1⟩
  rw [e1,Single.adjacent h,e2]

theorem descent (h : Five G) (y t : G) :
    Finite (closure ({defect y t,t} : Set G)) ↔ Finite (closure ({y,t} : Set G)) :=
  (pal_finite h _ _).trans (Engel.step h y t)

theorem finite_if (h : Five G) {y t : G} (e : Engel.seq (defect y t) t 3 = 1) :
    Finite (closure ({y,t} : Set G)) :=
  (descent h y t).mp (Engel.finite_of_zero h e)


private theorem comm_pc {g : ℕ → G} (h : Five G) (m : PC.Matches g PC.entry)
    (u v : PC.W) (e : PC.pcMul u [1] = 1 :: PC.pcMul u v) :
    cm (PC.value g u) (g 1) = PC.value g v := by
  have he := congrArg (PC.value g) e
  have one : PC.value g [1] = g 1 := by simp [PC.value]
  rw [PC.vcons,PC.pcMul_ok h m,PC.pcMul_ok h m,one] at he
  unfold cm cj
  rw [mul_assoc (g 1)⁻¹,he]
  group

theorem on_finite {H : Type} [Group H] [Finite H] (h : Five H) (y t : H) :
    Engel.seq (defect y t) t 3 = 1 := by
  obtain ⟨g,rfl,rfl,_,_,m⟩ := PC.Good.of_finite PC.step H h t y
  obtain ⟨e1,e2,e3,e4,e5,e6⟩ := table
  have a : cm (g 2) (g 1) = g 3 := by
    rw [m 2 1 (by decide),e1]; simp [PC.value]
  have b : cj (g 3) (g 1) = g 3 * g 4 := by
    have e : cm (g 3) (g 1) = g 4 := by
      rw [m 3 1 (by decide),e2]; simp [PC.value]
    rw [← e,cm,mul_inv_cancel_left]
  have d : defect (g 2) (g 1) = PC.value g v0 := by
    rw [defect,pal,a,b,← e3,PC.pcMul_ok h m]
    simp only [PC.value,List.map_nil,List.prod_nil,List.map_cons,List.prod_cons,pow_two]
    group
  have last : cm (PC.value g v2) (g 1) = 1 := by
    have he := congrArg (PC.value g) e6
    have one : PC.value g [1] = g 1 := by simp [PC.value]
    rw [PC.vcons,PC.pcMul_ok h m,one] at he
    exact Triangle.cm_one_iff.mpr he
  simp only [d,Engel.seq,comm_pc h m _ _ e4,comm_pc h m _ _ e5,last]

theorem test {H : Type} [Group H] (h : Five H) (y t : H) :
    Finite (closure ({y,t} : Set H)) ↔ Engel.seq (defect y t) t 3 = 1 := by
  refine ⟨fun f => ?_,finite_if h⟩
  let A := closure ({y,t} : Set H)
  let a : A := ⟨y,subset_closure (by simp)⟩
  let b : A := ⟨t,subset_closure (by simp)⟩
  have ha : Five A := fun g => Subtype.ext (h g.val)
  have e := congrArg A.subtype (on_finite ha a b)
  rw [Engel.naturality,map_one] at e
  simp only [defect,pal,cm,cj,map_mul,map_inv,map_pow] at e
  exact e

theorem pal_one (h : Five G) (x t : G) : pal x t = 1 ↔ cj x t = x := by
  constructor
  · intro e
    have eq : (x*cj x t)^2 = x⁻¹ := eq_inv_of_mul_eq_one_left e
    have ev := congrArg (fun z : G => z^3) eq
    change ((x*cj x t)^2)^3 = (x⁻¹)^3 at ev
    rw [square h,inv_pow, show (x^3)⁻¹=x^2 by
      symm; rw [←mul_eq_one_iff_eq_inv,←pow_add]; exact h x,pow_two] at ev
    exact mul_left_cancel ev
  · intro e
    rw [pal,e,←pow_two,←pow_mul,←pow_succ]; exact h x

theorem three_pass {H : Type} [Group H] (h : Five H) (y t : H) :
    Finite (closure ({y,t} : Set H)) ↔ defect (cm (defect y t) t) t = 1 := by
  rw [test h]
  change cm (Engel.seq (defect y t) t 2) t = 1 ↔ pal (Engel.seq (defect y t) t 2) t = 1
  rw [pal_one h,cm,inv_mul_eq_one,eq_comm]

#print axioms three_pass
#print axioms pal_finite
#print axioms finite_if
#print axioms table
#print axioms test
end PalindromeStep
