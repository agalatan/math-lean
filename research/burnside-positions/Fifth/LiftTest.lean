-- codex-2f29. What is lost if one drops full centrality?
import CentralPowers
import CycleTest

namespace Burnside5.Burnside.Cycles
open Subgroup Free
noncomputable section
variable {G : Type} [Group G]

def step (a : G) (f : G → Bit) : Equiv.Perm (G × Bit) where
  toFun p := (p.1 * a, p.2 + f p.1)
  invFun p := (p.1 * a⁻¹, p.2 - f (p.1*a⁻¹))
  left_inv := by rintro ⟨g,i⟩; simp
  right_inv := by rintro ⟨g,i⟩; simp

def flipBit (G : Type) [Group G] := step (1 : G) (fun _ => 1)

theorem stepFive (law : Five G) (a : G) (f : G → Bit) (g : G) (i : Bit) :
    (step a f ^ 5) (g,i) = (g,i + cycle a f g) := by
  have act (g : G) (i : Bit) : step a f (g,i) = (g*a,i+f g) := rfl
  rw [show (5:ℕ) = 4+1 from rfl,pow_succ,pow_succ,pow_succ,pow_succ,pow_one]
  simp only [Equiv.Perm.mul_apply,act,cycle]
  simp only [mul_assoc,← pow_succ,← sq,add_assoc]
  rw [show (2+(1+(1+1)):ℕ) = 5 from rfl,law a,mul_one]
  rfl

theorem compose (a b : G) (f : G → Bit) :
    step (a⁻¹*b) (fun _ => 0) * step a f = step b f := by
  apply Equiv.ext
  rintro ⟨g,i⟩
  change (g*a*(a⁻¹*b),i+f g+0) = (g*b,i+f g)
  rw [mul_assoc,mul_inv_cancel_left,add_zero]

def Lift (a b : G) (f : G → Bit) : Prop :=
  (step a f)^5 = 1 ∧ (step (a⁻¹*b) (fun _ => 0))^5 = 1 ∧
  (step (a⁻¹*b) (fun _ => 0) * step a f)^5 = flipBit G

theorem liftEquiv (law : Five G) (a b : G) : Coloring a b ↔ ∃ f, Lift a b f := by
  constructor
  · rintro ⟨f,h,k⟩
    refine ⟨f,?_,?_,?_⟩
    · apply Equiv.ext
      rintro ⟨g,i⟩
      rw [stepFive law,h,add_zero]
      rfl
    · apply Equiv.ext
      rintro ⟨g,i⟩
      rw [stepFive law]
      simp [cycle]
    · rw [compose]
      apply Equiv.ext
      rintro ⟨g,i⟩
      rw [stepFive law,k]
      change (_,_) = (g*1,i+1)
      rw [mul_one]
  · rintro ⟨f,h,_,k⟩
    rw [compose] at k
    refine ⟨f,fun g => ?_,fun g => ?_⟩
    · have u := stepFive law a f g 0
      rw [h,zero_add] at u
      exact congrArg Prod.snd u.symm
    · have u := stepFive law b f g 0
      rw [k,zero_add] at u
      exact (congrArg Prod.snd u.symm).trans (zero_add _)

theorem flipOrder : flipBit G ^ 2 = 1 ∧ flipBit G ≠ 1 := by
  constructor
  · apply Equiv.ext
    rintro ⟨g,i⟩
    rw [sq]
    change (g*1*1,i+1+1) = (g,i)
    rw [mul_one,mul_one,add_assoc,show (1:Bit)+1 = 0 by decide,add_zero]
  · intro h
    have e := DFunLike.congr_fun h (1,0)
    have k : (0:Bit)+1 = 0 := congrArg Prod.snd e
    exact one_ne_zero ((zero_add _).symm.trans k)

def liftedGroup (a b : G) (f : G → Bit) :=
  closure ({step (a⁻¹*b) (fun _ => 0),step a f} : Set (Equiv.Perm (G × Bit)))

theorem mustVary {a b : G} {f : G → Bit} (h : Lift a b f) :
    ∃ u v : liftedGroup a b f, ¬ Commute (u^5) v := by
  by_contra! cent
  let L := liftedGroup a b f
  let u : L := ⟨step (a⁻¹*b) (fun _ => 0),subset_closure (Set.mem_insert _ _)⟩
  let v : L := ⟨step a f,subset_closure (by simp)⟩
  have bnd := congrArg L.subtype (Fifth.power625 cent u v)
  rw [map_pow,map_mul,map_mul,map_pow,map_pow,
    show (625:ℕ) = 5 * 125 from rfl,pow_mul,pow_mul,pow_mul] at bnd
  change ((step (a⁻¹*b) (fun _ => 0) * step a f)^5)^125 =
    ((step (a⁻¹*b) (fun _ => 0))^5)^125 * ((step a f)^5)^125 at bnd
  rw [h.2.2,h.2.1,h.1,one_pow,one_mul,show (125:ℕ) = 2*62+1 from rfl,
    pow_succ,pow_mul,flipOrder.1,one_pow,one_mul] at bnd
  exact flipOrder.2 bnd

theorem burnsideLift : ¬ Finite B ↔ ∃ f, Lift x y f :=
  burnside.trans (liftEquiv five x y)

end
#print axioms stepFive
#print axioms compose
#print axioms liftEquiv
#print axioms flipOrder
#print axioms mustVary
#print axioms burnsideLift
end Burnside5.Burnside.Cycles
