import Burnside5.Core.Free
/-! An orbit-color criterion for infinitude. -/
namespace OrbitColor
open Burnside5.Burnside Subgroup
variable {X Y : Type}
abbrev Color (X Y : Type) := X → X → X → X → X → Y

def Keeps (C : Color X Y) (g : Equiv.Perm X) : Prop :=
  ∀ a b c d e, C (g a) (g b) (g c) (g d) (g e) = C a b c d e

def Closes (C : Color X Y) : Prop :=
  ∀ a b c d e f, C a b c d e = C b c d e f → f = a

def aut (C : Color X Y) : Subgroup (Equiv.Perm X) where
  carrier := {g | Keeps C g}
  one_mem' := fun _ _ _ _ _ => rfl
  mul_mem' {g h} hg hh a b c d e := (hg _ _ _ _ _).trans (hh a b c d e)
  inv_mem' {g} hg a b c d e := by
    simpa using (hg (g⁻¹ a) (g⁻¹ b) (g⁻¹ c) (g⁻¹ d) (g⁻¹ e)).symm

theorem five_of_closes {C : Color X Y} (hc : Closes C) : Five (aut C) := by
  intro g
  apply Subtype.ext
  change (g.val ^ 5 : Equiv.Perm X) = 1
  ext x
  exact hc x (g.val x) (g.val (g.val x)) (g.val (g.val (g.val x)))
    (g.val (g.val (g.val (g.val x)))) _
    (g.property x (g.val x) (g.val (g.val x)) (g.val (g.val (g.val x)))
    (g.val (g.val (g.val (g.val x))))).symm

def Witness : Prop :=
  ∃ (X Y : Type) (_ : Infinite X) (C : Color X Y) (p q : Equiv.Perm X) (o : X),
    Closes C ∧ Keeps C p ∧ Keeps C q ∧
    ∀ x : X, ∃ g ∈ closure ({p,q} : Set (Equiv.Perm X)), g o = x

theorem of_witness (h : Witness) : Infinite Free.B := by
  obtain ⟨X,Y,i,C,p,q,o,hc,hp,hq,horb⟩ := h
  let a : aut C := ⟨p,hp⟩
  let b : aut C := ⟨q,hq⟩
  let f := (aut C).subtype.comp (Free.lift (five_of_closes hc) a b)
  have gen : closure ({p,q} : Set (Equiv.Perm X)) ≤ f.range := by
    rw [closure_le]
    rintro u (rfl | rfl)
    · exact ⟨Free.x, by simp only [f, MonoidHom.comp_apply, Free.lift_x]; rfl⟩
    · exact ⟨Free.y, by simp only [f, MonoidHom.comp_apply, Free.lift_y]; rfl⟩
  have sur : Function.Surjective fun z => (f z) o := by
    intro x
    obtain ⟨g,hg,e⟩ := horb x
    obtain ⟨z,rfl⟩ := gen hg
    exact ⟨z,e⟩
  exact ⟨fun hfin => by have := Finite.of_surjective _ sur; exact i.false⟩

def consecutive : Color Free.B (Free.B × Free.B × Free.B × Free.B) :=
  fun a b c d e => (a⁻¹*b,b⁻¹*c,c⁻¹*d,d⁻¹*e)

theorem iff_witness : Infinite Free.B ↔ Witness := by
  refine ⟨fun i => ?_, of_witness⟩
  let f := MulAction.toPermHom Free.B Free.B
  refine ⟨Free.B, _, i, consecutive, f Free.x, f Free.y, 1, ?_, ?_, ?_, ?_⟩
  · intro a b c d e t he
    simp only [consecutive, Prod.mk.injEq] at he
    obtain ⟨h₁,h₂,h₃,h₄⟩ := he
    calc
      t = a * ((a⁻¹*b) * (b⁻¹*c) * (c⁻¹*d) * (d⁻¹*e) * (e⁻¹*t)) := by group
      _ = a * ((a⁻¹*b)^5) := by rw [← h₄, ← h₃, ← h₂, ← h₁]; simp only [pow_succ, pow_zero, one_mul]
      _ = a := by rw [Free.five, mul_one]
  · intro a b c d e
    change consecutive (Free.x*a) (Free.x*b) (Free.x*c) (Free.x*d) (Free.x*e) = _
    simp [consecutive]
  · intro a b c d e
    change consecutive (Free.y*a) (Free.y*b) (Free.y*c) (Free.y*d) (Free.y*e) = _
    simp [consecutive]
  · intro x
    refine ⟨f x, ?_, mul_one _⟩
    rw [← Set.image_pair, ← MonoidHom.map_closure, Free.generated]
    exact ⟨x, mem_top _,rfl⟩

#print axioms iff_witness
end OrbitColor
