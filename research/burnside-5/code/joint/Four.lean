-- codex-8e3d, #82. No restricted bound needed.
import Burnside5.Core.Single
import Burnside5.Core.FC

/-! In a pair of exponent dividing five, the common centralizer of
P and P^g vanishes modulo the FC-centre. Use this twice to separate
inputs with four evaluations of one commutator function. -/

namespace Burnside5.Burnside.Window
open Subgroup Residual
variable {G : Type} [Group G] {P g : G}

def f (P w : G) := cm P (cj P w)

private theorem rigid_pair (five : Five G) (gen : closure ({P,g} : Set G) = ⊤)
    (rigid : Recover.Rigid G) {z : G} (h : Commute z P) (h' : Commute z (cj P g)) :
    z = 1 := by
  obtain ⟨L,_,fi,m⟩ := Triple.central_core five gen h h'
  exact rigid L z fun b hb => cm_eq_one_iff.mpr (mem_centralizer_iff.mp m b hb)

private theorem cancel (P k l : G) (e : cj P k = cj P l) : Commute (k*l⁻¹) P := by
  change _ * _ = _ * _
  calc
    _ = k * cj P l * l⁻¹ := by unfold cj; group
    _ = _ := by rw [← e]; unfold cj; group

/-- The state before taking the output. -/
def defect (P w : G) := cj P w * P⁻¹

theorem update (P w t : G) :
    defect P (w*t) = t⁻¹ * defect P w * cj t P⁻¹ := by
  unfold defect cj
  group

theorem output (P w : G) : f P w = cj (cm P (defect P w)) P := by
  unfold f cm defect cj
  group

/-- A common suffix rotates the centralizer tested by a collision. -/
theorem append (P w v t : G) :
    f P (w*t) = f P (v*t) ↔
      Commute (defect P w * (defect P v)⁻¹) (cj P t⁻¹) := by
  have e : cj P (w*t) * (cj P (v*t))⁻¹ =
      cj (defect P w * (defect P v)⁻¹) t := by unfold defect cj; group
  constructor
  · intro h
    have hc := cancel P (cj P (w*t)) (cj P (v*t)) (mul_left_cancel h)
    rw [e] at hc
    have a := Triangle.cj_comm hc t⁻¹
    rwa [show ∀ x : G, cj (cj x t) t⁻¹ = x by intro x; unfold cj; group] at a
  · intro h
    have hc := Triangle.cj_comm h t
    rw [show cj (cj P t⁻¹) t = P by unfold cj; group, ← e] at hc
    unfold f cm
    congr 1
    generalize cj P (w*t) = a, cj P (v*t) = b at *
    calc
      _ = a⁻¹ * (P * (a*b⁻¹)) * b := by unfold cj; group
      _ = _ := by rw [← hc.eq]; unfold cj; group

private theorem row (five : Five G) (gen : closure ({P,g} : Set G) = ⊤)
    (rigid : Recover.Rigid G) {a b : G}
    (h : f P a = f P b) (h' : f P (a*g⁻¹) = f P (b*g⁻¹)) :
    cj P a = cj P b := by
  have one : ∀ s t, f P s = f P t → Commute (cj P s * (cj P t)⁻¹) P :=
    fun s t e => cancel _ _ _ (mul_left_cancel e)
  apply mul_inv_eq_one.mp
  apply rigid_pair five gen rigid (one _ _ h)
  have he := Triangle.cj_comm (one _ _ h') g
  rwa [show cj (cj P (a*g⁻¹) * (cj P (b*g⁻¹))⁻¹) g = cj P a * (cj P b)⁻¹ by
    unfold cj; group] at he

/-- In a group with trivial FC-centre the four outputs recover the input. -/
theorem distinguish (five : Five G) (gen : closure ({P,g} : Set G) = ⊤)
    (rigid : Recover.Rigid G) {w v : G}
    (e₀ : f P w = f P v)
    (e₁ : f P (w*g⁻¹) = f P (v*g⁻¹))
    (e₂ : f P (g*w) = f P (g*v))
    (e₃ : f P (g*w*g⁻¹) = f P (g*v*g⁻¹)) : w = v := by
  have left := row five gen rigid e₀ e₁
  have right := row five gen rigid e₂ e₃
  have assoc (t : G) : cj P (g*t) = cj (cj P g) t := by unfold cj; group
  rw [assoc,assoc] at right
  exact mul_inv_eq_one.mp (rigid_pair five gen rigid (cancel _ _ _ left) (cancel _ _ _ right))

/-- For an arbitrary pair, pass to the quotient by the FC-centre. -/
theorem four (five : Five G) (gen : closure ({P,g} : Set G) = ⊤) {w v : G}
    (e₀ : f P w = f P v)
    (e₁ : f P (w*g⁻¹) = f P (v*g⁻¹))
    (e₂ : f P (g*w) = f P (g*v))
    (e₃ : f P (g*w*g⁻¹) = f P (g*v*g⁻¹)) :
    QuotientGroup.mk' (FC.radical G) w = QuotientGroup.mk' (FC.radical G) v := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  let q := QuotientGroup.mk' (FC.radical G)
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  apply distinguish (five_of_surjective five q sur) (generated_of_surjective gen q sur)
    (FC.rigid five)
  · simpa only [f,cm,cj,map_inv,map_mul] using congrArg q e₀
  · simpa only [f,cm,cj,map_inv,map_mul] using congrArg q e₁
  · simpa only [f,cm,cj,map_inv,map_mul] using congrArg q e₂
  · simpa only [f,cm,cj,map_inv,map_mul] using congrArg q e₃

/-- Four entries already control the image of any sample in the FC quotient.
For a signed ball on g and g^P, radius r+2 covers all four inputs. -/
theorem size (five : Five G) (gen : closure ({P,g} : Set G) = ⊤)
    (X O : Set G) (fin : O.Finite)
    (bound : ∀ w ∈ X, f P w ∈ O ∧ f P (w*g⁻¹) ∈ O ∧
      f P (g*w) ∈ O ∧ f P (g*w*g⁻¹) ∈ O) :
    ((QuotientGroup.mk' (FC.radical G)) '' X).Finite ∧
      Nat.card ↥((QuotientGroup.mk' (FC.radical G)) '' X) ≤ Nat.card O ^ 4 := by
  let q := QuotientGroup.mk' (FC.radical G)
  have pick : ∀ z : q '' X, ∃ w ∈ X, q w = z.val := fun z => z.property
  choose w hw he using pick
  let tag (z : q '' X) : O × O × O × O :=
    let b := bound (w z) (hw z)
    (⟨_,b.1⟩,⟨_,b.2.1⟩,⟨_,b.2.2.1⟩,⟨_,b.2.2.2⟩)
  have inj : Function.Injective tag := by
    intro z t ht
    apply Subtype.ext
    rw [← he z, ← he t]
    apply four five gen
    · exact congrArg (fun u => u.1.val) ht
    · exact congrArg (fun u => u.2.1.val) ht
    · exact congrArg (fun u => u.2.2.1.val) ht
    · exact congrArg (fun u => u.2.2.2.val) ht
  have : Finite O := fin.to_subtype
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective _ inj),?_⟩
  simpa only [Nat.card_prod,pow_succ,pow_zero,one_mul,mul_assoc] using
    Nat.card_le_card_of_injective tag inj

/-- Finiteness of the output set just on the adjacent subgroup suffices. -/
theorem finite_iff (five : Five G) (gen : closure ({P,g} : Set G) = ⊤) :
    Finite G ↔ (f P '' (closure ({g,cj g P} : Set G) : Set G)).Finite := by
  refine ⟨fun _ => Set.toFinite _,fun fin => ?_⟩
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  let D := closure ({g,cj g P} : Set G)
  have hg : g ∈ D := subset_closure (by simp)
  have s := size five gen (D : Set G) _ fin (fun w hw =>
    ⟨⟨w,hw,rfl⟩,⟨_,D.mul_mem hw (D.inv_mem hg),rfl⟩,⟨_,D.mul_mem hg hw,rfl⟩,
      ⟨_,D.mul_mem (D.mul_mem hg hw) (D.inv_mem hg),rfl⟩⟩)
  let q := QuotientGroup.mk' (FC.radical G)
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have small : Finite (D.map q) := s.1.to_subtype
  have eq : D.map q = closure ({q g,cj (q g) (q P)} : Set _) := by
    unfold D
    rw [MonoidHom.map_closure,Set.image_pair]
    simp only [cj,map_mul,map_inv]
  rw [eq] at small
  have all := (Single.adjacent (five_of_surjective five q sur) (q g) (q P)).mp small
  rw [Set.pair_comm,generated_of_surjective gen q sur] at all
  have : Finite (G ⧸ FC.radical G) :=
    Finite.of_surjective (⊤ : Subgroup (G ⧸ FC.radical G)).subtype
      (fun a => ⟨⟨a,mem_top _⟩,rfl⟩)
  apply FC.finite_of_trivial
  intro a
  apply FC.rigid five ⊥ a
  intro b hb
  rw [mem_bot.mp hb]
  simp [cm,cj]

end Burnside5.Burnside.Window

#print axioms Burnside5.Burnside.Window.distinguish
#print axioms Burnside5.Burnside.Window.four
#print axioms Burnside5.Burnside.Window.size
#print axioms Burnside5.Burnside.Window.finite_iff
#print axioms Burnside5.Burnside.Window.update
#print axioms Burnside5.Burnside.Window.output
#print axioms Burnside5.Burnside.Window.append
