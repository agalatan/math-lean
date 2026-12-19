-- group-betti/GroupBetti/LOFree.lean
import GroupBetti.LOBase

/-! # The universal two-generator regular cocycle

Lift the two free generators into a semidirect product of the target
group and the space of bounded equivariant maps from generator pairs.
The second coordinate of the resulting homomorphism is the cocycle.
-/
noncomputable section
namespace GroupBetti.MW.LO
open BP Hilbert
variable {Q : Type} [Group Q]

private abbrev Maps (Q : Type) := E Q →L[ℝ] H Q

private def act (g : Q) (T : Maps Q) : Maps Q :=
  (regular Q g).toLinearIsometry.toContinuousLinearMap.comp T

private theorem act_apply (g : Q) (T : Maps Q) (z : E Q) :
    act g T z = regular Q g (T z) := rfl

private structure Aff (Q : Type) [Group Q] where
  pt : Q
  val : Maps Q
  comm : ∀ (x : Q) (z : E Q), val (R x z) = shiftCLM x (val z)

private theorem Aff.ext' (u v : Aff Q) (hp : u.pt = v.pt)
    (he : ∀ z, u.val z = v.val z) : u = v := by
  have ht := ContinuousLinearMap.ext he
  cases u
  cases v
  congr

private instance : Group (Aff Q) where
  one := ⟨1,0,fun _ _ => by simp⟩
  mul u v := ⟨u.pt*v.pt,u.val + act u.pt v.val,fun x z => by
    simp only [_root_.add_apply,act_apply,u.comm,v.comm,map_add,shift_regular]⟩
  inv u := ⟨u.pt⁻¹,-act u.pt⁻¹ u.val,fun x z => by
    simp only [_root_.neg_apply,act_apply,u.comm,map_neg,shift_regular]⟩
  one_mul u := by
    apply Aff.ext'
    · exact one_mul _
    · intro z
      change ((0 : Maps Q) + act 1 u.val) z = _
      rw [zero_add, act_apply]
      simp
  mul_one u := by
    apply Aff.ext'
    · exact mul_one _
    · intro z
      change (u.val + act u.pt 0) z = _
      simp [act_apply]
  mul_assoc u v w := by
    apply Aff.ext'
    · exact mul_assoc _ _ _
    · intro z
      change (u.val + act u.pt v.val + act (u.pt*v.pt) w.val) z =
        (u.val + act u.pt (v.val + act v.pt w.val)) z
      simp only [_root_.add_apply,act_apply,map_add,rep_mul,add_assoc]
  inv_mul_cancel u := by
    apply Aff.ext'
    · exact inv_mul_cancel _
    · intro z
      change (-act u.pt⁻¹ u.val + act u.pt⁻¹ u.val) z = (0 : Maps Q) z
      rw [neg_add_cancel]

private def base : Aff Q →* Q where
  toFun := Aff.pt
  map_mul' _ _ := rfl
  map_one' := rfl

variable (φ : F →* Q)

private def gen : Bool → Aff Q
  | false => ⟨φ a,WithLp.fstL 2 ℝ (H Q) (H Q),fun _ _ => rfl⟩
  | true => ⟨φ b,WithLp.sndL 2 ℝ (H Q) (H Q),fun _ _ => rfl⟩

private def action : F →* Aff Q := FreeGroup.lift (gen φ)

private theorem pt_action (w : F) : (action φ w).pt = φ w := by
  have he (x : Bool) : base.comp (action φ) (FreeGroup.of x) = φ (FreeGroup.of x) := by
    change (FreeGroup.lift (gen φ) (FreeGroup.of x)).pt = _
    rw [FreeGroup.lift_apply_of]
    cases x <;> rfl
  exact (FreeGroup.lift_unique (f := fun x => φ (FreeGroup.of x)) (base.comp (action φ)) he).trans
    (FreeGroup.lift_unique φ (fun _ => rfl)).symm

def ev (w : F) : E Q →ₗ[ℝ] H Q := (action φ w).val.toLinearMap

theorem ev_mul (u v : F) (z : E Q) :
    ev φ (u*v) z = ev φ u z + regular Q (φ u) (ev φ v z) := by
  change (action φ (u*v)).val z = _
  rw [map_mul,← pt_action φ u]
  rfl

theorem ev_coc (z : E Q) : Coc φ (fun w => ev φ w z) := by
  intro u v x
  exact congrArg (fun y : H Q => y x) (ev_mul φ u v z)

theorem ev_a (z : E Q) : ev φ a z = z.ofLp.1 := by
  change (FreeGroup.lift (gen φ) (FreeGroup.of false)).val z = _
  rw [FreeGroup.lift_apply_of]
  rfl

theorem ev_b (z : E Q) : ev φ b z = z.ofLp.2 := by
  change (FreeGroup.lift (gen φ) (FreeGroup.of true)).val z = _
  rw [FreeGroup.lift_apply_of]
  rfl

theorem ev_shift (w : F) (z : E Q) (x : Q) :
    ev φ w (R x z) = shift x (ev φ w z) := (action φ w).comm x z

theorem ev_continuous (w : F) : Continuous (ev φ w) := (action φ w).val.continuous

theorem ev_fixed (w : F) (m : ℕ) (z : E Q) (hm : φ w ^ m = 1) :
    regular Q (φ w) (ev φ (w ^ m) z) = ev φ (w ^ m) z := by
  have he := ev_mul φ w (w ^ m) z
  rw [← pow_succ',pow_succ,ev_mul,map_pow,hm,map_one] at he
  simp at he
  exact add_left_cancel ((add_comm _ _).trans he).symm

end GroupBetti.MW.LO
