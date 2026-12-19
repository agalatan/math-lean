-- burnside-5/Burnside5/Core/FirstResidual.lean
import Burnside5.Core.EdgeCollapse
import Burnside5.Core.FirstCoordinate
import Mathlib.GroupTheory.PGroup

namespace Burnside5.Burnside.FirstResidual
open Subgroup
variable {G : Type*} [Group G]

private theorem exchange {x y z : G} (e : x*y = z*(y*x)) (w : G) :
    x*(y*w) = z*(y*(x*w)) := by rw [← mul_assoc,e,mul_assoc,mul_assoc]

private theorem central_step {a b c d p q : G}
    (cp : p ∈ center G) (cq : q ∈ center G)
    (ab : a*b = p*(b*a)) (bc : b*c = p*(c*b)) (cd : c*d = p*(d*c))
    (ac : a*c = q*(c*a)) (bd : b*d = q*(d*b)) (da : d*a = q*(a*d))
    (rev : a*b*c*d = d*c*b*a)
    (law : b*b*d⁻¹*a*a = a*b*d⁻¹*a*b) : Commute a c := by
  have P (x y : G) : x*(p*y) = p*(x*y) := by
    rw [← mul_assoc,mem_center_iff.mp cp x,mul_assoc]
  have Q (x y : G) : x*(q*y) = q*(x*y) := by
    rw [← mul_assoc,mem_center_iff.mp cq x,mul_assoc]
  have acd : a*(c*d) = c*(d*a) := by rw [exchange ac,da,Q]
  have ad : a*d⁻¹ = q*(d⁻¹*a) := by
    apply mul_left_cancel (a := d)
    rw [Q,mul_inv_cancel_left,← mul_assoc,da,mul_assoc,mul_inv_cancel_right]
  have db : d⁻¹*b = q*(b*d⁻¹) := by
    apply mul_left_cancel (a := d)
    rw [Q,mul_inv_cancel_left,← mul_assoc d b]
    have w := congrArg (· * d⁻¹) bd
    simpa only [mul_assoc,mul_inv_cancel,mul_one] using w
  have norm : p*(p*(q*p)) = 1 := by
    simp only [mul_assoc] at rev
    rw [exchange ab,acd,exchange bc,exchange bd,Q c,exchange cd] at rev
    suffices p*(p*(q*p))*(d*(c*(b*a))) = 1*(d*(c*(b*a))) from mul_right_cancel this
    simpa only [one_mul,mul_assoc] using rev
  have extra : p*(q*(p*(p*q))) = 1 := by
    simp only [mul_assoc] at law
    rw [exchange ab,exchange ad,ab, P a,exchange ab, P d⁻¹,P d⁻¹,exchange db] at law
    rw [Q b,P b,P b,Q b] at law
    suffices p*(q*(p*(p*q)))*(b*(b*(d⁻¹*(a*a)))) = 1*(b*(b*(d⁻¹*(a*a)))) from
      mul_right_cancel this
    simpa only [one_mul,mul_assoc] using law.symm
  have e : q = 1 := by
    rw [P q,← mul_assoc q p q,← mul_assoc p (q*p) q,
        ← mul_assoc p (p*(q*p)) q,norm,one_mul] at extra
    exact extra
  rw [e,one_mul] at ac
  exact ac

open FirstCoordinate
private theorem maps {D : Type*} [Group D] (f : G →* D) {a t : G} (H : Test a t) :
    Test (f a) (f t) := by
  simpa only [Test,Commute,SemiconjBy,cj,map_mul,map_inv,map_pow] using congrArg f H.eq

private theorem rotate {a b p : G} (cp : p ∈ center G) (eq : a*b = p*(b*a)) (x : G) :
    cj a x * cj b x = p*(cj b x * cj a x) := by
  have act (u v : G) : cj (u*v) x = cj u x * cj v x := by unfold cj; group
  have z : cj p x = p := by unfold cj; rw [mem_center_iff.mp cp x⁻¹,mul_assoc,inv_mul_cancel,mul_one]
  rw [← act,eq,act,z,act]

private theorem lift_center (h : Five G) (a t : G) (law : Test a t)
    (adj : cm a (cj a t) ∈ center G) (diag : cm a (cj a (t^2)) ∈ center G) :
    Commute a (cj a t) := by
  let b := cj a t
  let c := cj a (t^2)
  let d := cj a (t^3)
  have sw (w : G) (m : cm a w ∈ center G) : a*w = cm a w*(w*a) := by
    rw [← mem_center_iff.mp m (w*a)]
    unfold cm cj
    group
  have B : cj b t = c := by unfold b c cj; rw [pow_two]; group
  have C : cj c t = d := by unfold c d cj; group
  have D : cj c (t^3) = a := by
    have e : cj c (t^3) = cj a (t^2 * t^3) := by unfold c cj; group
    rw [e,← pow_add,h]
    simp [cj]
  have ab := sw b adj
  have ac := sw c diag
  have bc := rotate adj ab t
  change b*cj b t = _*(cj b t*b) at bc
  rw [B] at bc
  have cd := rotate adj bc t
  rw [B,C] at cd
  have bd := rotate diag ac t
  rw [C] at bd
  have da := rotate diag ac (t^3)
  rw [D] at da
  have norm (u : G) : a*cj a u*cj a (u^2)*cj a (u^3)*cj a (u^4) = 1 := by
    calc
      _ = (a*u⁻¹)^5*u^5 := by unfold cj; simp only [pow_succ,pow_zero,one_mul]; group
      _ = _ := by rw [h,h,one_mul]
  have rev : a*b*c*d = d*c*b*a := by
    have i : t⁻¹ = t^4 := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h t)).symm
    have j : (t^2)⁻¹ = t^3 := (eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact h t)).symm
    have k := norm t⁻¹
    rw [inv_pow,inv_pow,inv_pow,← i,← j,inv_inv,inv_inv,j,i] at k
    have m : a*(cj a (t^4))*d*c*b = 1 := k
    calc
      _ = (cj a (t^4))⁻¹ := eq_inv_of_mul_eq_one_left (norm t)
      _ = (a*(cj a (t^4)))⁻¹*a := by group
      _ = _ := by
        have l : a*(cj a (t^4))*(d*c*b) = 1 := by simpa only [mul_assoc] using m
        rw [← eq_inv_of_mul_eq_one_right l]
  have row := (test_iff a t).mp law
  rw [pow_two,pow_two,← mul_assoc _ a a] at row
  have ok := central_step adj diag ab bc cd ac bd da rev row
  apply (Fibonacci.difference_iff h a t 0 2 (by decide)).mp
  rw [pow_zero,show cj a 1 = a by simp [cj]]
  exact (Commute.refl a).inv_right.mul_right ok

open Residual
private theorem smaller (G : Type*) [Group G] [Finite G] [Nontrivial G] (h : Five G) :
    Nat.card (G ⧸ center G) < Nat.card G := by
  have p : IsPGroup 5 G := fun z => ⟨1,by simpa only [pow_one] using h z⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Nontrivial (center G) := p.center_nontrivial
  calc
    _ = 1 * (center G).index := by rw [one_mul,index_eq_card]
    _ < Nat.card (center G) * (center G).index :=
      Nat.mul_lt_mul_of_pos_right Finite.one_lt_card index_pos
    _ = _ := (center G).card_mul_index

private theorem bounded (n : ℕ) (G : Type*) [Group G] [Finite G] (h : Five G)
    (bound : Nat.card G ≤ n) (a t : G) (H : Test a t) : Commute a (cj a t) := by
  induction n generalizing G with
  | zero => exact (Nat.not_lt_of_ge bound Nat.card_pos).elim
  | succ n ih =>
    rcases subsingleton_or_nontrivial G with _|_
    · exact Subsingleton.elim _ _
    let f := QuotientGroup.mk' (center G)
    have hf := five_of_surjective h f (QuotientGroup.mk'_surjective (center G))
    have fin := ih _ hf (Nat.le_of_lt_succ (lt_of_lt_of_le (smaller G h) bound))
      (f a) (f t) (maps f H)
    have diag : Commute (f a) (cj (f a) (f t ^ 2)) := by
      have q := (Fibonacci.difference_iff hf (f a) (f t) 0 2 (by decide)).mpr fin
      rw [pow_zero,show cj (f a) 1 = f a by simp [cj]] at q
      simpa only [mul_inv_cancel_left] using (Commute.refl (f a)).mul_right q
    apply lift_center h a t H
    · apply (QuotientGroup.eq_one_iff _).mp
      change f (cm a (cj a t)) = 1
      simpa only [cm,cj,map_mul,map_inv] using Triangle.cm_one_iff.mpr fin
    · apply (QuotientGroup.eq_one_iff _).mp
      change f (cm a (cj a (t^2))) = 1
      simpa only [cm,cj,map_mul,map_inv,map_pow] using Triangle.cm_one_iff.mpr diag

theorem finite_row [Finite G] (h : Five G) (a t : G) (H : Test a t) :
    Commute a (cj a t) :=
  bounded (Nat.card G) G h le_rfl a t H

theorem normal_generator (h : Five G) {a t : G}
    (gen : closure ({a,t} : Set G) = ⊤) (H : Test a t) :
    normalClosure ({cm a (cj a t)} : Set G) = K G ∧ (K G).FiniteIndex := by
  let L := normalClosure ({cm a (cj a t)} : Set G)
  have fL : Finite (G ⧸ L) := by
    let f := QuotientGroup.mk' L
    have sur := QuotientGroup.mk'_surjective L
    apply Fibonacci.finite_marked (five_of_surjective h f sur) (generated_of_surjective gen f sur)
    apply Triangle.cm_one_iff.mp
    have e : f (cm a (cj a t)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
    simpa only [cm,cj,map_inv,map_mul] using e
  have : L.FiniteIndex := finiteIndex_iff_finite_quotient.mpr fL
  suffices eq : L = K G from ⟨eq,eq ▸ this⟩
  refine le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr ?_)) (K_le L)
  apply mem_K_iff_normal.mpr
  intro N _ _
  let f := QuotientGroup.mk' N
  have hf := five_of_surjective h f (QuotientGroup.mk'_surjective N)
  have e := finite_row hf _ _ (maps f H)
  apply (QuotientGroup.eq_one_iff _).mp
  change f (cm a (cj a t)) = 1
  simpa only [cm,cj,map_mul,map_inv] using Triangle.cm_one_iff.mpr e

open scoped commutatorElement
/-- The row's derived group accounts for precisely the entire finite residual.
This does not show that the row is abelian. -/
theorem row_derived (h : Five G) {a t : G} (gen : closure ({a,t} : Set G) = ⊤)
    (H : Test a t) :
    ⁅Normalizer.N t a,Normalizer.N t a⁆ = K G ∧ Group.IsPerfect (K G) := by
  obtain ⟨_,idx⟩ := normal_generator h gen H
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have k := perfect (B := G) h
  have : (Normalizer.N t a).FiniteIndex := Normalizer.finiteN h t a (by rwa [Set.pair_comm])
  refine ⟨le_antisymm ?_ ?_, k⟩
  · let f := QuotientGroup.mk' (K G)
    have hf := five_of_surjective h f (QuotientGroup.mk'_surjective (K G))
    have z := Fibonacci.commuting_row hf (finite_row hf _ _ (maps f H))
    have eq : (Normalizer.N t a).map f = Normalizer.N (f t) (f a) := by
      simp only [Normalizer.N, MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton,
        Normalizer.b,Normalizer.c,Normalizer.f,Normalizer.e,cj,map_inv,map_mul,map_pow]
    have r : f.ker = K G := QuotientGroup.ker_mk' _
    rw [← r,← Subgroup.map_eq_bot_iff,Subgroup.map_commutator,eq,
      Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x hx y hy
    exact congrArg Subtype.val (z.is_comm.comm (⟨y,hy⟩ : Normalizer.N (f t) (f a)) ⟨x,hx⟩)
  · rw [← Subgroup.commutator_eq_self (H := K G)]
    exact commutator_mono (K_le _) (K_le _)

end Burnside5.Burnside.FirstResidual
