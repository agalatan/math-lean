-- burnside-5/Burnside5/Pentagon/InnerPeriod.lean
import Burnside5.Pentagon.PowerTwists
import Burnside5.Core.OuterShear
import Mathlib.GroupTheory.Nilpotent

namespace Burnside5

/-! A fourth return modulo simultaneous conjugation forces finiteness,
even if the conjugating element lies outside the marked subgroup. -/
namespace Pentagon.Period
open Realization Primitive Commuting Function Subgroup
set_option maxHeartbeats 1500000
variable {G : Type} [Group G]

private theorem F_by (v : G) : Function.Commute (F (G:=G)) (byConj v) := by
  intro p
  apply Prod.ext <;> simp only [F,byConj,pow_two]; group

private theorem to_inner (h : Five G) (p : G × G) (d : G)
    (e : T^[4] p = byConj d p) : ∃ v, F (rev p) = byConj v (rev p) := by
  let q := rev p
  have E : R^[4] q = byConj d q := by
    have H : Semiconj (changePair (G:=G)) R T := fun a => (change_R a).symm
    have a := H.iterate_right 4 (rev p)
    rw [rev_ok h,e] at a
    have t := congrArg rev a
    rw [undo h] at t
    rw [show rev (byConj d p) = byConj d (rev p) from by
          apply Prod.ext <;> simp only [byConj,rev,pow_two] <;> group] at t
    exact t
  have A : byConj d (F (F q)) = q := by
    have u : F (F (R (R (R (R q))))) = q := by
      rw [FR2 h,← R_flip,← R_flip,FR2 h]
      simp [flip]
    change R (R (R (R q))) = _ at E
    rwa [E,F_by _ _,F_by _ _] at u
  have L : byConj (d^2) (F^[5] q) = F q := by
    change byConj (d^2) (F (F (F (F (F q))))) = F q
    have J : byConj d (F (F (F q))) = F q := by rw [← F_by d _,A]
    have K : byConj d (F (F (F (F (F q))))) = F (F (F q)) := by
      rw [← F_by d _,← F_by d _,J]
    rw [pow_two,← byConj_mul,K,J]
  rw [F5 h, byConj_mul] at L
  exact ⟨_,L.symm⟩

private theorem act_shear (r : B) :
    act (stepCoeff * transport (beta r) * stepCoeff⁻¹) = transport r := by
  have tr (l : B) : emb (transport l) = incl l := by
    change incl (transport⁻¹ (transport l)) = _
    rw [← MulAut.mul_apply,inv_mul_cancel,MulAut.one_apply]
  have C : emb stepCoeff = c*s⁻¹ := stepCoeff_eq
  apply em_inj
  rw [em_act,map_mul,map_mul,map_inv,C,tr,tr,← incl_beta,MulAut.conj_apply]
  group

theorem four_shear (h : Five G) (p : G × G) (d : G) (e : T^[4] p = byConj d p) :
    ∃ (f : B →* G) (t : G), Burnside.cj (f x) t = f x * f y ∧
      Burnside.cj (f y) t = f y ∧ f x = (rev p).1 ∧ f marked = (rev p).2 ∧
      closure ({p.1,p.2} : Set G) ≤ closure ({f x,f y} : Set G) := by
  obtain ⟨v,hv⟩ := to_inner h p d e
  let r := ev h (rev p)
  let f := r.comp transport.toMonoidHom
  let t := (v * r stepCoeff)⁻¹
  have A (u : B) : Burnside.cj (f u) t = f (beta⁻¹ u) := by
    have z1 := act_shear (beta⁻¹ u)
    rw [show beta (beta⁻¹ u) = u by rw [← MulAut.mul_apply,mul_inv_cancel,MulAut.one_apply]] at z1
    have C := congrArg (fun q => ev h q (stepCoeff * transport u * stepCoeff⁻¹)) hv
    change ev h (F (rev p)) _ = ev h (byConj v (rev p)) _ at C
    rw [evF,MonoidHom.comp_apply,z1,eval_byConj,map_mul,map_mul,map_inv] at C
    change (v * r stepCoeff)⁻¹⁻¹ * r (transport u) * (v * r stepCoeff)⁻¹ =
      r (transport (beta⁻¹ u))
    rw [show r (transport (beta⁻¹ u)) = _ from C]
    unfold r
    group
  have X : beta⁻¹ x = x*y := by
    have U : beta (x*y) = x := by rw [map_mul,beta_x,beta_y]; group
    exact beta.injective (by rw [← MulAut.mul_apply,mul_inv_cancel,MulAut.one_apply,U])
  have Y : beta⁻¹ y = y := beta.injective (by
    rw [← MulAut.mul_apply,mul_inv_cancel,MulAut.one_apply,beta_y])
  refine ⟨f,t,by rw [A,X,map_mul],by rw [A,Y],?_,?_,?_⟩
  · have tx : transport x = x := by
      rw [transport,pow_two,MulAut.mul_apply,MulAut.mul_apply,MulAut.conj_apply,
        mul_inv_cancel_right,Pi_x,Pi_x]
    change r (transport x) = _
    rw [tx]
    exact ev_x h _
  · change r (transport marked) = _
    rw [transport_marked]
    exact ev_y h _
  have range : f.range = closure ({f x,f y} : Set G) := by
    rw [← Subgroup.map_top,← generated,MonoidHom.map_closure,Set.image_pair]
  rw [← range]
  have le : closure ({p.1,p.2} : Set G) ≤ f.range := by
    have L (w : B) : r w ∈ f.range := by
      obtain ⟨u,hu⟩ := transport.surjective w
      exact ⟨u,congrArg r hu⟩
    have lx : (rev p).1 ∈ f.range := by rw [← ev_x h]; exact L _
    have ly : (rev p).2 ∈ f.range := by rw [← ev_y h]; exact L _
    conv => lhs; rw [← rev_ok h p]
    exact (closure_le _).mpr (Set.pair_subset_iff.mpr
      ⟨f.range.mul_mem (f.range.mul_mem ly lx) (f.range.inv_mem ly),
        f.range.inv_mem (f.range.pow_mem ly 2)⟩)
  exact le

theorem finite_of_four_conj (h : Five G) (p : G × G) (d : G) (e : T^[4] p = byConj d p) :
    Finite (closure ({p.1,p.2} : Set G)) := by
  obtain ⟨f,t,A,Y,_,_,le⟩ := four_shear h p d e
  have := Burnside.ShearRestriction.finite_of_inner h t A Y
  exact Finite.of_injective _ (inclusion_injective le)

private theorem generated_four (h : Five G) (p : G × G)
    (gen : closure ({p.1,p.2} : Set G) = ⊤)
    (d : G) (e : T^[4] p = byConj d p) : p.2 = 1 := by
  have fin := finite_of_four_conj h p d e
  rw [gen] at fin
  have : Finite G := Finite.of_injective _ (fun x z (v :
    (⟨x,mem_top x⟩ : (⊤ : Subgroup G)) = ⟨z,mem_top z⟩) => congrArg Subtype.val v)
  have pg : IsPGroup 5 G := fun g => ⟨1,by rw [pow_one]; exact h g⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have := pg.isNilpotent
  obtain H|⟨M,hm,le⟩ := eq_top_or_exists_le_coatom (zpowers p.1)
  · have c (g : G) : d * g * d⁻¹ = g := by
      obtain ⟨i,hi⟩ := mem_zpowers_iff.mp (show d ∈ zpowers p.1 by rw [H]; trivial)
      obtain ⟨j,hj⟩ := mem_zpowers_iff.mp (show g ∈ zpowers p.1 by rw [H]; trivial)
      rw [← hi,← hj]
      group
    exact fixed_T4 h p (e.trans (by simp [byConj,c]))
  have := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hm
  let q := QuotientGroup.mk' M
  have z : q p.1 = 1 := (QuotientGroup.eq_one_iff _).mpr (le (mem_zpowers _))
  have a := congrArg (fun r => q r.1) e
  change q (T (T (T (T p)))).1 = q (d*p.1*d⁻¹) at a
  simp only [T,map_mul,map_pow,map_inv,z,one_mul,mul_one,mul_inv_cancel] at a
  have b : q p.2 ^ (64:ℕ) = 1 := by
    refine Eq.trans ?_ a
    group
  have v : q p.2 = 1 := by
    have V : q p.2 ^ (65:ℕ) = 1 := by
      rw [show (65:ℕ) = 5*13 by rfl,pow_mul,←map_pow,h,map_one,one_pow]
    rw [pow_succ,b,one_mul] at V
    exact V
  have sub : closure ({p.1,p.2} : Set G) ≤ M :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr
      ⟨le (mem_zpowers _),(QuotientGroup.eq_one_iff _).mp v⟩)
  rw [gen] at sub
  exact False.elim (hm.1 (top_unique sub))

def conjugateReturn (p : G × G) (n : ℕ) := ∃ d : G, T^[n] p = byConj d p

private theorem multiples (p : G × G) {n : ℕ} (d : G) (e : T^[n] p = byConj d p)
    (k : ℕ) : T^[n*k] p = byConj (d^k) p := by
  induction k with
  | zero => simp [byConj_one]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,iterate_add_apply,ih,(T_conj _).iterate_left n p,
      e,byConj_mul,pow_succ]

private theorem modReturn (p : G × G) {m n : ℕ} (hm : conjugateReturn p m)
    (hn : conjugateReturn p n) : conjugateReturn p (n%m) := by
  obtain ⟨d,e⟩ := hm
  obtain ⟨v,f⟩ := hn
  let u := d^(n/m)
  refine ⟨u⁻¹*v, ?_⟩
  have E : byConj u (T^[n%m] p) = byConj v p := by
    rw [← (T_conj _).iterate_left _ _,show byConj u p = _ from (multiples p d e (n/m)).symm,
      ← iterate_add_apply,Nat.mod_add_div,f]
  have z := congrArg (byConj u⁻¹) E
  rwa [byConj_mul,inv_mul_cancel,byConj_one,byConj_mul] at z

private theorem gcdReturn (p : G × G) (m n : ℕ) (hm : conjugateReturn p m)
    (hn : conjugateReturn p n) : conjugateReturn p (Nat.gcd m n) := by
  induction m,n using Nat.gcd.induction with
  | H0 n => simpa using hn
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    exact ih (modReturn p hm hn) hm

theorem inner_period (h : Five G) (p : G × G)
    (hyp : (¬Finite (closure ({p.1,p.2} : Set G))) ∨
      (closure ({p.1,p.2} : Set G) = ⊤ ∧ p.2 ≠ 1)) (n : ℕ) :
    conjugateReturn p n ↔ 20 ∣ n := by
  have t := twentieth h p
  constructor
  · intro hn
    have ne : p.2 ≠ 1 := by
      intro e
      rcases hyp with inf | gen
      · apply inf
        apply Burnside.Fibonacci.finite_pair h
        simp [Burnside.cj,e]
      · exact gen.2 e
    have four : 4 ∣ n := by
      obtain ⟨d,e⟩ := hn
      have P := multiples p d e 5
      rw [h,byConj_one] at P
      have D := (show IsPeriodicPt T (n*5) p from P).minimalPeriod_dvd
      rcases cycles h p ne with L | L <;> rw [L] at D <;> omega
    let r := Nat.gcd n 20
    have gd : r ∣ 20 := Nat.gcd_dvd_right _ _
    have fg : 4 ∣ r := Nat.dvd_gcd four (by decide)
    have small : ∀ i : Fin 21, i.val ∣ 20 → 4 ∣ i.val → i.val = 4 ∨ i.val = 20 := by decide
    rcases small ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 20) gd)⟩ gd fg with H|H
    · have R : conjugateReturn p r := gcdReturn p n 20 hn ⟨_,t⟩
      change r = 4 at H
      rw [H] at R
      obtain ⟨d,e⟩ := R
      rcases hyp with inf | gen
      · exact (inf (finite_of_four_conj h p d e)).elim
      · exact (gen.2 (generated_four h p gen.1 d e)).elim
    · change r = 20 at H
      rw [← H]
      exact Nat.gcd_dvd_left _ _
  · rintro ⟨k,rfl⟩
    exact ⟨_,multiples p _ t k⟩

theorem twisted_periods (h : Five G) {f : G × G → G} (hf : EquivariantFactor f) (p : G × G)
    (hyp : (¬Finite (closure ({p.1,p.2} : Set G))) ∨
      (closure ({p.1,p.2} : Set G) = ⊤ ∧ p.2 ≠ 1)) :
    minimalPeriod (vary f) p = 20 ∨ minimalPeriod (vary f) p = 100 := by
  have per : IsPeriodicPt (vary f) 100 p := vary100 h hf p
  let n := minimalPeriod (vary f) p
  have ret : (vary f)^[n] p = p :=
    isPeriodicPt_iff_minimalPeriod_dvd.mpr dvd_rfl
  rw [vary_iter hf] at ret
  have back := congrArg (byConj (ordered f p n)⁻¹) ret
  rw [byConj_mul,inv_mul_cancel,byConj_one] at back
  have D := (inner_period h p hyp n).mp ⟨_,back⟩
  have E : n ∣ 100 := per.minimalPeriod_dvd
  have small : ∀ i : Fin 101, i.val ∣ 100 → 20 ∣ i.val →
      i.val = 20 ∨ i.val = 100 := by decide
  exact small ⟨_,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 100) E)⟩ E D

end Pentagon.Period

end Burnside5
