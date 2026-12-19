-- burnside-5/Burnside5/Pentagon/EngelReturn.lean
import Burnside5.Pentagon.FourthReturn
import Burnside5.Core.Short
import Burnside5.Core.EdgeCollapse

namespace Burnside5

/-! Transform a general finiteness question into a fourth return
modulo simultaneous conjugacy on another explicit pair. -/
namespace Pentagon.Period
open Subgroup Burnside Burnside.Engel
set_option maxHeartbeats 1500000
variable {G : Type} [Group G]

private theorem product_move (u v a : G) : cj (u*v) a = cj u a * cj v a := by
  unfold cj
  group

private theorem central_step (h : Five G) {a u v : G} (c : Commute u v)
    (e : cj u a = u*v) (f : cj v a = v) :
    cj (double a (double a (cj u (a^2)))) (a^2) = u⁻¹ := by
  have move (t : G) : cj t (a^2) = cj (cj t a) a := by rw [pow_two]; unfold cj; group
  have m : cj u (a^2) = u*v^2 := by rw [move,e,product_move,e,f,pow_two,mul_assoc]
  have n : cj (u*v^2) a = u*v^3 := by
    rw [product_move,Split.cj_sq,e,f,mul_assoc,pow_succ' v 2]
  have D : double a (cj u (a^2)) = u^2 := by
    rw [m,double,n,mul_assoc,← mul_assoc (v^2), (c.pow_right 2).symm.eq,mul_assoc u (v^2),
      ← pow_add,h,mul_one,pow_two]
  have j : cj (u^2) (a^2) = u^2*(v^2)^2 := by rw [Split.cj_sq,m,(c.pow_right 2).mul_pow]
  have k : cj ((u*v)^2) (a^2) = u^2*v := by
    rw [Split.cj_sq,product_move,m,move v,f,f,mul_assoc,← pow_succ,(c.pow_right (2+1)).mul_pow,
      ← pow_mul,show (2+1)*2=(5+1:ℕ) by rfl,pow_succ v 5,h,one_mul]
  rw [D,double,Split.cj_sq,e,product_move,j,k,mul_assoc,← mul_assoc ((v^2)^2),
    (((c.pow_left 2).pow_right 2).pow_right 2).symm.eq,
    mul_assoc (u^2) ((v^2)^2), ← pow_mul, ← pow_succ v, h, mul_one, ← pow_two, fourth h]

private theorem finite_ingredient (h : Five G) (a b : G)
    (fin : Finite (closure ({a,b} : Set G))) :
    T^[4] (a,cj (seq b a 4) (a^2)) = byConj (seq b a 3)⁻¹ (a,cj (seq b a 4) (a^2)) := by
  let d := seq b a 3
  let u := seq b a 4
  let v := seq b a 5
  let M := Burnside.Normalizer.N a d
  have c : Commute d u := (Short.commutator_iff h a b).mp fin
  have adj : Commute d (cj d a) := by
    have e : cj d a = d*u := by change _ = d*(d⁻¹*cj d a); group
    rw [e]
    exact (Commute.refl d).mul_right c
  have md : d ∈ M := subset_closure (by simp)
  have mu : u ∈ M := M.mul_mem (M.inv_mem md) (row_step h md)
  have mv : v ∈ M := M.mul_mem (M.inv_mem mu) (row_step h mu)
  have z := row_two h mu
  have e : cj u a = u*v := by change _ = u*(u⁻¹*cj u a); group
  have t := (pair_iff_six h b a).mp (by rwa [Set.pair_comm])
  have f : cj v a = v := inv_mul_eq_one.mp (show v⁻¹ * cj v a = 1 from t) |>.symm
  have fix := (row_comm h adj md z).inv_left
  rw [row_formula h _ _ (row_comm h adj z (row_step h z)),
    central_step h (row_comm h adj mu mv) e f]
  apply Prod.ext
  · change a*(d⁻¹*cj d a)⁻¹ = d⁻¹*a*d⁻¹⁻¹
    unfold cj
    group
  · change cj u (a^2) = d⁻¹ * cj u (a^2) * d⁻¹⁻¹
    rw [fix.eq,mul_inv_cancel_right]

theorem engel_four (h : Five G) (a b : G) :
    Finite (closure ({a,b} : Set G)) ↔ T^[4] (a,seq b a 4) =
      byConj (cj (seq b a 3)⁻¹ (a^2)⁻¹) (a,seq b a 4) := by
  constructor
  · intro fin
    have e := finite_ingredient h a b fin
    have S := congrArg (byConj (a^2)) e
    rw [← (T_conj _).iterate_left _ _,byConj_mul,
      show byConj (a^2) (a,cj (seq b a 4) (a^2)) = (a,seq b a 4) by
        apply Prod.ext <;> simp only [byConj,cj,pow_two] <;> group] at S
    refine S.trans ?_
    apply Prod.ext <;> simp only [byConj,cj,mul_inv_rev,inv_inv] <;> group
  · intro e
    have fin := finite_of_four_conj h _ _ e
    change Finite (closure ({a,seq b a 4} : Set G)) at fin
    rw [Set.pair_comm,Engel.iterate h,Set.pair_comm] at fin
    exact fin

theorem finite_iff_return (h : Five G) (a b : G) :
    Finite (closure ({a,b} : Set G)) ↔ conjugateReturn (a,seq b a 4) 4 := by
  refine ⟨fun f => ⟨_,(engel_four h a b).mp f⟩,?_⟩
  rintro ⟨d,e⟩
  have fin := finite_of_four_conj h _ d e
  change Finite (closure ({a,seq b a 4} : Set G)) at fin
  rw [Set.pair_comm,Engel.iterate h,Set.pair_comm] at fin
  exact fin

theorem infinite_iff_twenty (h : Five G) (a b : G) :
    ¬ Finite (closure ({a,b} : Set G)) ↔
      ∀ n : ℕ, conjugateReturn (a,seq b a 4) n ↔ 20 ∣ n := by
  constructor
  · intro hn n
    apply inner_period h _ _ n
    left
    change ¬Finite (closure ({a,seq b a 4} : Set G))
    rwa [Set.pair_comm,Engel.iterate h,Set.pair_comm]
  · intro r hf
    exact (by decide : ¬20 ∣ 4) ((r 4).mp ((finite_iff_return h a b).mp hf))

theorem free_four_iff :
    Finite Free.B ↔ conjugateReturn (Free.x,seq Free.y Free.x 4) 4 := by
  rw [← finite_iff_return Free.five,Free.generated]
  exact ⟨fun _ => inferInstance,fun _ => Finite.of_surjective _ (Subgroup.topEquiv.surjective)⟩

/-- A collision among the five left conjugations on any Engel term from the third on
detects exactly finiteness of the original pair. -/
theorem engel_collision (h : Five G) (a b : G) (n i j : ℕ) (ne : i%5 ≠ j%5) :
    Finite (closure ({a,b} : Set G)) ↔
      let z := seq b a (n+3)
      cj z (cj z (a^i))⁻¹ = cj z (cj z (a^j))⁻¹ := by
  let z := seq b a (n+3)
  let p := cj z (a^i)
  let q := cj z (a^j)
  change _ ↔ cj z p⁻¹ = cj z q⁻¹
  have act : cj z p⁻¹ = cj z q⁻¹ ↔ Commute z (p⁻¹*q) := by
    constructor
    · intro H
      calc
        z*(p⁻¹*q) = p⁻¹*cj z p⁻¹*q := by unfold cj; group
        _ = p⁻¹*q*z := by rw [H]; unfold cj; group
    · intro H
      calc
        _ = p*(z*(p⁻¹*q))*q⁻¹ := by unfold cj; group
        _ = _ := by rw [H.eq]; unfold cj; group
  rw [act]
  refine Iff.trans ?_ (Fibonacci.difference_iff h z a i j ne).symm
  have it : Finite (closure ({a,b} : Set G)) ↔
      Finite (closure ({a,seq b a n} : Set G)) := by
    rw [Set.pair_comm a b, Set.pair_comm a (seq b a n), Engel.iterate h]
  rw [it, Short.commutator_iff h]
  change Commute z (z⁻¹*cj z a) ↔ _
  constructor
  · intro H
    simpa only [mul_inv_cancel_left] using (Commute.refl z).mul_right H
  · exact fun H => (Commute.refl z).inv_right.mul_right H

/-- Only the second component is needed, with this specific conjugator. -/
theorem engel_second (h : Five G) (a b : G) :
    Finite (closure ({a,b} : Set G)) ↔ (T^[4] (a,seq b a 4)).2 =
      (byConj (cj (seq b a 3)⁻¹ (a^2)⁻¹) (a,seq b a 4)).2 := by
  refine ⟨fun f => congrArg Prod.snd ((engel_four h a b).mp f),?_⟩
  let z := seq b a 3
  let u := seq b a 4
  let d := cj z⁻¹ (a^2)⁻¹
  intro eq
  change (((u^2)^2)^2)^2 = d*u*d⁻¹ at eq
  rw [fourth h,fourth h,inv_inv] at eq
  have H : Commute d u := by
    change d*u = u*d
    calc
      _ = (d*u*d⁻¹)*d := by group
      _ = _ := by rw [← eq]
  have C := Triangle.cj_comm H (a^2)
  rw [show cj d (a^2) = z⁻¹ by unfold d cj; group] at C
  have K : Commute z (cj u (a^2)) := by simpa only [inv_inv] using C.inv_left
  have J := (Fibonacci.shifted_edge_iff h z a 2).mp K
  exact (Short.commutator_iff h a b).mpr ((Commute.refl z).inv_right.mul_right J)

theorem free_second_iff :
    Finite Free.B ↔ (T^[4] (Free.x,seq Free.y Free.x 4)).2 =
      (byConj (cj (seq Free.y Free.x 3)⁻¹ (Free.x^2)⁻¹) (Free.x,seq Free.y Free.x 4)).2 := by
  rw [← engel_second Free.five,Free.generated]
  exact ⟨fun _ => inferInstance,fun _ => Finite.of_surjective _ (Subgroup.topEquiv.surjective)⟩

end Pentagon.Period

end Burnside5
