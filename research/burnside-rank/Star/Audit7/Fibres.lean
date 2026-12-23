-- codex-2f29
import Audit7.Criterion
import Burnside5.Core.EngelSix
/-! An obstruction at one element of finite centralizer.
No partner-closure input and no finite generation of the ambient group. -/
namespace Wheel125.Row
open Wheel125.One Wheel125.Polygon Wheel125.Ordinary Wheel125.DirectStar BurnsideFrontier
open Burnside5.Burnside Subgroup

variable {G : Type} [Group G]

private theorem pull {q : G} [Finite (centralizer ({q} : Set G))]
    (f : G → G) (eq : ∀ u v, f u = f v → turn q u = turn q v)
    {s : Set G} (hs : s.Finite) : (f ⁻¹' s).Finite := by
  apply hs.preimage'
  intro b _
  rcases (f ⁻¹' ({b} : Set G)).eq_empty_or_nonempty with z|⟨v,hv⟩
  · rw [z];exact Set.finite_empty
  · have c : (centralizer ({q} : Set G) : Set G).Finite := Set.finite_coe_iff.mp inferInstance
    apply (c.image (fun g => g*v)).subset
    intro u hu
    have e := eq u v ((show f u = b from hu).trans (show f v = b from hv).symm)
    refine ⟨u*v⁻¹,mem_centralizer_iff.mpr ?_,by group⟩
    rintro a (rfl : a=q)
    calc
      _ = u * turn a u * v⁻¹ := by unfold turn;group
      _ = _ := by rw [e];unfold turn;group

private theorem finite_seq (q : G) [Finite (centralizer ({q} : Set G))] (n : ℕ) :
    {u : G | Engel.seq u q n = 1}.Finite := by
  induction n with
  | zero => exact Set.finite_singleton _
  | succ n ih =>
    have i (u : G) : Engel.seq u q (n+1) = Engel.seq (cm u q) q n := by
      clear ih
      induction n with
      | zero => rfl
      | succ k h => exact congrArg (fun r => cm r q) h
    have e (u v : G) (l : cm u q = cm v q) : turn q u = turn q v := by
      have j := congrArg (fun a => q * a⁻¹) l
      simpa only [cm,cj,turn,mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel,one_mul] using j
    simp only [i]
    exact pull (fun u => cm u q) e ih

theorem finite_set (h : IsExponentFive G) (q : G) [Finite (centralizer ({q} : Set G))] :
    {u : G | partner q u}.Finite := by
  apply (finite_seq q 6).subset
  intro u l
  let L := pair q u
  have : Finite L := l
  obtain ⟨i,j⟩ := genpair q u
  let a : L := ⟨u,j⟩
  let b : L := ⟨q,i⟩
  have hl : Five L := fun w => Subtype.ext (h w.val)
  have f : ∀ n : ℕ, L.subtype (Engel.seq a b n) = Engel.seq u q n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => simp only [Engel.seq,cm,cj,map_mul,map_inv,ih,show L.subtype b = q from rfl]
  change Engel.seq u q 6 = 1
  rw [← f,Engel.six_of_finite hl,map_one]

theorem finite_inputs (h : IsExponentFive G) (q : G) [Finite (centralizer ({q} : Set G))] :
    {t : G | five q t}.Finite := by
  let S := {u : G | partner q u}
  have e : S.Finite := finite_set h q
  have r : {u : G | partner q u}.Finite := e
  have k := (((e.image2 (·*·) r).image2 (·*·) e).image2 (·*·) e).image2 (·*·) e
  have t := pull (turn q) (fun _ _ z => z) (k.image (fun g => g⁻¹))
  have u := pull (turn q) (fun _ _ z => z) (t.image (fun g => g⁻¹))
  apply u.subset
  rintro a ⟨l,m,n,o,p⟩
  refine ⟨(turn q a)⁻¹,?_,inv_inv _⟩
  refine ⟨product q a,?_,?_⟩
  · exact ⟨_,⟨_,⟨_,⟨_,l,_,m,rfl⟩,_,n,rfl⟩,_,o,rfl⟩,_,p,rfl⟩
  · change (product q a)⁻¹ = turn q (turn q a)⁻¹
    rw [product_eq h];unfold turn;group

theorem finite_if_row (h : IsExponentFive G) (q : G) [Finite (centralizer ({q} : Set G))]
    (l : row x y = 1) : Finite G := by
  apply Set.finite_univ_iff.mp
  apply (finite_inputs h q).subset
  intro t _
  exact factors (reduce burnside25_exponent_five x y l) h q t

theorem infinite_centralizers (h : IsExponentFive G) [Infinite G] (q : G)
    (l : row x y = 1) : Infinite (centralizer ({q} : Set G)) := by
  rw [← not_finite_iff_infinite]
  intro c
  have := finite_if_row h q l
  exact not_finite G

theorem finite_if_centers (q : G) [Finite (centralizer ({q} : Set G))]
    (c : (Set.range (DirectStar.center q)).Finite) : Finite G := by
  have k := c.image2 (fun a b => a⁻¹*b) c
  have inj (u v : G) (f : One.comm u q⁻¹ = One.comm v q⁻¹) : turn q u = turn q v := by
    have e := congrArg (fun w => w * q) f
    simpa only [One.comm,turn,inv_inv,mul_assoc,inv_mul_cancel,mul_one] using e
  have r := pull (fun u => One.comm u q⁻¹) inj k
  have b := pull (turn q) (fun _ _ z => z) r
  apply Set.finite_univ_iff.mp
  apply b.subset
  intro u _
  refine ⟨_,⟨u⁻¹,rfl⟩,_,⟨q*u⁻¹,rfl⟩,?_⟩
  simpa only [inv_inv] using DirectStar.step q u⁻¹

theorem finite_if_U (h : IsExponentFive G) (q : G) [Finite (centralizer ({q} : Set G))]
    (l : U = 1) : Finite G := by
  have p := firstPair_of_word l
  have k := finite_set h q
  apply finite_if_centers q
  apply (k.image2 (·*·) k).subset
  rintro _ ⟨u,rfl⟩
  exact ⟨_,block_pair h q _ p,_,block_pair h q _ p,twoBlocks h q u⟩

theorem star_obstruction (h : IsExponentFive G) [Infinite G] (q : G)
    [Finite (centralizer ({q} : Set G))] : U ≠ 1 ∧ row x y ≠ 1 ∧ Burnside25Infinite := by
  have r : row x y ≠ 1 := by
    intro l
    have := finite_if_row h q l
    exact not_finite G
  refine ⟨?_,r,infinite_of_failure r⟩
  intro l
  have := finite_if_U h q l
  exact not_finite G

#print axioms star_obstruction
#print axioms infinite_centralizers

#print axioms finite_set
#print axioms finite_inputs
end Wheel125.Row
