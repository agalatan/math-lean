-- codex-2f29. Shearing the second generator gives 125 distinct products.
import Cube

namespace Burnside5.Burnside.Cube
open Free Grade OneUnit Subgroup
open CubeBase (A f)
open UniversalTrace (Small triple)
noncomputable section

open scoped UniversalTrace
section General
variable {G : Type} [Group G]
private theorem sheared (a t : G) (inf : ¬Small a t) (j : ℕ) :
    ¬Small a (a^j*t) := by
  intro small
  let L := closure ({a,a^j*t} : Set G)
  have aL : a ∈ L := subset_closure (by simp)
  have m : a^j*t ∈ L := subset_closure (by simp)
  have tL : t ∈ L := by
    simpa only [inv_mul_cancel_left] using L.mul_mem (L.inv_mem (L.pow_mem aL j)) m
  have sub : closure ({a,t} : Set G) ≤ L :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨aL,tL⟩)
  apply inf
  have : Finite L := small
  exact Finite.of_injective (Subgroup.inclusion sub) (Subgroup.inclusion_injective sub)

variable [Fact (Five G)]

private theorem diff (a : G) (p i : ℕ) (hi : i < 5) : a^(p+(5-i)) = a^p*(a^i)⁻¹ := by
  rw [pow_add]
  have e : a^(5-i) = (a^i)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_add,Nat.sub_add_cancel hi.le,(Fact.out : Five G)])
  rw [e]

theorem no_collision (a t : G) (inf : ¬Small a t) (i j k p q r : Fin 5)
    (h : a^p.val*t*a^q.val*t*a^r.val = a^i.val*t*a^j.val*t*a^k.val) :
    p=i ∧ q=j ∧ r=k := by
  let s := a^j.val*t
  have d : a^(p.val+(5-i.val))*s*a^(q.val+(5-j.val))*s*a^(r.val+(5-k.val))*s^3 = 1 := by
    rw [diff _ _ _ i.isLt,diff _ _ _ j.isLt,diff _ _ _ k.isLt]
    calc
      _ = a^j.val*(a^i.val)⁻¹*(a^p.val*t*a^q.val*t*a^r.val)*(a^k.val)⁻¹*s^3 := by
        unfold s
        group
      _ = s^2*s^3 := by rw [h];unfold s;rw [sq];group
      _ = 1 := by rw [← pow_add,(Fact.out : Five G)]
  obtain ⟨l,m,n⟩ := triple (sheared a t inf j.val) _ _ _ d
  exact ⟨Fin.ext (by omega),Fin.ext (by omega),Fin.ext (by omega)⟩

abbrev Index := Fin 5 × Fin 5 × Fin 5

def product (a t : G) (i : Index) := a^i.1.val*t*a^i.2.1.val*t*a^i.2.2.val*t

theorem distinct (a t : G) (inf : ¬Small a t) : Function.Injective (product a t) := by
  rintro ⟨p,q,r⟩ ⟨i,j,k⟩ h
  obtain ⟨rfl,rfl,rfl⟩ := no_collision a t inf i j k p q r (mul_right_cancel h)
  rfl

end General

theorem expansion (a t : B) : D a t ^ 3 = ∑ i : Index, f (product a t i) := by
  have form : D a t = ∑ i : Fin 5, f (a^i.val*t) := by
    rw [← Finset.sum_range (fun i => f (a^i*t))]
    simp only [D,norm,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,map_mul,
      map_pow,pow_zero,pow_one,one_mul,add_mul]
  rw [pow_succ,sq,form,Fintype.sum_prod_type,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  nth_rw 2 [Finset.mul_sum]
  rw [Finset.sum_mul,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [product,map_mul,mul_assoc]

private def atWord (g : B) : A →+ ZMod 5 where
  toFun x := x.coeff g
  map_zero' := by rw [MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  map_add' x y := by rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem all_one (a t : B) (inf : ¬Small a t) (i : Index) :
    (D a t ^ 3).coeff (product a t i) = 1 := by
  classical
  rw [expansion]
  change atWord (product a t i) (∑ j : Index, f (product a t j)) = 1
  rw [map_sum,Finset.sum_eq_single i]
  · change (f _).coeff _ = _
    simp [f,MonoidAlgebra.of_apply]
  · intro j _ ne
    change (f _).coeff _ = _
    have n : product a t j ≠ product a t i := fun e => ne (distinct a t inf e)
    simp [f,MonoidAlgebra.of_apply,n]
  · simp

theorem support_exact (a t : B) (inf : ¬Small a t) :
    (D a t ^ 3).coeff.support.card = 125 := by
  classical
  have ss : (D a t ^ 3).coeff.support = Finset.univ.image (product a t) := by
    ext x
    rw [Finsupp.mem_support_iff,Finset.mem_image]
    constructor
    · intro h
      by_contra hn
      apply h
      rw [expansion]
      change atWord x (∑ i : Index, f (product a t i)) = 0
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i hi
      have ne : product a t i ≠ x := fun e => hn ⟨i,hi,e⟩
      change (f _).coeff _ = _
      simp [f,MonoidAlgebra.of_apply,ne]
    · rintro ⟨i,_,rfl⟩
      rw [all_one a t inf]
      decide
  rw [ss,Finset.card_image_of_injective _ (distinct a t inf),Finset.card_univ]
  simp [Index]

theorem infinite_support (hi : ¬Finite B) : (D U T ^ 3).coeff.support.card = 125 :=
  support_exact U T (fun h => hi (finite_of_adjacent h))

theorem below_suffices (h : (D U T ^ 3).coeff.support.card < 125) : Finite B := by
  by_contra hi
  rw [infinite_support hi] at h
  exact Nat.lt_irrefl _ h

theorem ordinary_support : ¬Finite B ↔ (D U T ^ 3).coeff.support.card = 125 := by
  refine ⟨infinite_support,fun h fin => ?_⟩
  rw [ordinary_cube.mp fin,MonoidAlgebra.coeff_zero,Finsupp.support_zero,
    Finset.card_empty] at h
  contradiction

#print axioms no_collision
#print axioms distinct
#print axioms expansion
#print axioms all_one
#print axioms support_exact
#print axioms infinite_support
#print axioms below_suffices
#print axioms ordinary_support
end
end Burnside5.Burnside.Cube
