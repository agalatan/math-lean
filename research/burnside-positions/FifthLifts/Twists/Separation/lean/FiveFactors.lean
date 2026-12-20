-- codex-2f29, #167. Five conjugate factors of the forty-two-letter word.
import Burnside5.Core.EngelCriterion
import Burnside5.Core.FortyTwo

namespace Burnside5.Burnside.FiveFactors
open Subgroup
variable {G : Type} [Group G]

def position (a b : G) : Fin 5 → G := ![b⁻¹,a,1,b,a⁻¹]

def factor (a b : G) (i : Fin 5) := cj (cm a b) (position a b i)

theorem product (a b : G) :
    (FortyTwo.r a b)⁻¹ =
      factor a b 0 * factor a b 1 * factor a b 2 * factor a b 3 * factor a b 4 := by
  let n := cm a b
  change _ = cj n b⁻¹ * cj n a * cj n 1 * cj n b * cj n a⁻¹
  unfold FortyTwo.r n cm cj
  group

/-- All five factors suffice to settle any original W-comparison. -/
theorem sufficient (x y e : G)
    (test : ∀ i, Commute e (factor (cm y x) (cj (cm y x) x) i)) :
    Commute (FortyTwo.word x y) e := by
  have t :=
    ((((test 0).mul_right (test 1)).mul_right (test 2)).mul_right (test 3)).mul_right (test 4)
  rw [← product, ← FortyTwo.expansion] at t
  simpa only [inv_inv] using t.inv_right.symm

private abbrev F (a b : G) := Finite (closure ({a,b} : Set G))

private theorem down {a b c d : G} (small : F c d) (u : a ∈ closure ({c,d} : Set G))
    (v : b ∈ closure ({c,d} : Set G)) : F a b :=
  let sub : closure ({a,b} : Set G) ≤ closure ({c,d} : Set G) :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨u,v⟩)
  Finite.of_injective (Subgroup.inclusion sub) (Subgroup.inclusion_injective sub)

private theorem inverse {n t : G} (f : F n⁻¹ t) : F n t := by
  apply down f
  · simpa only [inv_inv] using (closure ({n⁻¹,t} : Set G)).inv_mem
      (show n⁻¹ ∈ _ from subset_closure (by simp))
  · exact subset_closure (by simp)

private theorem flip {a b t : G} (f : F (cm a b) t) : F (cm b a) t := by
  apply inverse
  rw [Triangle.cm_swap a b, inv_inv]
  exact f

private theorem flipBack {a b : G} (f : F b a) : F a b := by
  unfold F
  rw [Set.pair_comm]
  exact f

private theorem shift (h : Five G) (a b t : G) (n : ℕ) {p : G}
    (f : F (cm a b) p) (e : p ^ n = t * b) (m : t ∈ zpowers a) : F a b := by
  have ff : F (cm a b) (t*b) := by
    apply down f (subset_closure (by simp))
    exact e ▸ (closure ({cm a b,p} : Set G)).pow_mem
      (show p ∈ _ from subset_closure (by simp)) n
  have co : Commute a t := by
    obtain ⟨k,hk⟩ := mem_zpowers_iff.mp m
    rw [← hk]
    exact (Commute.refl a).zpow_right k
  have eq : cm a (t*b) = cm a b := by
    have := co.eq
    unfold cm cj
    rw [mul_inv_rev, mul_assoc b⁻¹ t⁻¹, mul_assoc b⁻¹, mul_assoc t⁻¹, ← mul_assoc a t b,
      this, mul_assoc t, inv_mul_cancel_left, mul_assoc b⁻¹]
  rw [←eq] at ff
  have ft := (Engel.step h a (t*b)).mp ff
  apply down ft (subset_closure (by simp))
  let H := closure ({a,t*b} : Set G)
  have st : zpowers a ≤ H := zpowers_le.mpr (subset_closure (by simp))
  simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem (st m))
    (show t*b ∈ H from subset_closure (by simp))

private theorem ratio (h : Five G) (n p q : G) (small : F (cj n p) (cj n q)) :
    F n (q*p⁻¹) := by
  let H := closure ({cj n p,cj n q} : Set G)
  let f := (MulAut.conj p).toMonoidHom
  have f1 : f (cj n p) = n := by
    change p * (cj n p) * p⁻¹ = n
    unfold cj
    group
  have f2 : f (cj n q) = cj n (q*p⁻¹) := by
    change p * (cj n q) * p⁻¹ = _
    unfold cj
    group
  have fin : Finite (H.map f) := by
    change Finite (H.map f : Set G)
    exact (Set.finite_coe_iff.mp (show Finite (H : Set G) from small)).image f
  unfold H at fin
  rw [MonoidHom.map_closure,Set.image_pair,f1,f2] at fin
  exact (Single.adjacent h n _).mp fin

theorem nine (h : Five G) (a b : G) (i j : Fin 5) (lt : i < j)
    (exc : ¬ (i = 1 ∧ j = 3))
    (small : Finite (closure ({factor a b i,factor a b j} : Set G))) :
    Finite (closure ({a,b} : Set G)) := by
  have f := ratio h (cm a b) (position a b i) (position a b j) small
  have inv (v : G) : v ^ 4 = v⁻¹ := eq_inv_of_mul_eq_one_left (by rw [←pow_succ];exact h _)
  have gen (v : G) : v ∈ zpowers v := mem_zpowers _
  have split : ∀ i j : Fin 5, i < j → ¬ (i = 1 ∧ j = 3) →
        (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
        (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 4) ∨
        (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by decide
  rcases split i j lt exc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change F (cm a b) (a * (b⁻¹)⁻¹) at f
    exact shift h a b a 1 f (by group) (gen _)
  · change F (cm a b) (1 * (b⁻¹)⁻¹) at f
    exact shift h a b 1 1 f (by group) (one_mem _)
  · change F (cm a b) (b * (b⁻¹)⁻¹) at f
    apply shift h a b 1 3 f _ (one_mem _)
    rw [inv_inv, ← pow_two,← pow_mul,show 2*3=5+1 by rfl,pow_succ,h]
  · change F (cm a b) (a⁻¹ * (b⁻¹)⁻¹) at f
    exact shift h a b a⁻¹ 1 f (by group) ((zpowers a).inv_mem (gen _))
  · change F (cm a b) (1 * a⁻¹) at f
    exact flipBack (shift h b a 1 4 (flip f) (by rw [inv,one_mul,one_mul,inv_inv]) (one_mem _))
  · change F (cm a b) (a⁻¹ * a⁻¹) at f
    apply flipBack
    apply shift h b a 1 2 (flip f) _ (one_mem _)
    rw [← pow_two, ← pow_mul,show 2*2=4 by rfl,inv,inv_inv,one_mul]
  · change F (cm a b) (b * (1:G)⁻¹) at f
    exact shift h a b 1 1 f (by group) (one_mem _)
  · change F (cm a b) (a⁻¹ * (1:G)⁻¹) at f
    exact flipBack (shift h b a 1 4 (flip f)
      (by rw [inv,inv_one,mul_one,one_mul,inv_inv]) (one_mem _))
  · change F (cm a b) (a⁻¹ * b⁻¹) at f
    exact flipBack (shift h b a b 4 (flip f) (by rw [inv,mul_inv_rev,inv_inv,inv_inv]) (gen _))


/-- The exception leaves at most two of five tests true for a finite centralizer. -/
theorem finite_if_two (h : Five G) (x y e : G) (i j : Fin 5) (lt : i < j)
    (exc : ¬ (i = 1 ∧ j = 3))
    (small : Finite (centralizer ({e} : Set G)))
    (pi : Commute e (factor (cm y x) (cj (cm y x) x) i))
    (pj : Commute e (factor (cm y x) (cj (cm y x) x) j)) :
    Finite (closure ({x,y} : Set G)) := by
  let a := cm y x
  let b := cj a x
  let H := closure ({factor a b i,factor a b j} : Set G)
  have sub : H ≤ centralizer ({e} : Set G) := by
    apply (closure_le _).mpr
    apply Set.pair_subset_iff.mpr
    constructor
    · exact mem_centralizer_iff.mpr (by rintro _ rfl; exact pi.eq)
    · exact mem_centralizer_iff.mpr (by rintro _ rfl; exact pj.eq)
  have ff : Finite H := Finite.of_injective _ (Subgroup.inclusion_injective sub)
  rw [Set.pair_comm]
  exact (Engel.step h y x).mp ((Single.adjacent h a x).mp (nine h a b i j lt exc ff))

/-- The twist gives N as the product of three translates of E. -/
theorem triple (x y : G) (k : ℕ)
    (tw : Commute y (cj y x * y ^ k * (cj (cj y x) x)⁻¹)) :
    let a := cm y x
    let b := cj a x
    let E := cm y (cj y x)
    cm a b = cj E (b*a) * (cj E (y^k*a))⁻¹ * cj E x := by
  intro a b E
  let z := cj y x
  let t := cj z x
  have ez : z = y * a := by unfold a cm z; group
  have et : t = y * (a * b) := by unfold t z b a cm cj; group
  have eq : cj y t = cj y (z * y ^ k) := by
    have e : y * (z * y ^ k * t⁻¹) = z * y ^ k * t⁻¹ * y := tw.eq
    calc
      _ = (z*y^k)⁻¹ * (z*y^k*t⁻¹*y) * t := by unfold cj; group
      _ = _ := by rw [←e]; unfold cj; group
  have m : cm y t = cj E (y^k) := by
    change y⁻¹ * cj y t = cj (y⁻¹ * cj y z) (y^k)
    rw [eq]
    have c := (Commute.refl y).pow_right k
    have d : y⁻¹ * (y^k)⁻¹ = (y^k)⁻¹ * y⁻¹ := c.inv_left.inv_right.eq
    simp only [cj,mul_inv_rev,←mul_assoc,d]
  calc
    _ = cj E (b*a) * (cj (cm y t) a)⁻¹ * cj E x := by
      have ex : cj E x = cm z t := by unfold E t z cm cj; group
      rw [ex]
      change _ = cj (cm y z) (b*a) * (cj (cm y t) a)⁻¹ * cm z t
      rw [ez,et]
      unfold cm cj
      group
    _ = _ := by rw [m]; unfold cj; group

#print axioms product
#print axioms sufficient
#print axioms nine
#print axioms finite_if_two
#print axioms triple
end Burnside5.Burnside.FiveFactors
