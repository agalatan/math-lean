-- codex-2f29. Five independent values under shearing of the second input.
import TwistTest

namespace Burnside5.Burnside.TwistCase
open Subgroup TwistRow Residual InfinitePermAndTwistRow
open scoped commutatorElement

variable {G : Type*} [Group G] {a u : G} {k : ℕ}

def shear (h : Five G) (a u : G) (i : Fin 5) : Free.B →* G :=
  Free.lift h a ((a ^ i.val)⁻¹ * u)

theorem onto (h : Five G) (gen : closure ({a,u} : Set G) = ⊤) (i : Fin 5) :
    Function.Surjective (shear h a u i) := by
  apply MonoidHom.range_eq_top.mp
  rw [shear,Free.range_lift]
  let L := closure ({a,(a ^ i.val)⁻¹ * u} : Set G)
  have ha : a ∈ L := subset_closure (by simp)
  have hb : (a ^ i.val)⁻¹ * u ∈ L := subset_closure (by simp)
  apply top_unique
  rw [← gen]
  exact (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨ha,by
    simpa using L.mul_mem (L.pow_mem ha i.val) hb⟩)

def law (a u : G) (k : ℕ) := cm a (cj a u * a ^ k * (cj (cj a u) u)⁻¹)

theorem map_law {D : Type*} [Group D] (f : G →* D) (a u : G) (k : ℕ) :
    f (law a u k) = law (f a) (f u) k := by
  simp only [law,cm,cj,map_mul,map_inv,map_pow]

theorem law_zero : law a u k = 1 ↔ Twist a u k := Triangle.cm_one_iff

theorem pair (h : Five G) (gen : closure ({a,u} : Set G) = ⊤)
    (hk : k = 2 ∨ k = 3) (ht : Twist a u k) {i j : Fin 5} (ne : i ≠ j) :
    K G ≤ (shear h a u j).ker.map (shear h a u i) := by
  let f := shear h a u i
  let L := (shear h a u j).ker.map f
  have hn : L.Normal := (show (shear h a u j).ker.Normal from inferInstance).map f (onto h gen i)
  let q := QuotientGroup.mk' L
  let w := law Free.x (Free.x ^ j.val * Free.y) k
  have kill : w ∈ (shear h a u j).ker := by
    rw [MonoidHom.mem_ker]
    simpa only [w,map_law,map_mul,map_pow,shear,Free.lift_x,Free.lift_y,
      mul_inv_cancel_left] using (law_zero.mpr ht)
  have z : q (f w) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (mem_map.mpr ⟨w,kill,rfl⟩)
  let v := (q a ^ i.val)⁻¹ * q u
  have step : Twist (q a) ((q a)^j.val * v) k := by
    apply law_zero.mp
    simpa only [w,f,map_law,map_mul,map_pow,shear,Free.lift_x,Free.lift_y,map_inv,v] using z
  have hj : (q a)^i.val * v = q u := mul_inv_cancel_left _ _
  have orig : Twist (q a) ((q a)^i.val * v) k := by rw [hj]; exact map_twist q ht
  have hf := five_of_surjective h q (QuotientGroup.mk'_surjective L)
  have same := TwoShears.any_two hf (q a) v k i.val j.val hk
    (by simpa only [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using
      (show i.val ≠ j.val from fun d => ne (Fin.ext d))) orig step
  have e : cj (q a) v = cj (q a) (q u) := by unfold v cj; group
  rw [e] at same
  rw [← (twist_normal_generator h gen k (marked ht)).1]
  apply normalClosure_le_normal
  apply Set.singleton_subset_iff.mpr
  apply (QuotientGroup.eq_one_iff _).mp
  change q (cm a (cj a u)) = 1
  simpa only [cm,cj,map_inv,map_mul] using Triangle.cm_one_iff.mpr same

theorem joint {F : Type*} [Group F] (f : F →* G)
    {N : Subgroup G} [Group.IsPerfect N] {L M : Subgroup F} [L.Normal] [M.Normal]
    (l : N ≤ L.map f) (m : N ≤ M.map f) : N ≤ (L ⊓ M).map f := by
  have d := commutator_mono l m
  rw [Subgroup.commutator_eq_self, ← map_commutator] at d
  exact d.trans (map_mono (commutator_le_inf L M))

def holes (h : Five G) (a u : G) (s : Finset (Fin 5)) : Subgroup Free.B :=
  ⨅ j ∈ s, (shear h a u j).ker

instance (h : Five G) (a u : G) (s : Finset (Fin 5)) : (holes h a u s).Normal := by
  constructor
  intro x hx y
  simp only [holes,mem_iInf,MonoidHom.mem_ker] at hx ⊢
  intro j hj
  rw [map_mul,map_mul,map_inv,hx j hj,mul_one,mul_inv_cancel]

theorem allHoles (h : Five G) (gen : closure ({a,u} : Set G) = ⊤)
    (hk : k = 2 ∨ k = 3) (ht : Twist a u k) (i : Fin 5) (s : Finset (Fin 5))
    (hi : i ∉ s) : K G ≤ (holes h a u s).map (shear h a u i) := by
  have := (twist_row_derived h gen k (marked ht)).2
  induction s using Finset.induction_on with
  | empty => simp [holes,Subgroup.map_top,MonoidHom.range_eq_top.mpr (onto h gen i)]
  | @insert j s _ ih =>
    have e : holes h a u (insert j s) = (shear h a u j).ker ⊓ holes h a u s := by
      ext w
      simp [holes,mem_iInf]
    rw [e]
    simp only [Finset.mem_insert,not_or] at hi
    exact joint _ (pair h gen hk ht hi.1) (ih hi.2)

theorem oneSlot (h : Five G) (gen : closure ({a,u} : Set G) = ⊤)
    (hk : k = 2 ∨ k = 3) (ht : Twist a u k)
    (L : Subgroup Free.B) [L.FiniteIndex] [L.Normal] (i : Fin 5) (z : K G) :
    ∃ w ∈ L, shear h a u i w = z ∧ ∀ j, j ≠ i → shear h a u j w = 1 := by
  have := (twist_row_derived h gen k (marked ht)).2
  have := Subgroup.FiniteIndex.map_of_surjective L (onto h gen i)
  have both := joint _ (K_le (L.map (shear h a u i)))
    (allHoles h gen hk ht i (Finset.univ.erase i) (by simp))
  obtain ⟨w,⟨hw,other⟩,e⟩ := mem_map.mp (both z.property)
  refine ⟨w,hw,e,?_⟩
  intro j hj
  exact MonoidHom.mem_ker.mp (mem_iInf.mp (mem_iInf.mp other j) (by simp [hj]))

theorem prescribed (h : Five G) (gen : closure ({a,u} : Set G) = ⊤)
    (hk : k = 2 ∨ k = 3) (ht : Twist a u k)
    (L : Subgroup Free.B) [L.FiniteIndex] [L.Normal] (z : Fin 5 → K G) :
    ∃ w ∈ L, ∀ i, shear h a u i w = z i := by
  suffices claim : ∀ s : Finset (Fin 5), ∃ w ∈ L, ∀ i, shear h a u i w =
      if i ∈ s then (z i : G) else 1 by
    simpa using claim Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,L.one_mem,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨w,hw,ew⟩ := ih
    obtain ⟨v,hv,ev,rest⟩ := oneSlot h gen hk ht L j (z j)
    refine ⟨v*w,L.mul_mem hv hw,?_⟩
    intro i
    rw [map_mul,ew]
    by_cases he : i = j
    · subst i; simp [ev,hj]
    · simp [rest i he,he]

theorem fiveCopies (h : Five G) (gen : closure ({a,u} : Set G) = ⊤)
    (hk : k = 2 ∨ k = 3) (ht : Twist a u k) (z : Fin 5 → K G) :
    ∃ w ∈ K Free.B, ∀ i, shear h a u i w = z i := by
  have := restricted_bound.1
  exact prescribed h gen hk ht _ z

end Burnside5.Burnside.TwistCase
