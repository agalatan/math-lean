-- Burnside5/Core/Separation.lean
import Burnside5.Core.Towers

namespace Burnside.Edge
open Subgroup Residual Engel
variable {G D : Type} [Group G] [Group D] {x y u : G}

theorem image_test (f : G →* D) {n : ℕ} {a b : G} (e : test a b n u) :
    test (f a) (f b) n (f u) := by
  induction n generalizing u with
  | zero => exact image_mem f e
  | succ n ih =>
    rw [test]
    simpa only [cm,cj,map_mul,map_inv] using And.intro (ih e.1) (ih e.2)

theorem lifts_shear (gen : closure ({x,y} : Set G) = ⊤)
    (pair : PairLifts x y) : Shears x y := by
  intro n
  apply pair
  let L := closure ({x,twist x y n} : Set G)
  have hx : x ∈ L := subset_closure (by simp)
  have hy : y ∈ L := by
    have e := L.mul_mem (L.inv_mem (L.zpow_mem hx n)) (show twist x y n ∈ L from subset_closure (by simp))
    rwa [twist,inv_mul_cancel_left] at e
  have sub : closure ({x,y} : Set G) ≤ L := (closure_le L).mpr (Set.pair_subset_iff.mpr ⟨hx,hy⟩)
  rw [gen] at sub
  exact top_unique sub

theorem separation_fc (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (free : ∀ a b : G, ∃ f : G →* G, f x = a ∧ f y = b) {n : ℕ}
    (l : test x (cj x y)⁻¹ n u)
    (r : test (cj (cj x y) y) (cj (cj (cj x y) y) y) n u) : u ∈ FC.radical G := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  let q := QuotientGroup.mk' (FC.radical G)
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have g := generated_of_surjective gen q sur
  apply (QuotientGroup.eq_one_iff _).mp
  change q u = 1
  refine separation (n:=n) (five_of_surjective h q sur) g (FC.rigid h)
    (lifts_shear g (FC.pairLifts h (FC.rigid h) free)) ?_ ?_
  · simpa only [cj,map_mul,map_inv] using image_test q l
  · simpa only [cj,map_mul,map_inv] using image_test q r

theorem branched (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (free : ∀ a b : G, ∃ f : G →* G, f x = a ∧ f y = b) (n : ℕ) :
    Finite G ↔ test (cj (cj x y) y) (cj (cj (cj x y) y) y) n (seq y x 5) := by
  refine ⟨fun _ => ?_,fun r => ?_⟩
  · rw [finite_equality h]
    exact base_in (move_other x y) n
  · let S := closure ({x,(cj x y)⁻¹} : Set G)
    have sub : H x y ≤ S := (closure_le _).mpr (Set.pair_subset_iff.mpr
      ⟨subset_closure (by simp),by
        change cj x y ∈ S
        simpa only [inv_inv] using S.inv_mem (show (cj x y)⁻¹ ∈ S from subset_closure (by simp))⟩)
    exact finite_from_fc h gen (separation_fc h gen free (base_in (sub (inside x y 4)) n) r)

theorem free_test (n : ℕ) : Finite Free.B ↔
    test (cj (cj Free.x Free.y) Free.y) (cj (cj (cj Free.x Free.y) Free.y) Free.y)
      n (seq Free.y Free.x 5) :=
  branched Free.five Free.generated Free.free n

end Burnside.Edge
#print axioms Burnside.Edge.separation_fc
#print axioms Burnside.Edge.free_test
