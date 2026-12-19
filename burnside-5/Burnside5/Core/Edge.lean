-- Burnside5/Core/Edge.lean
import Burnside5.Core.EdgeCore
import Burnside5.Core.FixedFive
import Burnside5.Core.AdjacentOrbit
import Burnside5.Core.EngelCriterion

namespace Burnside.Edge
open Subgroup Residual
variable {G : Type} [Group G] {x y u : G} {r : ℤ}

theorem shift_gen (gen : closure ({x,y} : Set G) = ⊤) :
    closure ({cj x y,y} : Set G) = ⊤ := by
  let L := closure ({cj x y,y} : Set G)
  have hy : y ∈ L := subset_closure (by simp)
  have ht : cj x y ∈ L := subset_closure (by simp)
  have hx : x ∈ L := by
    have e := L.mul_mem (L.mul_mem hy ht) (L.inv_mem hy)
    rwa [show y*cj x y*y⁻¹ = x by unfold cj; group] at e
  have sub : closure ({x,y} : Set G) ≤ L := (closure_le L).mpr (Set.pair_subset_iff.mpr ⟨hx,hy⟩)
  rw [gen] at sub
  exact top_unique sub

theorem rigid_vanish (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (rig : Recover.Rigid G) (hu : u ∈ C (cj x y) (cj (cj x y) y) r)
    (hx : u ∈ closure ({x,cj x y} : Set G)) : u = 1 := by
  let t := cj x y
  let s := cj t y
  have kill (w : G) (hw : w ∈ C t s r) (ht : Commute w t) : w = 1 := by
    have hs : Commute w s := same.mpr ((slide hw).trans (same.mp (ht.zpow_right _)))
    obtain ⟨L,_,_,hl⟩ := Triple.central_core h (shift_gen gen) ht hs
    exact rig L w (fun z hz => cm_eq_one_iff.mpr (mem_centralizer_iff.mp hl z hz))
  have near (v : G) (hv : v ∈ A t y r) (w : G) (hw : w ∈ A t y r) :
      Commute v (cj w y) := (A_iff.mp hw).2 v hv.1
  have van := fixedFive h t (A t y r) (fun _ hw => stable hw)
    (classTwo h y _ near) (fun w hw => kill w hw.1)
  exact kill u hu (cm_eq_one_iff.mp (van _ (diff hu hx))).symm

theorem image_mem {D : Type} [Group D] (f : G →* D) {a b : G}
    (hu : u ∈ closure ({a,b} : Set G)) : f u ∈ closure ({f a,f b} : Set D) := by
  have sub : closure ({a,b} : Set G) ≤ (closure ({f a,f b} : Set D)).comap f :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr
      ⟨subset_closure (Set.mem_insert _ _),subset_closure (Set.mem_insert_of_mem _ rfl)⟩)
  exact sub hu

theorem to_radical (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (hu : u ∈ C (cj x y) (cj (cj x y) y) r)
    (hx : u ∈ closure ({x,cj x y} : Set G)) : u ∈ FC.radical G := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  let q := QuotientGroup.mk' (FC.radical G)
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  apply (QuotientGroup.eq_one_iff _).mp
  change q u = 1
  refine rigid_vanish (r := r) (five_of_surjective h q sur) (generated_of_surjective gen q sur)
    (FC.rigid h) (C_iff.mpr ?_) ?_
  · intro n
    simpa only [cj,map_mul,map_inv,map_zpow] using (C_iff.mp hu n).map q
  · simpa only [cj,map_mul,map_inv] using image_mem q hx

def twist (x y : G) (n : ℤ) := x^n*y

theorem fix1 (x y : G) (n : ℤ) : cj x (twist x y n) = cj x y := by
  unfold twist cj; group

theorem fix2 (x y : G) (n : ℤ) :
    cj (cj x y) (twist x y n) = cj (cj (cj x y) y) ((cj x y)^n) := by
  have e : (cj x y)^n = cj (x^n) y := by rw [← ev,← map_zpow,ev]
  rw [e]; unfold twist cj; group

theorem fix3 (x y : G) (n : ℤ) :
    cj (cj (cj x y) (twist x y n)) (twist x y n) =
    cj (cj (cj (cj x y) y) y) ((cj (cj x y) y)^n*(cj x y)^n) := by
  have e (z : G) : (cj z y)^n = cj (z^n) y := by rw [← ev,← map_zpow,ev]
  rw [fix2,e (cj x y),e x]; unfold twist cj; group

def Shears (x y : G) := ∀ n : ℤ, ∃ f : G →* G, f x = x ∧ f y = twist x y n

theorem freeShears : Shears Free.x Free.y := fun n =>
  ⟨Free.lift Free.five Free.x (twist Free.x Free.y n),Free.lift_x _ _ _,Free.lift_y _ _ _⟩

theorem mapped {a b : G} (f : G →* G) (ha : f a = a) (hb : f b = b)
    (hu : u ∈ closure ({a,b} : Set G)) : f u = u := by
  have e : Set.EqOn f (MonoidHom.id G) (closure ({a,b} : Set G) : Set G) := by
    apply MonoidHom.eqOn_closure
    intro w hw
    rcases Set.mem_insert_iff.mp hw with e | e
    · subst w; exact ha
    · have : w = b := e
      subst w; exact hb
  exact e hu

theorem orbit (sh : Shears x y) (hx : u ∈ closure ({x,cj x y} : Set G))
    (hz : Commute u (cj (cj x y) y * (cj x y)^r)) :
    u ∈ C (cj x y) (cj (cj x y) y) r := by
  apply C_iff.mpr
  intro n
  obtain ⟨f,fx,fy⟩ := sh n
  have fmap (a b : G) : f (cj a b) = cj (f a) (f b) := by simp [cj]
  have ft : f (cj x y) = cj x y := by rw [fmap,fx,fy,fix1]
  have e := hz.map f
  rw [mapped f fx ft hx,map_mul,map_zpow,ft,fmap,ft,fy,fix2] at e
  have g : cj ((cj x y)^r) ((cj x y)^n) = (cj x y)^r :=
    same.mp ((Commute.refl _).zpow_left _ |>.zpow_right _)
  rw [← ev (cj x y ^ n) (cj (cj x y) y * (cj x y)^r),map_mul,ev,ev,g]
  exact e

theorem cross (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (sh : Shears x y) (hx : u ∈ closure ({x,cj x y} : Set G))
    (hz : Commute u (cj (cj x y) y * (cj x y)^r)) : u ∈ FC.radical G :=
  to_radical h gen (orbit sh hx hz) hx

theorem overlap (sh : Shears x y) (hx : u ∈ closure ({x,cj x y} : Set G))
    (hz : u ∈ closure ({cj (cj x y) y,cj (cj (cj x y) y) y} : Set G)) :
    Commute u (cj (cj x y) y * (cj x y)^(1:ℤ)) := by
  obtain ⟨f,fx,fy⟩ := sh 1
  have fmap (a b : G) : f (cj a b) = cj (f a) (f b) := by simp [cj]
  have ft : f (cj x y) = cj x y := by rw [fmap,fx,fy,fix1]
  let t := cj x y
  let s := cj t y
  let p := s^ (1:ℤ) * t^(1:ℤ)
  have eq : Set.EqOn f (inn p) (closure ({s,cj s y} : Set G) : Set G) := by
    apply MonoidHom.eqOn_closure
    intro w hw
    rcases Set.mem_insert_iff.mp hw with e | e
    · subst w
      rw [ev,show f s = cj s (t^(1:ℤ)) by unfold s t; rw [fmap,ft,fy,fix2]]
      unfold p
      rw [zpow_one,zpow_one]; unfold cj; group
    · have : w = cj s y := e
      subst w
      change f (cj (cj t y) y) = inn p _
      rw [ev,fmap,fmap,show f t = t from ft,fy]
      exact fix3 x y 1
  have e := eq hz
  change f u = inn p u at e
  rw [mapped f fx ft hx,ev] at e
  unfold p at e
  rw [zpow_one] at e
  exact same.mpr e.symm

theorem disjoint (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (sh : Shears x y) :
    closure ({x,cj x y} : Set G) ⊓
      closure ({cj (cj x y) y,cj (cj (cj x y) y) y} : Set G) ≤ FC.radical G :=
  fun _ hu => cross h gen sh hu.1 (overlap sh hu.1 hu.2)

end Burnside.Edge
#print axioms Burnside.Edge.disjoint
