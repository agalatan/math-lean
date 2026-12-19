-- Burnside5/Core/Towers.lean
import Burnside5.Core.EdgeCriterion

/-! Iterated commutators with two generators. The left edge uses the inverse
of its second generator, so the two inward derivatives agree at a common point. -/
namespace Burnside.Edge
open Subgroup Residual Engel
variable {G : Type} [Group G] {x y a b u : G}

def test (a b : G) : ℕ → G → Prop
  | 0, z => z ∈ closure ({a,b} : Set G)
  | n+1, z => test a b n (cm z a) ∧ test a b n (cm z b)

theorem base_in {z : G} (hz : z ∈ closure ({a,b} : Set G)) (n : ℕ) : test a b n z := by
  induction n generalizing z with
  | zero => exact hz
  | succ n ih =>
    let L := closure ({a,b} : Set G)
    have go {c : G} (hc : c ∈ L) := ih (L.mul_mem (L.inv_mem hz)
      (L.mul_mem (L.mul_mem (L.inv_mem hc) hz) hc))
    exact ⟨go (c:=a) (subset_closure (by simp)),go (c:=b) (subset_closure (by simp))⟩

def rigidPair (a b : G) := ∀ z, Commute z a → Commute z b → z = 1

theorem rigid_next (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (rig : Recover.Rigid G) : rigidPair x (cj x y) := by
  intro z za zb
  obtain ⟨L,_,_,hl⟩ := Triple.central_core h gen za zb
  exact rig L z (fun w hw => cm_eq_one_iff.mpr (mem_centralizer_iff.mp hl w hw))

theorem rigidity (f g : G →* G) (p : rigidPair (g a) (g b))
    (ha : f a = g a) (hb : f b = g b) {n : ℕ} (e : test a b n u) : f u = g u := by
  induction n generalizing u with
  | zero =>
    have eq : Set.EqOn f g (closure ({a,b} : Set G) : Set G) := by
      apply MonoidHom.eqOn_closure
      intro w hw
      rcases Set.mem_insert_iff.mp hw with z|z
      · subst w; exact ha
      · have : w = b := z
        subst w; exact hb
    exact eq e
  | succ n ih =>
    have c {z : G} (hz : f z = g z) (v : test a b n (cm u z)) :
        Commute (f u*(g u)⁻¹) (g z) := by
      have r := ih v
      simp only [cm,cj,map_mul,map_inv,hz] at r
      have q := congrArg (fun w => f u * w * (g z)⁻¹ * (g u)⁻¹) r
      have d : (g z)⁻¹ * (f u*(g u)⁻¹) = (f u*(g u)⁻¹) * (g z)⁻¹ := by
        simpa only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left,mul_inv_cancel,
          mul_one,one_mul] using q
      simpa only [inv_inv] using (show Commute (f u*(g u)⁻¹) (g z)⁻¹ from d.symm).inv_right
    exact mul_inv_eq_one.mp (p _ (c ha e.1) (c hb e.2))

theorem common (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (rig : Recover.Rigid G) (sh : Shears x y) {n : ℕ}
    (l : test x (cj x y)⁻¹ n u)
    (r : test (cj (cj x y) y) (cj (cj (cj x y) y) y) n u) :
    Commute u (cj (cj x y) y * cj x y) := by
  obtain ⟨f,fx,fy⟩ := sh 1
  let t := cj x y
  let s := cj t y
  let p := s*t
  have fmap (a b : G) : f (cj a b) = cj (f a) (f b) := by simp [cj]
  have ft : f t = t := by unfold t; rw [fmap,fx,fy,fix1]
  have fs : f s = inn p s := by
    change f (cj t y) = _
    rw [ev,fmap,ft,fy,show cj t (twist x y 1) = cj s (t^(1:ℤ)) from fix2 x y 1,zpow_one]
    change cj s t = cj s (s*t)
    unfold cj
    group
  have fd : f (cj s y) = inn p (cj s y) := by
    change f (cj (cj t y) y) = _
    rw [ev,fmap,fmap,ft,fy]
    simpa only [zpow_one] using fix3 x y 1
  have pl : rigidPair x t⁻¹ := by
    intro w a b
    exact rigid_next h gen rig w a (by simpa only [inv_inv] using b.inv_right)
  have pr : rigidPair (inn p s) (inn p (cj s y)) := by
    intro w a b
    have d (z : G) : inn p⁻¹ (inn p z) = z := by rw [ev,ev]; unfold cj; group
    have i := a.map (inn p⁻¹)
    have j := b.map (inn p⁻¹)
    rw [d] at i j
    have e := rigid_next h (shift_gen (shift_gen gen)) rig _ i j
    have j' := congrArg (inn p) e
    simpa only [ev,cj,map_one,inv_inv,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left,
      inv_mul_cancel,mul_one] using j'
  have e := rigidity f (MonoidHom.id G) (a:=x) (b:=t⁻¹) pl fx
    (by rw [map_inv,ft]; rfl) l
  have v := rigidity f (inn p) pr fs fd r
  exact same.mpr ((ev p u).symm.trans (v.symm.trans e))

theorem separation (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (rig : Recover.Rigid G) (sh : Shears x y) {n : ℕ}
    (l : test x (cj x y)⁻¹ n u)
    (r : test (cj (cj x y) y) (cj (cj (cj x y) y) y) n u) : u = 1 := by
  induction n generalizing u with
  | zero =>
    have hm : u ∈ closure ({x,cj x y} : Set G) := by
      let S := closure ({x,cj x y} : Set G)
      have sub : closure ({x,(cj x y)⁻¹} : Set G) ≤ S :=
        (closure_le _).mpr (Set.pair_subset_iff.mpr
          ⟨subset_closure (by simp),S.inv_mem (subset_closure (by simp))⟩)
      exact sub l
    exact rigid_vanish h gen rig (orbit sh hm (overlap sh hm r)) hm
  | succ n ih =>
    have c := same.mp (common h gen rig sh l r)
    rw [← act] at c
    have d : cj u (cj (cj x y) y) = cj u (cj x y)⁻¹ := by
      conv => rhs; lhs; rw [← c]
      rw [act (cj u (cj (cj x y) y)),mul_inv_cancel]; simp [cj]
    have e : cm u (cj (cj x y) y) = cm u (cj x y)⁻¹ := by unfold cm; rw [d]
    have w := r.1
    rw [e] at w
    have v := ih l.2 w
    have a : Commute u (cj x y)⁻¹ := (cm_eq_one_iff.mp v).symm
    exact rigid_next h (shift_gen gen) rig u
      (by simpa only [inv_inv] using a.inv_right)
      (cm_eq_one_iff.mp (e.trans v)).symm

end Burnside.Edge
#print axioms Burnside.Edge.separation
