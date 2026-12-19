-- Burnside5/Core/TripleCentral.lean
import Burnside5.Core.TriplePure
import Burnside5.Core.Free
import Burnside5.Core.Mid

namespace Burnside5

/-!
For a generating pair a,y, an element z commuting with a and a^y
produces a second evaluation of the free Burnside group by replacing
y with yz. The evaluations agree on one three-conjugate subgroup.
On a second such subgroup they differ by a single conjugation.
-/

namespace Burnside.Triple
open Subgroup
variable {G : Type} [Group G] {a y z : G}

private def fixed : Subgroup Free.B :=
  closure ({cj Free.x Free.y⁻¹,Free.x,cj Free.x Free.y} : Set Free.B)

private def moved : Subgroup Free.B :=
  closure ({cj Free.x Free.y,cj Free.x (Free.y^2),cj Free.x (Free.y^3)} : Set Free.B)

private theorem fixed_idx : fixed.FiniteIndex := by
  have inv : Free.y^4 = Free.y⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact Free.five _
  have six : Free.y^6 = Free.y := by rw [pow_succ,Free.five,one_mul]
  have hi := pure_shift Free.five Free.generated 4
  change (closure ({cj Free.x (Free.y^4),cj Free.x (Free.y^5),cj Free.x (Free.y^6)} :
    Set Free.B)).FiniteIndex at hi
  rw [inv,Free.five,six,show cj Free.x 1 = Free.x by simp [cj]] at hi
  exact hi

private theorem moved_idx : moved.FiniteIndex := by
  have hi := pure_shift Free.five Free.generated 1
  rw [pow_one] at hi
  exact hi

private theorem conj_mul (r s t : G) : cj r (s*t) = cj (cj r s) t := by
  simp [cj,mul_assoc]

private theorem unchanged {r s : G} (h : Commute s r) : cj r s = r := by
  rw [cj,mul_assoc,← h.eq,inv_mul_cancel_left]

private theorem fixed_eq (h : Five G) (za : Commute z a) (zb : Commute z (cj a y)) :
    Set.EqOn (Free.lift h a (y*z)) (Free.lift h a y) (fixed : Set Free.B) := by
  apply MonoidHom.eqOn_closure
  intro w hw
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · have e : cj a (y*z)⁻¹ = cj a y⁻¹ := by
      rw [mul_inv_rev,conj_mul,unchanged za.inv_left]
    simpa only [cj,map_mul,map_inv,Free.lift_x,Free.lift_y] using e
  · simp
  · have e : cj a (y*z) = cj a y := by rw [conj_mul,unchanged zb]
    simpa only [cj,map_mul,map_inv,Free.lift_x,Free.lift_y] using e

private theorem eval_twist (h : Five G) (a y u : G) (v : Free.B) :
    ((MulAut.conj u⁻¹).toMonoidHom.comp (Free.lift h a y)) v = cj (Free.lift h a y v) u := by
  change MulAut.conj u⁻¹ _ = _
  rw [MulAut.conj_apply,inv_inv,cj]

private theorem moved_eq (h : Five G) (za : Commute z a) (zb : Commute z (cj a y)) :
    let u := cj z y * z
    Set.EqOn (Free.lift h a (y*z))
      ((MulAut.conj u⁻¹).toMonoidHom.comp (Free.lift h a y)) (moved : Set Free.B) := by
  let u := cj z y * z
  have ey : y^2*u = (y*z)^2 := by unfold u cj; simp only [pow_two]; group
  have ec : cj (cj a y) u = cj a y := by
    rw [show u = cj z y * z from rfl,conj_mul]
    have eq : cj (cj a y) (cj z y) = cj a y := by
      calc
        _ = cj (cj a z) y := by unfold cj; group
        _ = _ := by rw [unchanged za]
    rw [eq,unchanged zb]
  have e1 : cj a (y*z) = cj (cj a y) u := by rw [ec,conj_mul,unchanged zb]
  have e2 : cj a ((y*z)^2) = cj (cj a (y^2)) u := by rw [← conj_mul,ey]
  have e3 : cj a ((y*z)^3) = cj (cj a (y^3)) u := by
    rw [pow_succ' _ 2,conj_mul,show cj a (y*z) = cj a y by rw [conj_mul,unchanged zb],
      ← ey,← conj_mul,← mul_assoc,← pow_succ',conj_mul]
  apply MonoidHom.eqOn_closure
  intro w hw
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · rw [eval_twist]
    simpa only [u,cj,map_mul,map_inv,Free.lift_x,Free.lift_y] using e1
  · rw [eval_twist]
    simpa only [u,cj,map_mul,map_inv,map_pow,Free.lift_x,Free.lift_y] using e2
  · rw [eval_twist]
    simpa only [u,cj,map_mul,map_inv,map_pow,Free.lift_x,Free.lift_y] using e3

/-- The two evaluations need only be compared on the intersection in
the free group. Their images in G need not have the same intersection. -/
theorem twist_mem (h : Five G) (gen : closure ({a,y} : Set G) = ⊤)
    (za : Commute z a) (zb : Commute z (cj a y)) :
    cj z y * z ∈ Residual.C G := by
  have := fixed_idx
  have := moved_idx
  let f := Free.lift h a y
  have sur : Function.Surjective f :=
    MonoidHom.range_eq_top.mp ((Free.range_lift h a y).trans gen)
  have := FiniteIndex.map_of_surjective (fixed ⊓ moved) sur
  apply mem_centralizer_iff.mpr
  intro w hw
  obtain ⟨v,hv,rfl⟩ := Residual.K_le ((fixed ⊓ moved).map f) hw
  let u := cj z y * z
  have eq : f v = u⁻¹ * f v * u := by
    have e := (fixed_eq h za zb hv.1).symm.trans (moved_eq h za zb hv.2)
    rw [eval_twist] at e
    exact e
  change f v * u = u * f v
  calc
    _ = u * (u⁻¹ * f v * u) := by group
    _ = _ := by rw [← eq]

theorem central (h : Five G) (gen : closure ({a,y} : Set G) = ⊤)
    (tc : Residual.C G = ⊥) (za : Commute z a) (zb : Commute z (cj a y)) : z = 1 := by
  have hu := twist_mem h gen za zb
  rw [tc,mem_bot] at hu
  exact inv_cj h _ y (eq_inv_of_mul_eq_one_left hu)


/-- A core in the source makes the two evaluations agree before and
after a shift. Thus no restricted Burnside bound occurs here. -/
theorem central_core (h : Five G) (gen : closure ({a,y} : Set G) = ⊤)
    (za : Commute z a) (zb : Commute z (cj a y)) :
    ∃ L : Subgroup G, L.Normal ∧ L.FiniteIndex ∧ z ∈ centralizer (L : Set G) := by
  let f := Free.lift h a y
  let g := Free.lift h a (y*z)
  have sur : Function.Surjective f :=
    MonoidHom.range_eq_top.mp ((Free.range_lift h a y).trans gen)
  have base : closure ({cj Free.x Free.y⁻¹,Free.y} : Set Free.B) = ⊤ := by
    apply top_unique
    rw [← Free.generated]
    apply (closure_le _).mpr
    apply Set.pair_subset_iff.mpr
    let L := closure ({cj Free.x Free.y⁻¹,Free.y} : Set Free.B)
    have my : Free.y ∈ L := subset_closure (by simp)
    have mb : cj Free.x Free.y⁻¹ ∈ L := subset_closure (by simp)
    refine ⟨?_,my⟩
    change Free.x ∈ L
    simpa only [cj,inv_inv,inv_mul_cancel_left,inv_mul_cancel_right,mul_inv_cancel_right,mul_assoc,
      inv_mul_cancel,mul_one] using L.mul_mem (L.mul_mem (L.inv_mem my) mb) my
  have idx := pure_index Free.five base
  have eq : triple (cj Free.x Free.y⁻¹) Free.y = fixed := by
    have f₁ : cj (cj Free.x Free.y⁻¹) Free.y = Free.x := by unfold cj; group
    have f₂ : cj (cj Free.x Free.y⁻¹) (Free.y^2) = cj Free.x Free.y := by
      unfold cj; rw [pow_two]; group
    rw [triple,f₁,f₂,fixed]
  rw [eq] at idx
  let U := fixed.normalCore
  have nU : U.Normal := inferInstanceAs fixed.normalCore.Normal
  have iU : U.FiniteIndex := inferInstanceAs fixed.normalCore.FiniteIndex
  refine ⟨U.map f,nU.map f sur,FiniteIndex.map_of_surjective U sur,?_⟩
  apply mem_centralizer_iff.mpr
  intro k hk
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hk
  have agree : Set.EqOn g f (fixed : Set Free.B) := fixed_eq h za zb
  have sh := agree (normalCore_le fixed (nU.conj_mem' _ hv Free.y⁻¹))
  change g (cj v Free.y⁻¹) = f (cj v Free.y⁻¹) at sh
  have gv := agree (normalCore_le fixed hv)
  rw [cj,map_mul,map_mul,map_inv,map_inv,gv,show g Free.y = y*z from Free.lift_y _ _ _,
    map_mul,map_mul,map_inv,map_inv,show f Free.y = y from Free.lift_y _ _ _,
    inv_inv,inv_inv,mul_inv_rev] at sh
  have t := congrArg (fun p => y⁻¹*p*y) sh
  have e : z*f v*z⁻¹ = f v := by
    simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using t
  exact (mul_inv_eq_iff_eq_mul.mp e).symm

theorem ji_central [Group.FG G] (h : Five G) (gen : closure ({a,y} : Set G) = ⊤)
    (hi : ¬Finite G) (ji : ∀ L : Subgroup G, L.Normal → L ≠ ⊥ → L.FiniteIndex)
    (za : Commute z a) (zb : Commute z (cj a y)) : z = 1 := by
  obtain ⟨L,n,i,m⟩ := central_core h gen za zb
  by_contra hz
  have ne : centralizer (L : Set G) ≠ ⊥ := fun eq => hz (mem_bot.mp (eq ▸ m))
  have j := ji _ inferInstance ne
  let A := L ⊓ centralizer (L : Set G)
  have : A.FiniteIndex := inferInstanceAs (L ⊓ centralizer (L : Set G)).FiniteIndex
  have ab : IsMulCommutative A := isMulCommutative_iff.mpr fun s t =>
    Subtype.ext (mem_centralizer_iff.mp t.property.2 _ s.property.1)
  let : CommGroup A := Group.commGroupOfCenterEqTop (center_eq_top_iff.mpr ab)
  have : Finite A := CommGroup.finite_of_fg_isMulTorsion _ ((Residual.torsion_of_five h).subgroup _)
  have nn := mul_ne_zero (Nat.card_pos (α:=A)).ne' A.index_ne_zero
  rw [Subgroup.card_mul_index] at nn
  exact hi (Nat.finite_of_card_ne_zero nn)

end Burnside.Triple

end Burnside5
