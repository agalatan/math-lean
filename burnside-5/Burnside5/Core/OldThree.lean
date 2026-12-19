-- Burnside5/Core/OldThree.lean
import Burnside5.Core.OldWords
import Burnside5.Core.OldTables
import Burnside5.Core.GenFinish

namespace Burnside5

/-!
The three earlier identities imply W = 1 in a rigid group with the
generating-pair substitution property. The two index bounds used below
are the right-coset certificates in OldTables. The equations involving
the twisted squaring map produce the twelve elements for the first bound.
-/

namespace Burnside.Old
open Subgroup Residual Tables
variable {G : Type*} [Group G] {x y : G}

/-- A product of two conjugates detects the identity in exponent five. -/
private theorem two_conjugates (h : Five G) {v a b : G}
    (e : cj v a * cj v b = 1) : v = 1 := by
  have inv : cj (cj v a) (a⁻¹*b) = (cj v a)⁻¹ := by
    rw [show cj (cj v a) (a⁻¹*b) = cj v b by unfold cj; group]
    exact eq_inv_of_mul_eq_one_right e
  have z := inv_cj h _ _ inv
  calc
    v = cj (cj v a) a⁻¹ := by unfold cj; group
    _ = 1 := by rw [z]; simp [cj]

private theorem commute_of_sq (h : Five G) {a b : G}
    (e : Commute a (b^2)) : Commute a b := by
  have f := e.pow_right 2
  rw [fourth h] at f
  simpa only [inv_inv] using f.inv_right

private theorem commute_maps (gen : closure ({x,y} : Set G) = ⊤)
    (R S : G →* G) (rx : R x = x^2) (ry : R y = y)
    (sx : S x = x) (sy : S y = y^2) (z : G) : R (S z) = S (R z) := by
  have eq : R.comp S = S.comp R := by
    apply MonoidHom.eq_of_eqOn_dense gen
    intro w hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> simp only [MonoidHom.comp_apply,sx,sy,rx,ry,map_pow]
  exact DFunLike.congr_fun eq z

/-- Transport a centralizer membership around the four powers of x. -/
private theorem spread (h : Five G) (R : G →* G) (rx : R x = x^2)
    {z : G} (rz : R z = z) (f : G → G) (mf : ∀ a, R (f a) = f (R a))
    (e : Commute (f x) z) :
    Four (centralizer ({z} : Set G)) f x := by
  have move {a : G} (ha : Commute (f a) z) : Commute (f (R a)) z := by
    simpa only [mf,rz] using ha.map R
  have h₁ := move e
  rw [rx] at h₁
  have h₂ := move h₁
  rw [map_pow,rx,fourth h] at h₂
  have h₃ := move h₂
  rw [map_inv,rx] at h₃
  exact ⟨mem_centralizer_singleton_iff.mpr e,mem_centralizer_singleton_iff.mpr h₁,
    mem_centralizer_singleton_iff.mpr h₂,mem_centralizer_singleton_iff.mpr h₃⟩

/-- A common shape for the twisting words in the first three iterates. -/
private def twist (x y a b : G) := a * x⁻¹ * b * x * y

private theorem twist_one (x y : G) : ell x y = twist x y (y^2)⁻¹ y := by
  unfold ell Words.c cm cj twist
  group

private theorem twist_step (S : G →* G) (sx : S x = x) (sy : S y = y^2) (a b : G) :
    S (twist x y a b) * ell x y = twist x y (S a) (S b * y) := by
  rw [twist_one]
  simp only [twist,map_mul,map_inv,sx,sy]
  group

private theorem twist_two (h : Five G) (S : G →* G) (sx : S x = x) (sy : S y = y^2) :
    S (ell x y) * ell x y = twist x y y (y^2)⁻¹ := by
  rw [show S (ell x y) = S (twist x y (y^2)⁻¹ y) from congrArg S (twist_one _ _)]
  rw [twist_step S sx sy,map_inv,map_pow,sy,fourth h,inv_inv]
  rw [show y^2*y = (y^2)⁻¹ by
    apply eq_inv_of_mul_eq_one_left
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h y]

private theorem twist_three (h : Five G) (S : G →* G) (sx : S x = x) (sy : S y = y^2) :
    S (twist x y y (y^2)⁻¹) * ell x y = twist x y (y^2) (y^2) := by
  rw [twist_step S sx sy,map_inv,map_pow,sy,fourth h,inv_inv,pow_two y]

private theorem iterate (S : G →* G) (t : G) {v n u : G} (e : cj v n = u) :
    cj (S v) (S n * t) = cj (S u) t := by
  rw [← e]
  simp only [cj,map_mul,map_inv,mul_inv_rev,mul_assoc]

private theorem cj_pow_two (a b : G) : cj (a^2) b = (cj a b)^2 := by
  simp only [cj,pow_two]
  group

/-- Comparing two conjugators of an R-fixed element gives the concrete
loop word in the table. The leading letter group a cancels out. -/
private theorem delta_commute (R : G →* G) (rx : R x = x^2) (ry : R y = y)
    {a b v u : G} (ra : R a = a) (rb : R b = b)
    (rv : R v = v) (ru : R u = u) (e : cj v (twist x y a b) = u) :
    Commute (delta b y x) u := by
  let n := twist x y a b
  have en : delta b y x = n⁻¹ * R n := by
    simp only [n,twist,delta,map_mul,map_inv,rx,ry,ra,rb,pow_two]
    group
  have ex : cj v (R n) = u := by
    have hh := congrArg R e
    simpa only [cj,map_mul,map_inv,rv,ru] using hh
  have hc : cj u (delta b y x) = u := by
    rw [en]
    calc
      _ = cj (cj v n) (n⁻¹ * R n) := by rw [show cj v n = u from e]
      _ = cj v (R n) := by unfold cj; group
      _ = _ := ex
  exact (Square.cm_eq_one.mp (show cm u (delta b y x) = 1 by rw [cm,hc,inv_mul_cancel])).symm

/-- The order bound applies to any element satisfying the two required
power identities, regardless of how the element is defined. -/
theorem twisted_index (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (R S : G →* G) (rx : R x = x^2) (ry : R y = y)
    (sx : S x = x) (sy : S y = y^2)
    {z : G} (rz : R z = z) (sz : cj (S z) (ell x y) = z^2) :
    (centralizer ({z} : Set G)).FiniteIndex ∧ (centralizer ({z} : Set G)).index ≤ 25 := by
  have rs := commute_maps gen R S rx ry sx sy
  have u₁ : R (S z) = S z := by rw [rs,rz]
  have u₂ : R (S (S z)) = S (S z) := by rw [rs,u₁]
  have u₃ : R (S (S (S z))) = S (S (S z)) := by rw [rs,u₂]
  have e₁ := sz
  rw [twist_one] at e₁
  have e₂ := iterate S (ell x y) sz
  rw [twist_two h S sx sy,map_pow,cj_pow_two,sz] at e₂
  have e₃ := iterate S (ell x y) e₂
  rw [twist_three h S sx sy,map_pow,map_pow,cj_pow_two,cj_pow_two,sz] at e₃
  have ri : R (y^2)⁻¹ = (y^2)⁻¹ := by rw [map_inv,map_pow,ry]
  have rq : R (y^2) = y^2 := by rw [map_pow,ry]
  have d₁ := delta_commute R rx ry ri ry u₁ (by rw [map_pow,rz]) e₁
  have d₂ := delta_commute R rx ry ry ri u₂ (by rw [map_pow,map_pow,rz]) e₂
  have d₃ := delta_commute R rx ry rq rq u₃ (by rw [map_pow,map_pow,map_pow,rz]) e₃
  have orbit {b : G} (rb : R b = b) (e : Commute (delta b y x) z) :
      Four (centralizer ({z} : Set G)) (delta b y) x := by
    apply spread h R rx rz _ _ e
    intro w
    simp only [delta,map_mul,map_inv,map_pow,rb,ry]
  exact u_index h gen (orbit ry (commute_of_sq h d₁))
    (orbit ri (commute_of_sq h (commute_of_sq h d₂)))
    (orbit rq (commute_of_sq h (commute_of_sq h (commute_of_sq h d₃))))

theorem short_index (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (R : G →* G) (rx : R x = x^2) (ry : R y = y)
    {z : G} (rz : R z = z) (e : Commute z (r x y)) :
    (centralizer ({z} : Set G)).FiniteIndex ∧ (centralizer ({z} : Set G)).index ≤ 5 := by
  apply a_index h gen
  apply spread h R rx rz _ _ e.symm
  intro w
  simp only [short,map_mul,map_inv,ry]

private theorem map_old_A (f : G →* G) (a b : G) : f (A a b) = A (f a) (f b) := by
  simp only [A,p,q,W,Words.T,Words.D,Words.c,cm,cj,map_mul,map_inv,map_pow]

private theorem map_old_U (f : G →* G) (a b : G) : f (U a b) = U (f a) (f b) := by
  simp only [U,D,t,r,cm,cj,map_old_A,map_mul,map_inv,map_pow]

private theorem kill (rig : Recover.Rigid G) (z : G)
    (hi : (centralizer ({z} : Set G)).FiniteIndex) : z = 1 := by
  apply rig (centralizer ({z} : Set G))
  intro a ha
  exact Square.cm_eq_one.mpr (mem_centralizer_singleton_iff.mp ha).symm

/-- The three marked equations force the earlier bridge word to vanish.
Only the endomorphisms squaring x and squaring y are used. -/
theorem three_of_basis (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (lift : GenLaw.BasisMaps x y) (rig : Recover.Rigid G) (e : Three x y) : W x y = 1 := by
  obtain ⟨R,rx,ry⟩ := lift (.square .start)
  obtain ⟨S,sx,sy⟩ := lift (.swap (.square (.swap .start)))
  obtain ⟨ea,eu,eb⟩ := e
  have ra : R (A x y) = A x y := by rw [map_old_A,rx,ry,ea]
  have ru : R (U x y) = U x y := by rw [map_old_U,rx,ry,eu]
  have su : cj (S (U x y)) (ell x y) = (U x y)^2 := by rw [map_old_U,sx,sy,eb]
  have hu := kill rig (U x y) (twisted_index h gen R S rx ry sx sy ru su).1
  unfold U at hu
  have hd := two_conjugates h hu
  have hc : Commute (A x y) (r x y) := by
    apply Square.cm_eq_one.mp
    calc
      _ = cj (D x y) (x^2) := by unfold D cj; group
      _ = 1 := by rw [hd]; simp [cj]
  have ha := kill rig (A x y) (short_index h gen R rx ry ra hc).1
  exact two_conjugates h ha

theorem three (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (lift : PairLifts x y) (rig : Recover.Rigid G) (e : Three x y) : W x y = 1 :=
  three_of_basis h gen (fun p => lift _ _ (basis_generates h gen p)) rig e

end Burnside.Old

end Burnside5
