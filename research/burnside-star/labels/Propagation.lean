-- codex-2f29
import Burnside5.Core.Free

namespace Burnside5.Burnside.StepCentralizer
open Subgroup
variable {G : Type} [Group G]

abbrev A (g : G) := MulAut.conj g

private theorem product (a b x : G) : A (a*b) x = A a (A b x) := by
  simp only [A, MulAut.conj_apply, mul_inv_rev, mul_assoc]

private theorem cancel (a x : G) : A a⁻¹ (A a x) = x := by
  rw [← product, inv_mul_cancel]; simp [A]

private theorem cancel' (a x : G) : A a (A a⁻¹ x) = x := by
  rw [← product, mul_inv_cancel]; simp [A]

private theorem fix {a x : G} (h : Commute a x) : A a x = x := by
  rw [A, MulAut.conj_apply, h.eq, mul_inv_cancel_right]

private theorem row (h : Five G) (g x : G) :
    A g⁻¹ (A g⁻¹ x) * A g⁻¹ x * x * A g x * A g (A g x) = 1 := by
  calc
    _ = (g ^ 2)⁻¹ * (x*g)^5 * (g^5)⁻¹ * g^2 := by
      simp only [A, MulAut.conj_apply, pow_succ, pow_zero, one_mul]
      group
    _ = 1 := by rw [h, h]; simp

/-- A common centralizer of the middle three terms fixes the next term. -/
theorem next (h : Five G) (d g x : G) (p : Commute d (A g⁻¹ x))
    (q : Commute d x) (r : Commute d (A g x)) :
    Commute d (A g (A g x)) := by
  have e := row h (d*g) x
  simp only [mul_inv_rev, product, fix q.inv_left, fix p.inv_left, fix r] at e
  have u := mul_left_cancel (e.trans (row h g x).symm)
  exact show d * _ = _ * d by simpa [A] using congrArg (· * d) u

private def LocalFix (P : Subgroup G) (g z d : G) : Prop :=
  Commute d z ∧ ∀ p ∈ P, Commute d (A p (A g z))

private theorem change_point (d a x : G) (h : Commute d (A a x)) :
    Commute (A a⁻¹ d) x := by
  simpa only [cancel] using h.map (A a⁻¹)

private theorem local_move {P : Subgroup G} {g z d p : G}
    (fixes : ∀ a ∈ P, Commute a z) (hp : p ∈ P) (ok : LocalFix P g z d) :
    LocalFix P g z (A p⁻¹ d) := by
  refine ⟨change_point _ _ _ (by rw [fix (fixes p hp)]; exact ok.1), ?_⟩
  intro b hb
  apply change_point
  rw [← product]
  exact ok.2 _ (P.mul_mem hp hb)

private theorem self_edge {P : Subgroup G} {g z d : G} (ok : LocalFix P g z d) :
    Commute d (A g z) := by simpa [A] using ok.2 1 P.one_mem

private theorem local_advance {P : Subgroup G} {g z d : G} (h : Five G)
    (fixes : ∀ a ∈ P, Commute a z) (skip : ∃ c ∈ P, A g (A g z) = A c (A g z))
    (ok : LocalFix P g z d) : LocalFix P g z (A g⁻¹ d) := by
  have back (p : G) (hp : p ∈ P) : Commute (A p⁻¹ d) (A g⁻¹ z) := by
    have m := local_move fixes hp ok
    obtain ⟨c,hc,e⟩ := skip
    have u := next h (A p⁻¹ d) g⁻¹ (A g z)
      (by rw [inv_inv, e]; exact m.2 c hc) (self_edge m) (by rw [cancel]; exact m.1)
    rwa [cancel] at u
  refine ⟨change_point _ _ _ (self_edge ok), ?_⟩
  intro p hp
  apply change_point
  have u := next h d (g*p) z (by
    rw [mul_inv_rev, product]
    simpa only [inv_inv, cancel] using (back p⁻¹ (P.inv_mem hp)).map (A p⁻¹))
    ok.1 (by rw [product, fix (fixes p hp)]; exact self_edge ok)
  simpa only [product, fix (fixes p hp)] using u

/-- Local commutation propagates to all conjugates, for an arbitrary
subgroup fixing the base and moving one neighbor two steps along the row. -/
theorem propagate (h : Five G) (P : Subgroup G) (g z d : G)
    (fixes : ∀ a ∈ P, Commute a z) (skip : ∃ c ∈ P, A g (A g z) = A c (A g z))
    (ok : Commute d z ∧ ∀ p ∈ P, Commute d (A p (A g z)))
    (gen : closure (insert g⁻¹ (P : Set G)) = ⊤) (x : G) : Commute d (A x z) := by
  have keep : ∀ x ∈ closure (insert g⁻¹ (P : Set G)), ∀ b,
      LocalFix P g z b → LocalFix P g z (A x b) := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem a ha =>
      intro b hb
      rcases ha with rfl | ha
      · exact local_advance h fixes skip hb
      · simpa only [inv_inv] using local_move fixes (P.inv_mem ha) hb
    | one =>
      intro b hb
      simpa only [A, map_one, MulAut.one_apply] using hb
    | mul a b _ _ ha hb =>
      intro v hv
      rw [product]
      exact ha _ (hb _ hv)
    | inv a _ ha =>
      intro v hv
      have e : a*a*(a*a) = a⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using h a
      rw [← e, product, product, product]
      exact ha _ (ha _ (ha _ (ha _ hv)))
  have m := keep x⁻¹ (by rw [gen]; exact mem_top _) d ok
  simpa only [cancel'] using m.1.map (A x)

/-- A single commuting edge for a label in the center of the step subgroup
forces its entire normal closure to be abelian. -/
theorem abelian (h : Five G) (t c z : G) (gen : closure ({t,c} : Set G) = ⊤)
    (cz : Commute c z) (yz : Commute (t^2 * c * t⁻¹) z)
    (edge : Commute z (t⁻¹ * z * t)) :
    IsMulCommutative (normalClosure ({z} : Set G)) := by
  let P := centralizer ({z} : Set G)
  have hc : c ∈ P := mem_centralizer_singleton_iff.mpr cz
  have fixes : ∀ a ∈ P, Commute a z := fun _ ha => mem_centralizer_singleton_iff.mp ha
  have skip : ∃ b ∈ P, A t⁻¹ (A t⁻¹ z) = A b (A t⁻¹ z) := by
    refine ⟨c, hc, ?_⟩
    calc
      _ = A t⁻¹ (A t⁻¹ (A (t^2 * c * t⁻¹) z)) := by rw [fix yz]
      _ = _ := by simp only [A,MulAut.conj_apply,pow_two]; group
  have ok : Commute z z ∧ ∀ p ∈ P, Commute z (A p (A t⁻¹ z)) := by
    refine ⟨Commute.refl _, ?_⟩
    intro p hp
    have e : Commute z (A t⁻¹ z) := by simpa [A] using edge
    simpa only [fix (fixes p hp)] using e.map (A p)
  have gs : closure (insert (t⁻¹)⁻¹ (P : Set G)) = ⊤ := by
    rw [inv_inv]
    exact top_unique (gen ▸ closure_mono (show ({t,c} : Set G) ⊆ insert t (P : Set G) by
      exact Set.pair_subset_iff.mpr ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ hc⟩))
  apply Subgroup.isMulCommutative_closure
  intro a ha b hb _
  obtain ⟨r₁, hr₁, e₁⟩ := Group.mem_conjugatesOfSet_iff.mp ha
  obtain ⟨r₂, hr₂, e₂⟩ := Group.mem_conjugatesOfSet_iff.mp hb
  obtain ⟨u, rfl⟩ := isConj_iff.mp e₁
  obtain ⟨v, rfl⟩ := isConj_iff.mp e₂
  rw [show r₁ = z from hr₁, show r₂ = z from hr₂]
  have w := (propagate h P t⁻¹ z z fixes skip ok gs (u⁻¹*v)).map (A u)
  rw [product, cancel'] at w
  exact w

#print axioms propagate
#print axioms abelian

private theorem solve (u v X Y : G) (xy : Commute X Y)
    (eq : u * A X v = A Y (u*v)) :
    A u X = Y * A (u*v) (X*Y⁻¹) := by
  rw [xy.inv_right.eq]
  simp only [A, MulAut.conj_apply] at eq ⊢
  convert congrArg (fun w => w * X * v⁻¹ * u⁻¹) eq using 1 <;> group

private theorem comm {g a b : G} (e : g = a*b) (e₂ : g^2 = a^2*b^2) : Commute b a := by
  rw [e, pow_two, pow_two, pow_two] at e₂
  exact show b*a = a*b by
    convert congrArg (fun z => a⁻¹*z*b⁻¹) e₂ using 1 <;> group

private theorem transfer (p u L X : G) (l : Commute p L) (x : Commute p X)
    (h : Commute (A (A p u) L) X) : Commute (A u L) X := by
  have e : A (A p u) L = A p (A u L) := by
    rw [show A p u = p*u*p⁻¹ from rfl, product, product, fix l.inv_left]
  rw [e] at h
  simpa only [cancel, fix x.inv_left] using h.map (A p⁻¹)

/-- A stabilizer element that shifts the other two points of a split
relation by central directions forces a commuting conjugate. -/
theorem displacement (u v r s h X Y : G)
    (uv : u*v = r) (sv : A s u = v) (hr : A h u = r)
    (sx : Commute s X) (sy : Commute s Y) (hx : Commute h X) (hy : Commute h Y)
    (xy : Commute X Y)
    (e : u * A X v = A Y r)
    (e₂ : u * A (X^2) v = A (Y^2) r) :
    Commute (A u (X * Y⁻¹)) (X * Y⁻¹) := by
  let L := X * Y⁻¹
  have a : A u X = Y * A r L := by rw [← uv] at e ⊢; exact solve _ _ _ _ xy e
  have b : (A u X)^2 = Y^2 * (A r L)^2 := by
    rw [← map_pow, ← map_pow]
    unfold L
    rw [xy.inv_right.mul_pow, inv_pow, ← uv]
    rw [← uv] at e₂
    exact solve _ _ _ _ ((xy.pow_left 2).pow_right 2) e₂
  have e' : X = A u⁻¹ Y * A v L := by
    have d := congrArg (A u⁻¹) a
    rw [cancel,map_mul,← uv, product, cancel] at d
    exact d
  have e'₂ : X^2 = (A u⁻¹ Y)^2 * (A v L)^2 := by
    have d := congrArg (A u⁻¹) b
    rw [map_pow, cancel,map_mul,map_pow,map_pow,← uv, product, cancel] at d
    exact d
  have cr : Commute (A r L) Y := comm a b
  have cv : Commute (A v L) X := by
    rw [e']
    exact (comm e' e'₂).mul_right (Commute.refl _)
  rw [← sv] at cv
  rw [← hr] at cr
  exact (transfer s u L X (sx.mul_right sy.inv_right) sx cv).mul_right
    (transfer h u L Y (hx.mul_right hy.inv_right) hy cr).inv_right

#print axioms displacement
end Burnside5.Burnside.StepCentralizer
