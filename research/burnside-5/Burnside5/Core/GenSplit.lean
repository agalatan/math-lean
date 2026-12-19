-- Burnside5/Core/GenSplit.lean
import Burnside5.Core.Recover

namespace Burnside5

/-!
Localized splitting, with the law assumed only in the orbit of the marked pair.
-/
namespace Burnside.GenLaw
open Words Split
open Triangle (Basis)
variable {G : Type*} [Group G] {x y : G}

def OrbitLaw (x y : G) : Prop :=
  ∀ {a b : G}, Basis x y a b → Words.omega a b = 1

structure Cond (x y : G) : Prop where
  rL : ∀ {a b : G}, Basis x y a b → L (a^2) b = L a b
  sL : ∀ {a b : G}, Basis x y a b → L a (b^2) = L a b
  kill : ∀ {a b : G}, Basis x y a b → F a b = 1
  jM : ∀ {a b : G}, Basis x y a b → M a⁻¹ b = M a b
  rd : ∀ {a b : G}, Basis x y a b → d (a^2) b = d a b
  sd : ∀ {a b : G}, Basis x y a b → d a (b^2) = (d a b)^2

private theorem pieces (h : Five G) (law : OrbitLaw x y)
    {u v : G} (p : Basis x y u v) :
    X u v = 1 ∧ Y u v = 1 ∧ M u⁻¹ v = M u v := by
  have pre {a b : G} (t : Basis x y a b) : X a b * Y a b = 1 ∧ Z a b = 1 := by
    have e := law t.reverse
    have hz : Z a⁻¹ b = (Z a b)⁻¹ := by simp only [Z, inv_inv, mul_inv_rev]
    have hx : X a⁻¹ b = X a b := by simp only [X, inv_pow, Input.jL h, jF h]
    rw [Words.omega, hx, jY h, hz] at e
    exact halves h _ _ (law t) e
  have e := (pre p.swap.reverse.swap).1
  have hx : X u v⁻¹ = X u v := by simp only [X, inv_pow, Input.iL h, iF h]
  rw [hx, iY h (Input.iL h)] at e
  have t := halves h _ _ (pre p).1 e
  exact ⟨t.1,t.2,(inv_mul_eq_one.mp (pre p).2).symm⟩

private theorem first (h : Five G) (law : OrbitLaw x y)
    {u v : G} (p : Basis x y u v) :
    L (u^2) v = L u v ∧ L u (v^2) = L u v ∧ F u v = 1 := by
  have e {a b : G} (q : Basis x y a b) : L (a^2) b = (F a b)⁻¹ * mid (L a b) (L a (b^2)) := by
    exact (mul_inv_eq_iff_eq_mul.mp (eq_inv_of_mul_eq_one_left ((pieces h law q).1)))
  have s {a b : G} (q : Basis x y a b) : L a (b^2) = L a b := by
    have d1 := e q.reverse.square.swap.square.swap
    have d2 := e q.reverse.square
    rw [fourth h, inv_inv, sigmaF h, fourth h, Input.iL h, mid_swap h] at d1
    rw [fourth h, inv_inv] at d2
    exact d1.trans d2.symm
  have r {a b : G} (q : Basis x y a b) : L (a^2) b = (F a b)⁻¹ * L a b := by
    rw [e q, s q, mid_same]
  have t := r p.square
  rw [fourth h, Input.jL h, rhoF h, r p, ← mul_assoc, ← pow_two] at t
  have z : (F u v)⁻¹ = 1 := sq_root h _ _ (by
    rw [one_pow]; exact mul_right_cancel (t.symm.trans (one_mul _).symm))
  exact ⟨by rw [r p, z, one_mul], s p, inv_eq_one.mp z⟩

theorem extract (h : Five G) (law : OrbitLaw x y) : Cond x y := by
  have sig {a b : G} (p : Basis x y a b) :
      d a (b^2) = (M a b⁻¹)⁻¹ * M a b := by
    have r : P a b⁻¹ = P a b := by simp only [P,Q,Input.iL h]
    have s : P a (b^2) = P a b := by simp only [P,Q,(first h law p).2.1]
    rw [d_eq h, s, cj_sq, fourth h, M_eq, M_eq, r, cj_inv, inv_inv]
    unfold cm; group
  have dj {a b : G} (p : Basis x y a b) : d a⁻¹ b = d a b := by
    have t := p.swap.reverse.square.swap
    have e : d a⁻¹ ((b⁻¹^2)^2) = d a ((b⁻¹^2)^2) := by
      rw [sig t.reverse, sig t, (pieces h law t.swap.reverse.swap).2.2, (pieces h law t).2.2]
    rwa [fourth h, inv_inv] at e
  have dd {a b : G} (p : Basis x y a b) : D0 a b = d a b := by rw [D0,dj p,mid_same]
  have e {a b : G} (p : Basis x y a b) : d a (b^2) = (mid (d a b) (d (a^2) b))^2 := by
    have e' := (pieces h law p).2.1
    simp only [Y, U1, V1, dd p, dd p.square, dd p.swap.square.swap] at e'
    generalize d a (b^2) = u, mid (d a b) (d (a^2) b) = v at *
    have v' : v = (u^2)⁻¹ := by
      calc
        v = u⁻¹ * (u * v * u) * u⁻¹ := by group
        _ = _ := by rw [e']; group
    rw [v', inv_pow, fourth h, inv_inv]
  have r {a b : G} (p : Basis x y a b) : d (a^2) b = d a b := by
    have t := p.swap.reverse.square.swap
    have z := e t.square
    rw [fourth h b⁻¹, inv_inv, fourth h, dj t, mid_swap h] at z
    have g := e t
    rw [fourth h, inv_inv] at g
    exact z.trans g.symm
  refine ⟨fun p => (first h law p).1, fun p => (first h law p).2.1,
    fun p => (first h law p).2.2, fun p => (pieces h law p).2.2, fun p => r p, ?_⟩
  intro a b p
  rw [e p, r p, mid_same]

theorem pairsM (h : Five G) (t : Cond x y) {u v : G} (p : Basis x y u v) (k : ℤ) :
    cm (P u⁻¹ v) ((cj v u⁻¹)^k) = cm (P u v) ((cj v u)^k) := by
  have e {b : G} (q : Basis x y u b) :
      cm (P u⁻¹ b) (cj b u⁻¹) = cm (P u b) (cj b u) := by
    rw [← M_eq, ← M_eq, t.jM q]
  have z (a : G) : (cj v a)^k = cj (v^k) a := by
    simpa [MulAut.conj_apply, cj] using (map_zpow (MulAut.conj a⁻¹) v k).symm
  rw [z, z]
  by_cases hv : v^k = 1
  · simp [hv, cj, cm]
  have f {a : G} (q : Basis x y a v) : P a (v^k) = P a v := by
    simp only [P,Q]
    rcases (power_cases h v k).resolve_left hv with b|b|b|b <;>
      simp only [b, Input.iL h, t.sL q]
  rw [← f p.reverse, ← f p]
  apply e
  rcases (power_cases h v k).resolve_left hv with b|b|b|b <;> rw [b]
  · exact p
  · exact p.swap.square.swap
  · exact p.swap.reverse.swap
  · exact p.swap.square.reverse.swap

theorem opp (h : Five G) (t : Cond x y) {u v : G} (p : Basis x y u v) (k : ℤ) :
    Commute (d u v) ((cj v u)^k * ((cj v u⁻¹)^k)⁻¹) := by
  have dj : d u⁻¹ v = d u v := by rw [← fourth h u, t.rd p.square, t.rd p]
  have eq := shift u⁻¹ v k
  rw [dj,pairsM h t p, pairsM h t p, ← shift] at eq
  change d u v * _ = _ * d u v
  calc
    _ = (cj v u)^k * cj (d u v) ((cj v u)^k) * ((cj v u⁻¹)^k)⁻¹ := by
      unfold cj; group
    _ = _ := by rw [← eq]; unfold cj; group

theorem pairs (h : Five G) (t : Cond x y) :
    Normalizer.Pairs x y (d x y) := by
  intro k
  have w := opp h t (.square .start) k
  rw [t.rd .start] at w
  unfold Normalizer.diff Normalizer.b Normalizer.c Normalizer.e Normalizer.f
  rw [cube h, show x ^ 4 = x⁻¹ from by
    apply eq_inv_of_mul_eq_one_left; rw [← pow_succ]; exact h x]
  exact ⟨opp h t .start k, w⟩

theorem recurrence (h : Five G)
    (t : Cond x y) :
    cj (d x y) ((cj y x)^2) * cj (d x y) (((cj y x)^2)⁻¹) = d x (y^2) := by
  have s : P x (y^2) = P x y := by simp only [P,Q,t.sL .start]
  rw [d_eq h, d_eq h, s, cj_sq, fourth h, inv_inv]
  generalize cj y x = v
  have t : v ^ 4 = v⁻¹ := by simpa only [← pow_mul] using fourth h v
  have t' : ∀ a : G, cj (cj a (v^2)) (v^2) = cj a v⁻¹ := by
    intro a; conv => rhs; rw [← t]
    unfold cj; group
  have q : ∀ a : G, cj (cj a (v^2)⁻¹) (v^2)⁻¹ = cj a v := by
    intro a; conv => rhs; rw [← inv_inv v, ← t]
    unfold cj; group
  have f : ∀ a b r : G, cj (a⁻¹*b) r = (cj a r)⁻¹ * cj b r := by
    intros; unfold cj; group
  rw [f, f, t', q]
  unfold cj; group

end Burnside.GenLaw

end Burnside5
