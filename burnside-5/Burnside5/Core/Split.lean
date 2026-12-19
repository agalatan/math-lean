-- Burnside5/Core/Split.lean
import Burnside5.Core.Words
import Burnside5.Core.Mid
import Burnside5.Core.Input
import Burnside5.Core.Normalizer

namespace Burnside5

namespace Burnside.Split
open Burnside.Words
variable {G : Type*} [Group G]

theorem pj_symm (h : Five G) (f : G → G → G) (x y : G) : pj f x⁻¹ y = pj f x y := by
  simp only [pj, inv_inv]
  exact mid_swap h _ _

theorem piY_symm (h : Five G) (f : G → G → G) (x y : G) : piY f x y⁻¹ = piY f x y := by
  simp only [piY, inv_inv]
  exact mid_swap h _ _

theorem prho_symm (h : Five G) (f : G → G → G) (x y : G) :
    prho (pj f) (x^2) y = prho (pj f) x y := by
  rw [prho, fourth h, pj_symm h]
  exact mid_swap h _ _

theorem rhoF (h : Five G) (x y : G) : F (x^2) y = F x y := by
  simp only [F, piAll, psigma, piY, prho_symm h]

theorem sigmaF (h : Five G) (x y : G) : F x (y^2) = F x y := by
  rw [F, piAll, psigma, fourth h, piY_symm h]
  exact mid_swap h _ _

theorem iF (h : Five G) (x y : G) : F x y⁻¹ = F x y := by
  rw [← fourth h y, sigmaF h, sigmaF h]

theorem jF (h : Five G) (x y : G) : F x⁻¹ y = F x y := by
  rw [← fourth h x, rhoF h, rhoF h]

theorem M_eq (x y : G) : M x y = cm (P x y) (cj y x) := by
  unfold M cm P cj
  group

theorem cj_sq (u v : G) : cj (u^2) v = (cj u v)^2 := by
  simp only [cj, pow_two]
  group

theorem cj_inv (u v : G) : cj u⁻¹ v = (cj u v)⁻¹ := by simp [cj, mul_assoc]

theorem cube (h : Five G) (a : G) : a^3 = (a^2)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add]; exact h a

theorem d_eq (h : Five G) (x y : G) :
    d x y = (cj (P x y) ((cj y x)^2))⁻¹ * cj (P x y) (((cj y x)^2)⁻¹) := by
  rw [d, M_eq, ← cube h]
  generalize cj y x = v
  unfold cm cj
  group

theorem i_d (h : Five G) (iL : ∀ a b : G, L a b⁻¹ = L a b) (x y : G) :
    d x y⁻¹ = (d x y)⁻¹ := by
  have t : P x y⁻¹ = P x y := by simp only [P, Q, iL]
  rw [d_eq h, d_eq h, t, cj_inv, inv_pow, inv_inv, mul_inv_rev, inv_inv]

theorem iY (h : Five G) (iL : ∀ a b : G, L a b⁻¹ = L a b) (x y : G) :
    Y x y⁻¹ = (Y x y)⁻¹ := by
  have hi : ∀ a b : G, D0 a b⁻¹ = (D0 a b)⁻¹ := by
    intro a b; rw [D0, i_d h iL, i_d h iL, mid_inv]; rfl
  simp only [Y, U1, V1, inv_pow, hi, mid_inv, mul_inv_rev, mul_assoc]

theorem jY (h : Five G) (x y : G) : Y x⁻¹ y = Y x y := by
  have hj : ∀ a b : G, D0 a⁻¹ b = D0 a b := pj_symm h d
  simp only [Y, U1, V1, inv_pow, hj]

theorem halves (h : Five G) (u v : G) (a : u * v = 1) (b : u * v⁻¹ = 1) :
    u = 1 ∧ v = 1 := by
  have t := no_two h v (mul_left_cancel (a.trans b.symm))
  rw [t, mul_one] at a
  exact ⟨a,t⟩

theorem factors (h : Five G)
    (jL : ∀ a b : G, L a⁻¹ b = L a b) (iL : ∀ a b : G, L a b⁻¹ = L a b)
    (law : ∀ a b : G, Words.omega a b = 1) (x y : G) :
    X x y = 1 ∧ Y x y = 1 ∧ M x⁻¹ y = M x y := by
  have pre (a b : G) : X a b * Y a b = 1 ∧ Z a b = 1 := by
    have e := law a⁻¹ b
    have hz : Z a⁻¹ b = (Z a b)⁻¹ := by simp only [Z, inv_inv, mul_inv_rev]
    have hx : X a⁻¹ b = X a b := by simp only [X, inv_pow, jL, jF h]
    rw [Words.omega, hx, jY h, hz] at e
    exact halves h _ _ (law a b) e
  have e := (pre x y⁻¹).1
  have hx : X x y⁻¹ = X x y := by simp only [X, inv_pow, iL, iF h]
  rw [hx, iY h iL] at e
  have t := halves h _ _ (pre x y).1 e
  exact ⟨t.1,t.2,(inv_mul_eq_one.mp (pre x y).2).symm⟩

theorem powerL (h : Five G) (jL : ∀ a b : G, L a⁻¹ b = L a b)
    (iL : ∀ a b : G, L a b⁻¹ = L a b) (hx : ∀ a b : G, X a b = 1) (x y : G) :
    L (x^2) y = L x y ∧ L x (y^2) = L x y ∧ F x y = 1 := by
  have e (a b : G) : L (a^2) b = (F a b)⁻¹ * mid (L a b) (L a (b^2)) := by
    exact (mul_inv_eq_iff_eq_mul.mp (eq_inv_of_mul_eq_one_left (hx a b)))
  have s (a b : G) : L a (b^2) = L a b := by
    have d1 := e ((a⁻¹)^2) (b^2)
    have d2 := e ((a⁻¹)^2) b
    rw [fourth h, inv_inv, sigmaF h, fourth h, iL, mid_swap h] at d1
    rw [fourth h, inv_inv] at d2
    exact d1.trans d2.symm
  have r (a b : G) : L (a^2) b = (F a b)⁻¹ * L a b := by
    rw [e, s, mid_same]
  have t := r (x^2) y
  rw [fourth h, jL, rhoF h, r x y, ← mul_assoc, ← pow_two] at t
  have z : (F x y)⁻¹ = 1 := sq_root h _ _ (by
    rw [one_pow]; exact mul_right_cancel (t.symm.trans (one_mul _).symm))
  exact ⟨by rw [r, z, one_mul], s _ _, inv_eq_one.mp z⟩

theorem sigma_d (h : Five G) (iL : ∀ a b : G, L a b⁻¹ = L a b)
    (sL : ∀ a b : G, L a (b^2) = L a b) (x y : G) :
    d x (y^2) = (M x y⁻¹)⁻¹ * M x y := by
  have r : P x y⁻¹ = P x y := by simp only [P,Q,iL]
  have s : P x (y^2) = P x y := by simp only [P,Q,sL]
  rw [d_eq h, s, cj_sq, fourth h, M_eq, M_eq, r, cj_inv, inv_inv]
  unfold cm; group

theorem recurrence (h : Five G)
    (sL : ∀ a b : G, L a (b^2) = L a b) (x y : G) :
    cj (d x y) ((cj y x)^2) * cj (d x y) (((cj y x)^2)⁻¹) = d x (y^2) := by
  have s : P x (y^2) = P x y := by simp only [P,Q,sL]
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

theorem powerD (h : Five G) (iL : ∀ a b : G, L a b⁻¹ = L a b)
    (sL : ∀ a b : G, L a (b^2) = L a b)
    (jM : ∀ a b : G, M a⁻¹ b = M a b) (hy : ∀ a b : G, Y a b = 1) (x y : G) :
    d (x^2) y = d x y ∧ d x (y^2) = (d x y)^2 := by
  have dj (a b : G) : d a⁻¹ b = d a b := by
    have e : d a⁻¹ ((b⁻¹^2)^2) = d a ((b⁻¹^2)^2) := by
      rw [sigma_d h iL sL, sigma_d h iL sL a, jM, jM]
    rwa [fourth h, inv_inv] at e
  have dd (a b : G) : D0 a b = d a b := by rw [D0,dj,mid_same]
  have e (a b : G) : d a (b^2) = (mid (d a b) (d (a^2) b))^2 := by
    have e' := hy a b
    simp only [Y, U1, V1, dd] at e'
    generalize d a (b^2) = u, mid (d a b) (d (a^2) b) = v at *
    have v' : v = (u^2)⁻¹ := by
      calc
        v = u⁻¹ * (u * v * u) * u⁻¹ := by group
        _ = _ := by rw [e']; group
    rw [v', inv_pow, fourth h, inv_inv]
  have r (a b : G) : d (a^2) b = d a b := by
    have z := e (a^2) (b⁻¹^2)
    rw [fourth h b⁻¹, inv_inv, fourth h, dj, mid_swap h] at z
    have g := e a (b⁻¹^2)
    rw [fourth h, inv_inv] at g
    exact z.trans g.symm
  exact ⟨r x y, by rw [e, r, mid_same]⟩

structure Conditions (G : Type*) [Group G] : Prop where
  rL : ∀ a b : G, L (a^2) b = L a b
  sL : ∀ a b : G, L a (b^2) = L a b
  kill : ∀ a b : G, F a b = 1
  jM : ∀ a b : G, M a⁻¹ b = M a b
  rd : ∀ a b : G, d (a^2) b = d a b
  sd : ∀ a b : G, d a (b^2) = (d a b)^2

theorem extract (h : Five G) (law : ∀ a b : G, Words.omega a b = 1) :
    Conditions G := by
  have t := factors h (Input.jL h) (Input.iL h) law
  have p := powerL h (Input.jL h) (Input.iL h) (fun a b => (t a b).1)
  have e := powerD h (Input.iL h) (fun a b => (p a b).2.1)
    (fun a b => (t a b).2.2) (fun a b => (t a b).2.1)
  exact ⟨fun a b => (p a b).1, fun a b => (p a b).2.1, fun a b => (p a b).2.2,
    fun a b => (t a b).2.2, fun a b => (e a b).1, fun a b => (e a b).2⟩

theorem build (h : Five G) (t : Conditions G) (a b : G) : Words.omega a b = 1 := by
  have dj (x y : G) : d x⁻¹ y = d x y := by rw [← fourth h x, t.rd, t.rd]
  have dd (x y : G) : D0 x y = d x y := by rw [D0,dj,mid_same]
  simp only [Words.omega, X, Y, Z, U1, V1, dd, t.rd, t.sd, t.rL, t.sL, t.kill, t.jM,
    mid_same, inv_mul_cancel, mul_inv_cancel, one_mul, mul_one]
  rw [← pow_succ, ← pow_add]
  exact h _


theorem power_cases (h : Five G) (y : G) (k : ℤ) :
    y^k = 1 ∨ y^k = y ∨ y^k = y^2 ∨ y^k = y⁻¹ ∨ y^k = (y^2)⁻¹ := by
  have ep : y^k = y^(k%5) := by
    conv => lhs; rw [← Int.emod_add_mul_ediv k 5]
    rw [zpow_add, zpow_mul, show y^(5:ℤ)=1 by exact_mod_cast h y, one_zpow, mul_one]
  rw [ep]
  have lo : 0 ≤ k%5 := Int.emod_nonneg _ (by decide)
  have hi : k%5 < 5 := Int.emod_lt_of_pos _ (by decide)
  interval_cases k%5 <;> norm_num [cube h, show y ^ 4 = y⁻¹ from by
    apply eq_inv_of_mul_eq_one_left; rw [← pow_succ]; exact h y]

theorem pairsM (h : Five G) (t : Conditions G) (x y : G) (k : ℤ) :
    cm (P x⁻¹ y) ((cj y x⁻¹)^k) = cm (P x y) ((cj y x)^k) := by
  have e : ∀ a b : G, cm (P a⁻¹ b) (cj b a⁻¹) = cm (P a b) (cj b a) := by
    intro a b; rw [← M_eq, ← M_eq, t.jM]
  have z (a : G) : (cj y a)^k = cj (y^k) a := by
    simpa [MulAut.conj_apply, cj] using (map_zpow (MulAut.conj a⁻¹) y k).symm
  rw [z, z]
  by_cases u : y^k = 1
  · simp [u, cj, cm]
  have f (a : G) : P a (y^k) = P a y := by
    simp only [P,Q]
    rcases (power_cases h y k).resolve_left u with b|b|b|b <;>
      simp only [b, Input.iL h, t.sL]
  rw [← f, ← f x, e]

theorem shift (x y : G) (k : ℤ) :
    cj (d x y) ((cj y x)^k) =
      (cm (P x y) ((cj y x)^(k+2)))⁻¹ * cm (P x y) ((cj y x)^(k+3)) := by
  rw [d,M_eq]
  generalize cj y x = v
  unfold cm cj
  group

theorem opp (h : Five G) (t : Conditions G) (x y : G) (k : ℤ) :
    Commute (d x y) ((cj y x)^k * ((cj y x⁻¹)^k)⁻¹) := by
  have dj : d x⁻¹ y = d x y := by rw [← fourth h x, t.rd, t.rd]
  have eq := shift x⁻¹ y k
  rw [dj,pairsM h t, pairsM h t, ← shift] at eq
  change d x y * _ = _ * d x y
  calc
    _ = (cj y x)^k * cj (d x y) ((cj y x)^k) * ((cj y x⁻¹)^k)⁻¹ := by
      unfold cj; group
    _ = _ := by rw [← eq]; unfold cj; group

theorem pairs (h : Five G) (t : Conditions G) (x y : G) :
    Normalizer.Pairs x y (d x y) := by
  intro k
  have w := opp h t (x^2) y k
  rw [t.rd] at w
  unfold Normalizer.diff Normalizer.b Normalizer.c Normalizer.e Normalizer.f
  rw [cube h, show x ^ 4 = x⁻¹ from by
    apply eq_inv_of_mul_eq_one_left; rw [← pow_succ]; exact h x]
  exact ⟨opp h t x y k, w⟩
end Burnside.Split

end Burnside5
