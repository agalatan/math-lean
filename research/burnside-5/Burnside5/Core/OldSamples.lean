-- Burnside5/Core/OldSamples.lean
import Burnside5.Core.OldBridge
import Burnside5.Core.FC

namespace Burnside5

/-!
Eighty explicit evaluations of W suffice for a fixed marking,
without any universal property of the marked group. The result uses
finite conjugacy of the values, as W can be nontrivial in finite groups.
-/
namespace Burnside.Old
open Subgroup Residual

variable {G : Type*} [Group G] {x y : G}

def sign (x : G) (i : Bool) := if i then x⁻¹ else x

def sample (u v : G) (m : Fin 5) (i j : Bool) : G :=
  W (sign u i) (sign ((sign u i)^m.val * v) j)

def Twenty (P : G → Prop) (u v : G) : Prop :=
  ∀ (m : Fin 5) (i j : Bool), P (sample u v m i j)

def Eighty (P : G → Prop) (x y : G) : Prop :=
  Twenty P x y ∧ Twenty P y x ∧ Twenty P (x*y) x ∧
  Twenty P (x⁻¹*y) x

private theorem W_conj (x y : G) : W (cj x y) y⁻¹ = cj (W x y⁻¹) y := by
  let f := (MulAut.conj y⁻¹).toMonoidHom
  have hx : f x = cj x y := by simp [f,cj]
  have hy : f y⁻¹ = y⁻¹ := by simp [f]
  have h : f (W x y⁻¹) = W (f x) (f y⁻¹) := by
    simp only [W,Words.T,Words.D,Words.c,cm,cj,map_inv,map_mul]
  rw [hx,hy] at h
  simpa only [f,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv,cj] using h.symm

private theorem direct_reflect (h : ∀ j : Bool, W x (sign y j) = 1) (r : Bool) :
    Commute (Words.T x y) (reflected x y r) := by
  cases r with
  | false => exact Square.cm_eq_one.mp (h false)
  | true =>
    have e : W (cj x y) y⁻¹ = 1 := by rw [W_conj,show W x y⁻¹ = 1 from h true]; simp [cj]
    have t := Triangle.cj_comm (Square.cm_eq_one.mp e) (Words.D x y)
    rw [reflect_T] at t
    exact t

private theorem direct_shift (h : Five G)
    (test : Twenty (· = 1) x y) (i : Bool) (m : ℕ) (r : Bool) :
    Commute (Words.T (sign x i) y) (shifted (sign x i) y m r) := by
  let a := sign x i
  have eq : a^(m % 5) = a^m := by
    conv_rhs => rw [← Nat.mod_add_div m 5,pow_add,pow_mul,h,one_pow,mul_one]
  have w (j : Bool) : W a (sign (a^m*y) j) = 1 := by
    rw [← eq]
    exact test ⟨m%5,Nat.mod_lt _ (by decide)⟩ i j
  have t := direct_reflect w r
  rw [shear_T] at t
  exact t

theorem direct_orbit (h : Five G) (test : Twenty (· = 1) x y)
    (m : ℕ) (e r : Bool) : Commute (Words.T x y) (orbit x y m e r) := by
  cases e with
  | false => exact direct_shift h test false m r
  | true =>
    have t := Triangle.cj_comm (direct_shift h test true m r)
      (x^2 * Words.c x y * Words.D x y)
    rw [show sign x true = x⁻¹ from rfl, invert_T, Commute.inv_left_iff] at t
    exact t

theorem twenty_suffice (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (rig : Recover.Rigid G) (test : Twenty (· = 1) x y) :
    Commute (Words.c x y) (Words.D x y) := by
  let H := centralizer ({Words.T x y} : Set G)
  have : H.FiniteIndex := table h gen H
    (mem_centralizer_singleton_iff.mpr (Commute.refl _))
    (fun m i r => mem_centralizer_singleton_iff.mpr (direct_orbit h test m i r).symm)
  exact Square.cm_eq_one.mp (rig H _ (fun _ hz =>
    Square.cm_eq_one.mpr (mem_centralizer_singleton_iff.mp hz).symm))

private theorem unflip {a b : G} (h : Commute a⁻¹ (cj a⁻¹ b)) :
    Commute a (cj a b) := by
  rw [show cj a⁻¹ b = (cj a b)⁻¹ by unfold cj; group,
    Commute.inv_left_iff,Commute.inv_right_iff] at h
  exact h

theorem eighty_suffice (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (rig : Recover.Rigid G) (test : Eighty (· = 1) x y) : cm x y = 1 := by
  obtain ⟨ta,tb,tc,td⟩ := test
  have ha := twenty_suffice h gen rig ta
  have hb := twenty_suffice h (basis_generates h gen (.swap .start)) rig tb
  have hc := twenty_suffice h (basis_generates h gen (.swap (.shear .start))) rig tc
  have hd := twenty_suffice h (x := x⁻¹*y) (y := x) (by
    simpa only [inv_inv] using basis_generates h gen
      (.swap (.reverse (.shear (.reverse .start))))) rig td
  unfold Words.D at hd
  rw [show Words.c (x⁻¹*y) x = (cm x y)⁻¹ by unfold Words.c cm cj; group] at hd
  have invEdge := Triangle.cj_comm (unflip hd).symm (y⁻¹*x)
  rw [show cj (cj (cm x y) (x⁻¹*y)) (y⁻¹*x) = cm x y by unfold cj; group] at invEdge
  have := (Square.six_index h gen).1
  apply rig (closure (Square.six x y))
  refine Square.six_centralize (Commute.refl _) ha ?_ ?_ ?_ ?_
  · unfold Words.D at hb
    rw [show Words.c y x = (cm x y)⁻¹ by unfold Words.c cm cj; group] at hb
    exact unflip hb
  · unfold Words.D at hc
    rw [show Words.c (x*y) x = (cm x y)⁻¹ by unfold Words.c cm cj; group] at hc
    exact unflip hc
  · exact unflip hd
  · exact invEdge

theorem map_sample {H : Type*} [Group H] (f : G →* H) (a b : G)
    (m : Fin 5) (i j : Bool) : f (sample a b m i j) = sample (f a) (f b) m i j := by
  have s (a : G) (k : Bool) : f (sign a k) = sign (f a) k := by cases k <;> simp [sign]
  simp only [sample,W,Words.T,Words.D,Words.c,cm,cj,map_inv,map_mul,map_pow,s]

/-- At each of the four ordered pairs (x,y), (y,x), (xy,x), (x⁻¹y,x),
test W(a, (aᵐv)^{±1}) for a = u^{±1} and m = 0,...,4.
The tests impose no prior bound on conjugacy class size. -/
theorem finite_iff_eighty (h : Five G) (gen : closure ({x,y} : Set G) = ⊤) :
    Finite G ↔ Eighty (fun z => (conjugatesOf z).Finite) x y := by
  constructor
  · intro _
    have all (a b : G) : Twenty (fun z => (conjugatesOf z).Finite) a b :=
      fun _ _ _ => Set.toFinite _
    exact ⟨all _ _,all _ _,all _ _,all _ _⟩
  intro test
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  let q := QuotientGroup.mk' (FC.radical G)
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have gq := generated_of_surjective gen q sur
  have rig := FC.rigid h
  apply FC.finite_of_trivial
  apply FC.trivial_of_commute rig gq
  apply eighty_suffice (five_of_surjective h q sur) gq rig
  have pass {a b : G} (t : Twenty (fun z => (conjugatesOf z).Finite) a b) :
      Twenty (· = 1) (q a) (q b) := by
    intro m i j
    rw [← map_sample]
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [FC.radical_iff_finiteIndex h,FC.finiteIndex_iff_finite_conjugates]
    exact t m i j
  obtain ⟨ta,tb,tc,td⟩ := test
  exact ⟨pass ta,pass tb,by simpa only [map_mul] using pass tc,
    by simpa only [map_mul,map_inv] using pass td⟩

end Burnside.Old

end Burnside5
