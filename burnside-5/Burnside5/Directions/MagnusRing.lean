-- Burnside5/Directions/MagnusRing.lean
import Burnside5.Directions.WordFilter
import Mathlib.Data.ZMod.Basic

/-! Noncommutative truncated series with coefficients indexed by binary words. -/
namespace Burnside.Magnus
abbrev W := List Bool
variable {K : Type*} [CommRing K] {d : ℕ}

def C (f g : W → K) : W → K
  | [] => f [] * g []
  | a::w => f [] * g (a::w) + C (fun u => f (a::u)) g w

theorem C_left (f g h : W → K) (w : W) :
    C (fun v => f v + g v) h w = C f h w + C g h w := by
  induction w generalizing f g with
  | nil => simp [C,add_mul]
  | cons a w ih => simp only [C,add_mul,ih]; abel

theorem C_right (f g h : W → K) (w : W) :
    C h (fun v => f v + g v) w = C h f w + C h g w := by
  induction w generalizing h with
  | nil => simp [C,mul_add]
  | cons a w ih => simp only [C, mul_add, ih]; abel

theorem C_scale (k : K) (f g : W → K) (w : W) :
    C (fun v => k * f v) g w = k * C f g w := by
  induction w generalizing f with
  | nil => simp [C,mul_assoc]
  | cons a w ih => simp only [C, mul_add, mul_assoc, ih]

theorem C_assoc (f g h : W → K) (w : W) :
    C (C f g) h w = C f (C g h) w := by
  induction w generalizing f with
  | nil => simp [C,mul_assoc]
  | cons a w ih =>
    simp only [C, C_left, C_scale, ih, add_assoc, mul_assoc, mul_add]

theorem C_congr (f f' g g' : W → K) (w : W)
    (hf : ∀ t : W, t.length ≤ w.length → f t = f' t)
    (hg : ∀ t : W, t.length ≤ w.length → g t = g' t) :
    C f g w = C f' g' w := by
  induction w generalizing f f' with
  | nil => simp [C, hf [] (by simp), hg [] (by simp)]
  | cons a w ih =>
    rw [C, C, hf [] (by simp), hg _ le_rfl]
    congr 1
    exact ih _ _ (fun t ht => hf _ (by simpa using ht)) (fun t ht => hg t (by simp; omega))

def E : W → K
  | [] => 1
  | _::_ => 0

theorem C_one (f : W → K) (w : W) : C f E w = f w := by
  induction w generalizing f with
  | nil => simp [C,E]
  | cons a w ih => simp [C,E,ih]

theorem zero_C (f : W → K) (w : W) : C (fun _ => 0) f w = 0 := by
  induction w with
  | nil => simp [C]
  | cons a t ih => simpa [C] using ih

theorem one_C (f : W → K) (w : W) : C E f w = f w := by
  cases w with
  | nil => simp [C,E]
  | cons a w => simpa [C,E] using zero_C f w

structure Series (d : ℕ) (K : Type*) [CommRing K] where
  cf : W → K
  cutoff : ∀ w, d < w.length → cf w = 0

namespace Series
def trunc (d : ℕ) (f : W → K) : Series d K where
  cf w := if w.length ≤ d then f w else 0
  cutoff w h := ite_eq_right (by omega)

instance : Zero (Series d K) := ⟨⟨fun _ => 0, fun _ _ => rfl⟩⟩
instance : One (Series d K) := ⟨trunc d E⟩
instance : Add (Series d K) := ⟨fun a b =>
  ⟨fun w => a.cf w + b.cf w, fun w h => by simp [a.cutoff w h,b.cutoff w h]⟩⟩
instance : Neg (Series d K) := ⟨fun a =>
  ⟨fun w => -a.cf w, fun w h => by simp [a.cutoff w h]⟩⟩
instance : Mul (Series d K) := ⟨fun a b => trunc d (C a.cf b.cf)⟩

@[ext] theorem ext {a b : Series d K}
    (h : ∀ w : W, w.length ≤ d → a.cf w = b.cf w) : a = b := by
  have hh : a.cf = b.cf := by
    funext w
    by_cases hw : w.length ≤ d
    · exact h w hw
    · rw [a.cutoff w (by omega), b.cutoff w (by omega)]
  cases a; cases b; congr

@[simp] theorem zero_cf (w : W) : (0 : Series d K).cf w = 0 := rfl
@[simp] theorem one_cf (w : W) : (1 : Series d K).cf w = E w := by
  cases w <;> simp [show (1 : Series d K) = trunc d E from rfl, trunc, E]
@[simp] theorem add_cf (a b : Series d K) (w : W) :
    (a+b).cf w = a.cf w + b.cf w := rfl
@[simp] theorem neg_cf (a : Series d K) (w : W) :
    (-a).cf w = -a.cf w := rfl
theorem mul_cf (a b : Series d K) {w : W} (hw : w.length ≤ d) :
    (a*b).cf w = C a.cf b.cf w := ite_eq_left hw

theorem assoc (a b c : Series d K) : a*b*c = a*(b*c) := by
  apply ext
  intro w hw
  rw [mul_cf _ _ hw, mul_cf _ _ hw]
  exact (C_congr _ (C a.cf b.cf) _ c.cf w
    (fun _ h => mul_cf _ _ (h.trans hw)) (fun _ _ => rfl)).trans
    ((C_assoc _ _ _ _).trans (C_congr _ _ _ _ w (fun _ _ => rfl)
      (fun _ h => (mul_cf _ _ (h.trans hw)).symm)))

instance : Ring (Series d K) where
  add_assoc a b c := ext fun _ _ => add_assoc _ _ _
  zero_add a := ext fun _ _ => zero_add _
  add_zero a := ext fun _ _ => add_zero _
  add_comm a b := ext fun _ _ => add_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext fun _ _ => neg_add_cancel _
  mul_assoc := assoc
  one_mul a := by
    apply ext; intro w hw
    rw [mul_cf _ _ hw, show (1 : Series d K).cf = E from funext one_cf, one_C]
  mul_one a := by
    apply ext; intro w hw
    rw [mul_cf _ _ hw, show (1 : Series d K).cf = E from funext one_cf, C_one]
  zero_mul a := ext fun w hw => (mul_cf _ _ hw).trans (zero_C _ w)
  mul_zero a := by
    apply ext; intro w hw
    rw [mul_cf _ _ hw]
    suffices ∀ f : W → K, C f (fun _ => 0) w = 0 from this _
    clear hw
    induction w with
    | nil => simp [C]
    | cons x w ih => intro f; simp [C,ih]
  left_distrib a b c := by
    apply ext; intro w hw
    rw [add_cf,mul_cf _ _ hw,mul_cf _ _ hw,mul_cf _ _ hw]
    exact C_right _ _ _ _
  right_distrib a b c := by
    apply ext; intro w hw
    rw [add_cf,mul_cf _ _ hw,mul_cf _ _ hw,mul_cf _ _ hw]
    exact C_left _ _ _ _

@[simp] theorem sub_cf (a b : Series d K) (w : W) :
    (a-b).cf w = a.cf w - b.cf w := by simp [sub_eq_add_neg]
@[simp] theorem mul_nil (a b : Series d K) :
    (a*b).cf [] = a.cf [] * b.cf [] := by rw [mul_cf _ _ (by simp),C]

instance [Nontrivial K] : Nontrivial (Series d K) :=
  ⟨0,1,fun h => by simpa [E] using congrArg (fun a : Series d K => a.cf []) h⟩

instance [Nontrivial K] [CharP K 5] : CharP (Series d K) 5 := by
  apply (CharP.charP_iff_prime_eq_zero (by norm_num : Nat.Prime 5)).mpr
  rw [show ((5 : ℕ) : Series d K) = 1+1+1+1+1 by norm_num]
  apply ext; intro w _
  simp only [add_cf,one_cf,zero_cf]
  exact SignedLog.char_five _
end Series

def V (i : ℕ) (f : W → K) : Prop := ∀ w, w.length < i → f w = 0

theorem V_C {f g : W → K} {i j : ℕ} (a : V i f) (b : V j g) :
    V (i+j) (C f g) := by
  intro w
  induction w generalizing i f with
  | nil =>
    intro hw
    rw [C]
    by_cases h : i = 0
    · rw [b [] (by simpa [h] using hw),mul_zero]
    · rw [a [] (by simp; omega),zero_mul]
  | cons x w ih =>
    intro hw
    have z := ih (f := fun u => f (x::u)) (i := i-1)
      (fun u hu => a _ (by simp; omega)) (by simp at hw; omega)
    rw [C,z,add_zero]
    by_cases h : i = 0
    · rw [b _ (by simpa [h] using hw),mul_zero]
    · rw [a [] (by simp; omega),zero_mul]

def high (n : ℕ) (a : Series d K) := V n a.cf
theorem high_trunc {a : Series d K} (h : high (d+1) a) : a = 0 :=
  Series.ext fun w hw => h w (by omega)

theorem high_mul {a b : Series d K} {i j : ℕ} (ha : high i a) (hb : high j b) :
    high (i+j) (a*b) := by
  intro w hw
  by_cases h : w.length ≤ d
  · rw [Series.mul_cf a b h]; exact V_C ha hb w hw
  · exact (a*b).cutoff w (by omega)

def filtration (K : Type*) [CommRing K] (hd : d ≤ 14) : SignedLog.Filtration (Series d K) where
  mem := high
  zero _ _ _ := rfl
  mono h a w hw := a w (by omega)
  add a b w hw := by simp [a w hw,b w hw]
  sub a b w hw := by simp [a w hw,b w hw]
  mul := high_mul
  trunc h := high_trunc (fun w hw => h w (by omega))

theorem high_pow {a : Series d K} (h : high 1 a) (n : ℕ) : high n (a^n) := by
  induction n with
  | zero => intro w hw; omega
  | succ n ih => rw [pow_succ]; exact high_mul ih h


def X (d : ℕ) (K : Type*) [CommRing K] (x : Bool) : Series d K :=
  Series.trunc d (fun w => if w = [x] then 1 else 0)

def gen (d : ℕ) (K : Type*) [CommRing K] (x : Bool) : (Series d K)ˣ := by
  let t := -X d K x
  have ht : high 1 t := by
    intro w h
    have e : w = [] := by simpa using h
    simp [e,t,X,Series.trunc]
  have z := high_trunc (high_pow ht (d+1))
  refine ⟨1 + X d K x, ∑ i ∈ Finset.range (d+1), t^i, ?_, ?_⟩
  · have e := mul_geom_sum t (d+1)
    rw [z,show t-1 = -(1+X d K x) by unfold t; abel, neg_mul, zero_sub] at e
    exact neg_injective e
  · have e := geom_sum_mul t (d+1)
    rw [z,show t-1 = -(1+X d K x) by unfold t; abel, mul_neg, zero_sub] at e
    exact neg_injective e

abbrev G := FreeGroup Bool
def rho (d : ℕ) (K : Type*) [CommRing K] : G →* Series d K :=
  (Units.coeHom _).comp (FreeGroup.lift (gen d K))

@[simp] theorem rho_of (x : Bool) :
    rho d K (FreeGroup.of x) = 1 + X d K x := by
  rw [rho,MonoidHom.comp_apply,FreeGroup.lift_apply_of]
  rfl

@[simp] theorem rho_nil (g : G) : (rho d K g).cf [] = 1 := by
  induction g using FreeGroup.induction_on with
  | one => simp [E]
  | of x => simp [X, Series.trunc, E]
  | inv_of x ih =>
    have e := Series.mul_nil (rho d K (FreeGroup.of x)) (rho d K (FreeGroup.of x)⁻¹)
    rw [← map_mul,mul_inv_cancel,map_one,ih,one_mul,Series.one_cf,E] at e
    exact e.symm
  | mul x y hx hy => rw [map_mul,Series.mul_nil,hx,hy,one_mul]

open SignedLog
theorem pos (g : G) : high 1 (aug (rho d K) g) := by
  intro w h
  have e : w = [] := by simpa using h
  simp [aug,e,E]

def rel (d : ℕ) (l : List G) :=
  FreeBridge.target⁻¹ * FreeBridge.powers l ∈ (⊤ : Subgroup G).lowerCentralSeries d

theorem signed [Nontrivial K] [CharP K 5] (hd : d ≤ 14) (l : List G) (h : rel d l) :
    aug (rho d K) FreeBridge.target = total (rho d K) (adjusted l) :=
  WordFilter.necessary (filtration K hd) (rho d K) pos d (fun _ => high_trunc)
     (FreeGroup.of false) (FreeGroup.of true) l h

theorem integral (hd : d ≤ 14) (l : List G) (h : rel d l) :
    rho d K FreeBridge.target = rho d K (FreeBridge.powers l) := by
  have e := high_trunc (WordFilter.lower (filtration K hd) (rho d K) pos d h)
  have f := congrArg (fun z => rho d K FreeBridge.target * z) (sub_eq_zero.mp e)
  simpa only [← map_mul, mul_inv_cancel_left,mul_one] using f.symm

end Burnside.Magnus
#print axioms Burnside.Magnus.signed
#print axioms Burnside.Magnus.integral
