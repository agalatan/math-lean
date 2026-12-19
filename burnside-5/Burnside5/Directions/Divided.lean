-- Burnside5/Directions/Divided.lean
import Std

/-! Divided equations for arbitrary integral Magnus augmentations.
    False denotes X and true denotes Y. -/
namespace Burnside.Divided

abbrev W := List Bool
abbrev A := W → Int

def conv (a b : A) : W → Int
  | [] => a [] * b []
  | x :: w => a [] * b (x :: w) + conv (fun t => a (x :: t)) b w

def mul (a b : A) : A := fun w => a w + b w + conv a b w

def p2 (a : A) := conv a a
def p3 (a : A) := conv (p2 a) a
def p4 (a : A) := conv (p3 a) a
def p5 (a : A) := conv (p4 a) a
def log4 (a : A) : A := fun w => a w + 2*p2 a w + 2*p3 a w + p4 a w

def fifth (a : A) : A := mul (mul (mul (mul a a) a) a) a

theorem conv_add (a b c : A) (w : W) :
    conv (fun v => a v + b v) c w = conv a c w + conv b c w := by
  induction w generalizing a b with
  | nil => simp [conv,Int.add_mul]
  | cons i l ih =>
    simp only [conv,Int.add_mul]
    rw [ih (fun t => a (i::t)) (fun t => b (i::t))]
    omega

theorem conv_mul (a b c : A) (w : W) :
    conv (mul a b) c w = conv a c w + conv b c w + conv (conv a b) c w := by
  unfold mul
  rw [conv_add,conv_add]

theorem cadd (a b c : A) :
    conv (fun v => a v + b v) c = fun t => conv a c t + conv b c t := by
  funext t
  exact conv_add a b c t

theorem binomial (a : A) (w : W) :
    fifth a w = 5 * log4 a w + p5 a w := by
  unfold fifth mul log4 p5 p4 p3 p2
  simp only [cadd]
  omega

theorem split_prop {P : Int → Prop} (add : ∀ a b, P a → P b → P (a+b))
    (a b : A) (w : W) (h : ∀ u v, u ++ v = w → P (a u * b v)) :
    P (conv a b w) := by
  induction w generalizing a with
  | nil => exact h [] [] rfl
  | cons x t ih =>
    rw [conv]
    refine add _ _ (h [] _ rfl) (ih _ ?_)
    intro u v e
    exact h (x::u) v (by simp [e])

theorem raise_degree (a b : A) (d : Nat)
    (h : ∀ w : W, w.length < d → a w = 0) (hb : b [] = 0)
    (w : W) (hw : w.length < d+1) : conv a b w = 0 := by
  apply split_prop (P := fun z => z = 0) (by intros;omega)
  intro u v e
  subst w
  simp only [List.length_append] at hw
  cases v with
  | nil => rw [hb, Int.mul_zero]
  | cons x t =>
    simp only [List.length_cons] at hw
    rw [h _ (by omega),Int.zero_mul]

theorem low (a : A) (ha : a [] = 0) (w : W) (h : w.length ≤ 4) :
    fifth a w = 5 * log4 a w := by
  have t2 := raise_degree a a 1 (by simpa using ha) ha
  have t3 := raise_degree (p2 a) a 2 t2 ha
  have t4 := raise_degree (p3 a) a 3 t3 ha
  have t5 := raise_degree (p4 a) a 4 t4 ha
  rw [binomial,p5,t5 w (by omega),Int.add_zero]


def small (a : A) := ∀ w : W, w.length ≤ 4 → 5 ∣ a w

theorem small_fifth (a : A) (ha : a [] = 0) : small (fifth a) :=
  fun w hw => ⟨log4 a w, low a ha w hw⟩

theorem cross25 {a b : A} (ha : small a) (hb : small b)
    (za : a [] = 0) (zb : b [] = 0) (w : W) (hw : w.length ≤ 5) : 25 ∣ conv a b w := by
  apply split_prop (P := fun z => 25 ∣ z) (fun _ _ => Int.dvd_add)
  intro u v e
  subst w
  simp only [List.length_append] at hw
  by_cases hu : u = []
  · rw [hu,za,Int.zero_mul]; exact Int.dvd_zero _
  by_cases hv : v = []
  · rw [hv,zb,Int.mul_zero]; exact Int.dvd_zero _
  have hu' := List.length_pos_iff.mpr hu
  have hv' := List.length_pos_iff.mpr hv
  have E := Int.mul_dvd_mul (ha u (by  omega)) (hb v (by omega))
  exact E

theorem cross5 {a b : A} (ha : small a) (hb : small b)
    (w : W) (hw : w.length ≤ 9) : 5 ∣ conv a b w := by
  apply split_prop (P := fun z => 5 ∣ z) (fun _ _ => Int.dvd_add)
  intro u v e
  subst w
  simp only [List.length_append] at hw
  by_cases hu : u.length ≤ 4
  · exact Int.dvd_mul_of_dvd_left (ha u hu)
  · exact Int.dvd_mul_of_dvd_right (hb v (by omega))

theorem small_mul {a b : A} (ha : small a) (hb : small b) : small (mul a b) := by
  intro w hw
  exact Int.dvd_add (Int.dvd_add (ha w hw) (hb w hw)) (cross5 ha hb w (by omega))

def yy (i j : Nat) : W := List.replicate i false ++ [true] ++ List.replicate j false ++ [true]
def h (a : A) (i j : Nat) : Int := a (yy (i-1) j) - a (yy i (j-1))

theorem sameFive (a : A) (ha : a [] = 0) : h (p5 a) 3 1 = 0 := by
  simp [h,yy,p5,p4,p3,p2,conv,ha,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem h31_fifth (a : A) (ha : a [] = 0) :
    h (fifth a) 3 1 = 5 * h (log4 a) 3 1 := by
  have E := sameFive a ha
  unfold h at *
  rw [binomial,binomial]
  omega



structure admissible (a : A) : Prop where
  empty : a [] = 0
  low : small a
  pair : 5 ∣ h a 3 1

theorem admissible_fifth (a : A) (ha : a [] = 0) : admissible (fifth a) :=
  ⟨by simp [fifth,mul,conv,ha],small_fifth a ha,⟨_,h31_fifth a ha⟩⟩

theorem pair_cross {a b : A} (ha : admissible a) (hb : admissible b) :
    25 ∣ h (mul a b) 3 1 - h a 3 1 - h b 3 1 := by
  have E := cross25 ha.low hb.low ha.empty hb.empty (yy (3-1) 1) (by decide)
  have F := cross25 ha.low hb.low ha.empty hb.empty (yy 3 (1-1)) (by decide)
  unfold h mul
  omega

theorem admissible_mul {a b : A} (ha : admissible a) (hb : admissible b) :
    admissible (mul a b) := by
  refine ⟨by simp [mul,conv,ha.empty,hb.empty],small_mul ha.low hb.low,?_⟩
  have E := pair_cross ha hb
  have F := ha.pair
  have G := hb.pair
  omega

theorem pair_cross5 {a b : A} (ha : admissible a) (hb : admissible b)
    (i j : Nat) (E : (yy (i-1) j).length ≤ 9) (F : (yy i (j-1)).length ≤ 9) :
    5 ∣ h (mul a b) i j - h a i j - h b i j := by
  have G := cross5 ha.low hb.low _ E
  have H := cross5 ha.low hb.low _ F
  unfold h mul
  omega

def charge (a : A) : Int :=
  h a 3 1 / 5 -
  ((h a 7 1 + h a 3 5) + 2*(h a 6 1 + h a 3 4) + 2*(h a 5 1 + h a 3 3) + (h a 4 1 + h a 3 2))

theorem integral_divide {x y z : Int} (e : 25 ∣ z - x - y)
    (hx : 5 ∣ x) (hy : 5 ∣ y) : 5 ∣ z/5 - x/5 - y/5 := by omega

theorem charge_mul {a b : A} (ha : admissible a) (hb : admissible b) :
    5 ∣ charge (mul a b) - charge a - charge b := by
  have hh := integral_divide (pair_cross ha hb) ha.pair hb.pair
  have h71 := pair_cross5 ha hb 7 1 (by decide) (by decide)
  have h61 := pair_cross5 ha hb 6 1 (by decide) (by decide)
  have h51 := pair_cross5 ha hb 5 1 (by decide) (by decide)
  have h41 := pair_cross5 ha hb 4 1 (by decide) (by decide)
  have h35 := pair_cross5 ha hb 3 5 (by decide) (by decide)
  have h34 := pair_cross5 ha hb 3 4 (by decide) (by decide)
  have h33 := pair_cross5 ha hb 3 3 (by decide) (by decide)
  have h32 := pair_cross5 ha hb 3 2 (by decide) (by decide)
  unfold charge
  omega



def product : List A → A
  | [] => fun _ => 0
  | a::l => mul (fifth a) (product l)

def roots (l : List A) : Prop := ∀ a ∈ l, a [] = 0

theorem admissible_product (l : List A) (hl : roots l) : admissible (product l) := by
  induction l with
  | nil => exact ⟨rfl,fun _ _ => Int.dvd_zero 5,by simp [product,h]⟩
  | cons a t ih =>
    exact admissible_mul (admissible_fifth a (hl a (by simp))) (ih fun b hb => hl b (by simp [hb]))

theorem divided (l : List A) (hl : roots l) (w : W) (hw : w.length ≤ 4) :
    25 ∣ product l w - 5*(l.map (fun a => log4 a w)).sum := by
  induction l with
  | nil => simp [product]
  | cons a t ih =>
    have e := hl a (by simp)
    have g : roots t := fun b hb => hl b (by simp [hb])
    have u := admissible_fifth a e
    have v := admissible_product t g
    have C := cross25 u.low v.low u.empty v.empty w (by omega)
    have I := ih g
    rw [product,mul,low a e w hw,List.map_cons,List.sum_cons]
    omega

/-- If the product is the target through weight four, its augmentation
    vanishes there integrally. Hence every field sum of low logarithms vanishes. -/
theorem divided_zero (l : List A) (hl : roots l) (w : W) (hw : w.length ≤ 4)
    (hz : product l w = 0) : 5 ∣ (l.map (fun a => log4 a w)).sum := by
  have H := divided l hl w hw
  omega

theorem charge_product (l : List A) (hl : roots l) :
    5 ∣ charge (product l) - (l.map (fun a => charge (fifth a))).sum := by
  induction l with
  | nil => simp [charge,h,product]
  | cons a t ih =>
    have e := hl a (by simp)
    have g : roots t := fun b hb => hl b (by simp [hb])
    have C := charge_mul (admissible_fifth a e) (admissible_product t g)
    have I := ih g
    rw [product,List.map_cons,List.sum_cons]
    omega

theorem charge_congr {a b : A} (e : ∀ w : W, w.length ≤ 9 → a w = b w) :
    charge a = charge b := by
  have H : ∀ i j, (yy (i-1) j).length ≤ 9 → (yy i (j-1)).length ≤ 9 → h a i j = h b i j :=
    fun i j u v => by unfold h; rw [e _ u,e _ v]
  unfold charge
  rw [H 3 1 (by decide) (by decide),H 7 1 (by decide) (by decide),
      H 6 1 (by decide) (by decide),H 5 1 (by decide) (by decide),
      H 4 1 (by decide) (by decide),H 3 5 (by decide) (by decide),
      H 3 4 (by decide) (by decide),H 3 3 (by decide) (by decide),H 3 2 (by decide) (by decide)]

theorem charge_target (l : List A) (hl : roots l) (z : A)
    (e : ∀ w : W, w.length ≤ 9 → product l w = z w) (hz : charge z % 5 = 1) :
    (l.map (fun a => charge (fifth a))).sum % 5 = 1 := by
  have h := charge_product l hl
  rw [charge_congr e] at h
  omega



theorem sum_copies (a : A) (f : A → Int) (k : Nat) :
    ((List.replicate k a).map f).sum = (k:Int) * f a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.map_cons,List.sum_cons,ih]
    simp [Int.add_mul,Int.add_comm]

/-- If b is the augmentation of a k-th power of the unit 1+a, then
    (1+b)^5 is also ((1+a)^5)^k. It suffices to supply this equality
    through degree nine, as obtained by group powering. -/
theorem power_scaling (a b : A) (ha : a [] = 0) (hb : b [] = 0) (k : Nat)
    (e : ∀ w : W, w.length ≤ 9 → product (List.replicate k a) w = fifth b w) :
    (∀ w : W, w.length ≤ 4 → 5 ∣ log4 b w - (k:Int) * log4 a w) ∧
    5 ∣ charge (fifth b) - (k:Int) * charge (fifth a) := by
  have H : roots (List.replicate k a) := by
    intro x hx
    have Hx := List.mem_replicate.mp hx
    rw [Hx.2]
    exact ha
  constructor
  · intro w hw
    have h := divided _ H w hw
    rw [e w (by omega),low b hb w hw,sum_copies] at h
    omega
  · have h := charge_product _ H
    rw [charge_congr e,sum_copies] at h
    exact h

end Burnside.Divided

#print axioms Burnside.Divided.divided_zero
#print axioms Burnside.Divided.charge_target
#print axioms Burnside.Divided.power_scaling
