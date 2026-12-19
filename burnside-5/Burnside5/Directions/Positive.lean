-- Burnside5/Directions/Positive.lean
import Burnside5.Directions.MagnusRing
/-! An alternative certificate principle with no normal form. Left differences
on the free group reduce verification to positive words, including the identity. -/
namespace Burnside.Positive
open Magnus SignedLog
abbrev K := ZMod 5
local instance : Fact (1 < (5 : ℕ)) := ⟨by decide⟩
abbrev Fun := G → K
def pre (x : Bool) (f : Fun) : Fun := fun g => f (FreeGroup.of x * g)
def delta (x : Bool) (f : Fun) : Fun := fun g => pre x f g - f g

def D : ℕ → Fun → Prop
  | 0,f => ∀ x g, delta x f g = 0
  | n+1,f => ∀ x, D n (delta x f)

variable {n m : ℕ} {f g : Fun}

theorem constD (n : ℕ) (k : K) : D n (fun _ => k) := by
  induction n generalizing k with
  | zero => intro x t; simp [delta,pre]
  | succ n ih => intro x; unfold delta pre; simp only [sub_self]; exact ih 0

theorem D.add (a : D n f) (b : D n g) : D n (fun t => f t + g t) := by
  induction n generalizing f g with
  | zero =>
    intro i t
    have h := a i t
    have k := b i t
    simp only [delta,pre,sub_eq_zero] at *
    rw [h,k]
  | succ n ih =>
    intro x
    rw [show delta x (fun t => f t + g t) = fun t => delta x f t + delta x g t by
      funext t; simp only [delta,pre];abel]
    exact ih (a x) (b x)

theorem D.sub (a : D n f) (b : D n g) : D n (fun t => f t - g t) := by
  induction n generalizing f g with
  | zero =>
    intro i t
    have h := a i t
    have k := b i t
    simp only [delta,pre,sub_eq_zero] at *
    rw [h,k]
  | succ n ih =>
    intro x
    rw [show delta x (fun t => f t - g t) = fun t => delta x f t - delta x g t by
      funext t; simp only [delta,pre];abel]
    exact ih (a x) (b x)

theorem D.up (h : D n f) : D (n+1) f := by
  induction n generalizing f with
  | zero =>
    intro x
    rw [show delta x f = fun _ => 0 from funext (h x)]
    exact constD _ _
  | succ n ih => exact fun x => ih (h x)

theorem D.mono (h : D n f) (le : n ≤ m) : D m f := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.up

theorem D.shift (a : D n f) (x : Bool) : D n (pre x f) := by
  have b : D n (delta x f) := by
    cases n with
    | zero =>
      rw [show delta x f = fun _ => 0 from funext (a x)]
      exact constD _ _
    | succ n => exact D.up (a x)
  simpa only [delta,sub_add_cancel] using b.add a


theorem D.mul (a : D n f) (b : D m g) : D (n+m) (fun t => f t * g t) := by
  induction n generalizing f m g with
  | zero =>
    rw [zero_add]
    induction m generalizing g with
    | zero =>
      intro i t
      have h := a i t
      have k := b i t
      simp only [delta,pre,sub_eq_zero] at *
      rw [h,k]
    | succ m ih =>
      intro x
      rw [show delta x (fun t => f t * g t) = fun t => f t * delta x g t by
         funext t
         have e := sub_eq_zero.mp (a x t)
         simp only [delta,pre] at *
         rw [e,mul_sub]]
      exact ih (b x)
  | succ n ih =>
    induction m generalizing g with
    | zero =>
      rw [add_zero]
      intro x
      rw [show delta x (fun t => f t * g t) = fun t => delta x f t * g t by
         funext t
         have e := sub_eq_zero.mp (b x t)
         simp only [delta,pre] at *
         rw [e,sub_mul]]
      exact ih (a x) b
    | succ m im =>
      intro x
      rw [show delta x (fun t => f t * g t) = fun t =>
          delta x f t * pre x g t + f t * delta x g t by
         funext t; simp only [delta,pre,sub_mul,mul_sub];abel]
      have h := ih (a x) (b.shift x)
      rw [show n+(m+1)=n+1+m by omega] at h
      exact h.add (im (b x))

def word (l : W) : G := (l.map FreeGroup.of).prod

theorem invariant (f : Fun) (h : ∀ i g, delta i f g = 0) (g : G) : f g = f 1 := by
  suffices ∀ x y : G, f (x*y) = f y by simpa using this g 1
  intro x
  induction x using FreeGroup.induction_on with
  | one => simp
  | of i => intro y; exact sub_eq_zero.mp (h i y)
  | inv_of i ih =>
    intro y
    simpa using (ih ((FreeGroup.of i)⁻¹*y)).symm
  | mul u v hu hv => intro y; rw [mul_assoc,hu,hv]

theorem test (a : D n f) (e : ∀ w : W, w.length ≤ n → f (word w) = 0) :
    ∀ x, f x = 0 := by
  induction n generalizing f with
  | zero =>
    intro x
    rw [invariant f a x]
    exact e [] (by simp)
  | succ n ih =>
    have h : ∀ i g, delta i f g = 0 := by
      intro i
      apply ih (a i)
      intro w hw
      have r : f (FreeGroup.of i * word w) = 0 := by
        simpa [word] using e (i::w) (by simp [hw])
      rw [delta,pre,r,e w (by omega),sub_zero]
    intro x
    rw [invariant f h x]
    exact e [] (by simp)


abbrev S := Series 12 K
abbrev ρ := rho 12 K
def Low (u : G → S) := ∀ w : W, w.length ≤ 12 → D w.length (fun t => (u t).cf w)

theorem lowC (u v : G → W → K) (w : W) (k : ℕ)
    (hu : ∀ a : W, a.length ≤ w.length → D (k+a.length) (fun t => u t a))
    (hv : ∀ b : W, b.length ≤ w.length → D b.length (fun t => v t b)) :
    D (k+w.length) (fun t => C (u t) (v t) w) := by
  induction w generalizing u k with
  | nil =>
    simp only [C]
    exact (hu [] le_rfl).mul (hv [] le_rfl)
  | cons x w ih =>
    have p := (hu [] (by simp)).mul (hv (x::w) le_rfl)
    have q := ih (fun t y => u t (x::y)) (k+1)
      (by
        intro a ha
        rw [show k+1+a.length = k+(x::a).length by simp; omega]
        exact hu _ (by simpa using ha))
      (fun a ha => hv a (by simp; omega))
    rw [show k+1+w.length = k+(x::w).length by simp; omega] at q
    simp only [C]
    exact p.add q

theorem Low.mul {a b : G → S} (ha : Low a) (hb : Low b) :
    Low (fun t => a t * b t) := by
  intro w hw
  simp only [Series.mul_cf _ _ hw]
  have h := lowC (fun t => (a t).cf) (fun t => (b t).cf) w 0
    (by intro u hu;rw [zero_add];exact ha _ (hu.trans hw))
    (fun u hu => hb _ (hu.trans hw))
  simpa only [zero_add] using h

theorem Low.add {a b : G → S} (ha : Low a) (hb : Low b) :
    Low (fun t => a t + b t) :=
  fun w hw => (ha w hw).add (hb w hw)

theorem lowRho : Low ρ := by
  intro w hw
  induction w with
  | nil =>
    have e : (fun t => (ρ t).cf []) = fun _ => 1 := funext rho_nil
    rw [e]
    exact constD _ _
  | cons x w ih =>
    intro i
    have e : delta i (fun t => (ρ t).cf (x::w)) =
        fun t => (ρ (FreeGroup.of i)).cf [x] * (ρ t).cf w := by
      funext t
      simp only [delta,pre,map_mul,Series.mul_cf _ _ hw,C,rho_nil,one_mul,add_sub_cancel_left]
      have h : (fun a => (ρ (FreeGroup.of i)).cf (x::a)) =
          fun a => (ρ (FreeGroup.of i)).cf [x] * E a := by
        funext a
        cases a with
        | nil => simp [E]
        | cons a t => simp [ρ,X,Series.trunc,E]
      rw [h,C_scale,one_C]
    rw [e]
    simpa only [zero_add] using (constD 0 ((ρ (FreeGroup.of i)).cf [x])).mul
      (ih (by simp at hw;omega))


theorem lowEll : Low (ell ρ) := by
  have a : Low (aug ρ) :=
    fun w hw => by simpa only [aug,Series.sub_cf] using (lowRho w hw).sub (constD w.length ((1:S).cf w))
  have b : Low (fun t => (aug ρ t)^5) := by
    simp only [pow_succ,pow_zero,one_mul]
    exact (((a.mul a).mul a).mul a).mul a
  exact (b.add (b.mul b)).add (b.mul b)

abbrev Weights := List (W × K)
def value : Weights → S → K
  | [],_ => 0
  | (w,k)::u,a => k * a.cf w + value u a

theorem evalD (p : Weights) : D 12 (fun x => value p (ell ρ x)) := by
  induction p with
  | nil => exact constD _ _
  | cons q p ih =>
    obtain ⟨w,k⟩ := q
    have e : D 12 (fun x => (ell ρ x).cf w) := by
      by_cases hw : w.length ≤ 12
      · exact (lowEll w hw).mono hw
      · have a : (fun x => (ell ρ x).cf w) = fun _ => 0 :=
          funext (fun x => (ell ρ x).cutoff w (by omega))
        rw [a];exact constD _ _
    exact ((constD 0 k).mul e).add ih

theorem value_add (p : Weights) (a b : S) :
    value p (a+b) = value p a + value p b := by
  induction p with
  | nil => simp [value]
  | cons q p ih =>
    obtain ⟨w,k⟩ := q
    simp only [value, Series.add_cf, mul_add, ih]
    abel
theorem value_zero (p : Weights) : value p 0 = 0 := by
  induction p with
  | nil => rfl
  | cons q p ih => simp [value,ih]

def lin (p : K × K) (g : G) : K :=
  p.1 * (ρ g).cf [false] + p.2 * (ρ g).cf [true]

theorem linD (p : K × K) : D 1 (lin p) :=
  ((constD 0 p.1).mul (lowRho [false] (by decide))).add
  ((constD 0 p.2).mul (lowRho [true] (by decide)))

theorem fermat (a : K) (ha : a ≠ 0) : a^4 = 1 := by
  have h : ∀ t : Fin 5, t ≠ 0 → t^4 = 1 := by decide
  exact h a ha

def allowed (U : List (K × K)) (g : G) := ∃ p ∈ U, lin p g = 0

def passed (U : List (K × K)) (p : Weights) :=
  ∀ w : W, w.length ≤ 16 → allowed U (word w) → value p (ell ρ (word w)) = 0


/-- The extension is valid on the free group, including inverse letters. -/
theorem all_roots (U : List (K × K)) (p : Weights) (ok : passed U p)
    (g : G) (hg : allowed U g) : value p (ell ρ g) = 0 := by
  obtain ⟨q,hq,e⟩ := hg
  have a := linD q
  have core : D 4 (fun x => (lin q x)^4) := by
    simp only [pow_succ,pow_zero,one_mul]
    exact ((a.mul a).mul a).mul a
  have H := ((constD 4 1).sub core).mul (evalD p)
  have z : ∀ w : W, w.length ≤ 16 →
      (1-(lin q (word w))^4)*value p (ell ρ (word w)) = 0 := by
    intro w hw
    by_cases h : lin q (word w) = 0
    · rw [ok w hw ⟨q,hq,h⟩,mul_zero]
    · rw [fermat _ h,sub_self,zero_mul]
  simpa [e] using test H z g

theorem lin_adjust (p : K × K) (g : G) (l : List G) :
    let y := (fifths l)^3
    lin p (y⁻¹*g*y) = lin p g := by
  let y := (fifths l)^3
  have e : high 6 (ρ (y⁻¹*g*y) - ρ g) :=
    unchanged (filtration K (d := 12) (by decide)) ρ pos g l
  have t (b : Bool) : (ρ (y⁻¹*g*y)).cf [b] = (ρ g).cf [b] :=
    sub_eq_zero.mp (by rw [← Series.sub_cf];exact e _ (by simp))
  change lin p (y⁻¹*g*y) = _
  rw [lin,lin,t,t]

theorem exclude (U : List (K × K)) (p : Weights) (ok : passed U p)
    (target : value p (aug ρ FreeBridge.target) ≠ 0)
    (l : List G) (support : ∀ g ∈ l, allowed U g) : ¬ rel 12 l := by
  intro h
  apply target
  rw [signed (K := K) (by decide) l h]
  clear h
  induction l with
  | nil => exact value_zero p
  | cons g l ih =>
    obtain ⟨q,hq,e⟩ := support g (by simp)
    rw [adjusted,total,value_add,ih (fun x hx => support x (List.mem_cons_of_mem _ hx)),add_zero]
    exact all_roots U p ok _ ⟨q,hq,(lin_adjust q g l).trans e⟩
end Burnside.Positive
#print axioms Burnside.Positive.test
#print axioms Burnside.Positive.all_roots
#print axioms Burnside.Positive.exclude
