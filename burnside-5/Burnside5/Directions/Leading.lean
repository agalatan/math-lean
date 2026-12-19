-- Burnside5/Directions/Leading.lean
import Burnside5.Directions.MagnusRing
import Burnside5.Directions.Divided

namespace Burnside.Magnus
open SignedLog
variable {K : Type*} [CommRing K] {d : ℕ}

theorem top_C {f g : W → K} {i j : ℕ} (a : V i f) (b : V j g)
    (w : W) (hw : w.length = i+j) :
    C f g w = f (w.take i) * g (w.drop i) := by
  induction w generalizing i f with
  | nil => simp [C]
  | cons x w ih =>
    rw [C]
    cases i with
    | zero =>
      have t : V 0 (fun u => f (x::u)) := fun u hu => by omega
      rw [V_C t b w (by simp at hw; omega),add_zero]
      simp
    | succ i =>
      have t : V i (fun u => f (x::u)) := fun u hu => a _ (by simpa using hu)
      rw [a [] (by simp),zero_mul,zero_add,ih t (by simp at hw; omega)]
      simp

theorem top_mul {f g : Series d K} {i j : ℕ} (a : high i f) (b : high j g)
    {w : W} (hw : w.length = i+j) (hd : i+j ≤ d) :
    (f*g).cf w = f.cf (w.take i) * g.cf (w.drop i) := by
  rw [Series.mul_cf _ _ (by omega)]
  exact top_C a b w hw

abbrev A (d : ℕ) (g : G) := aug (rho d ℤ) g

theorem head_left {n : ℕ} (x : G) {z : Series d ℤ} (hz : high n z)
    {w : W} (hw : w.length = n) (hd : n ≤ d) :
    (rho d ℤ x * z).cf w = z.cf w := by
  have hn : high 0 (rho d ℤ x) := fun _ h => by omega
  rw [top_mul hn hz (by omega) (by omega)]
  simp

theorem head_right {n : ℕ} (x : G) {z : Series d ℤ} (hz : high n z)
    {w : W} (hw : w.length = n) (hd : n ≤ d) :
    (z * rho d ℤ x).cf w = z.cf w := by
  have hn : high 0 (rho d ℤ x) := fun _ h => by omega
  rw [top_mul hz hn (by omega) (by omega),← hw]
  simp

def headBracket (i j : ℕ) (u v : W → ℤ) (w : W) :=
  u (w.take i) * v (w.drop i) - v (w.take j) * u (w.drop j)

structure Jet (d i : ℕ) (x : G) (f : W → ℤ) : Prop where
  vanish : high i (A d x)
  head : ∀ w : W, w.length = i → (A d x).cf w = f w

def atom (x : Bool) (w : W) : ℤ := if w = [x] then 1 else 0
theorem letter (hd : 1 ≤ d) (x : Bool) : Jet d 1 (FreeGroup.of x) (atom x) := by
  refine ⟨pos _,fun w hw => ?_⟩
  simp [A,aug,rho_of,X,Series.trunc,atom,show w.length ≤ d by omega]

theorem Jet.br {i j : ℕ} {x y : G} {u v : W → ℤ}
    (a : Jet d i x u) (b : Jet d j y v) (hd : i+j ≤ d) (cut : d ≤ 14) :
    Jet d (i+j) (cm x y) (headBracket i j u v) := by
  refine ⟨WordFilter.comm (filtration ℤ cut) (rho d ℤ) pos a.vanish b.vanish,?_⟩
  have e : A d (cm x y) = rho d ℤ (x⁻¹*y⁻¹) * (A d x * A d y - A d y * A d x) := by
    have q : A d x * A d y - A d y * A d x =
        rho d ℤ x * rho d ℤ y - rho d ℤ y * rho d ℤ x := by
      unfold A aug
      noncomm_ring
    rw [q,mul_sub,← map_mul,← map_mul,← map_mul,← map_mul]
    simp [cm,cj,A,aug,mul_assoc]
  have r : high (i+j) (A d x * A d y - A d y * A d x) := by
    have t := high_mul b.vanish a.vanish
    rw [Nat.add_comm] at t
    intro w hw
    rw [Series.sub_cf, high_mul a.vanish b.vanish w hw,t w hw,sub_zero]
  intro w hw
  rw [e,head_left _ r hw hd,Series.sub_cf,top_mul a.vanish b.vanish hw hd,
    top_mul b.vanish a.vanish (by omega) (by omega)]
  simp [headBracket,a.head _ (show (w.take i).length = i by simp; omega),
    b.head _ (show (w.drop i).length = j by simp; omega),
    a.head _ (show (w.drop j).length = i by simp; omega),
    b.head _ (show (w.take j).length = j by simp; omega)]

def eng : ℕ → W → ℤ
  | 0 => atom true
  | n+1 => headBracket (n+1) 1 (eng n) (atom false)

def lead := headBracket 4 5 (eng 3) (eng 4)
def onlyNine (w : W) : ℤ := if w.length = 9 then lead w else 0

theorem charge_value : Divided.charge onlyNine = -14 := by decide +kernel

theorem target_jet (lo : 9 ≤ d) (hi : d ≤ 14) :
    Jet d 9 FreeBridge.target lead := by
  let x := FreeGroup.of false
  let y := FreeGroup.of true
  have t : ∀ i : ℕ, i ≤ 4 → Jet d (i+1) (Engel.seq y x i) (eng i) := by
    intro i
    induction i with
    | zero => intro _; exact letter (by omega) _
    | succ i ih =>
      intro h
      exact (ih (by omega)).br (letter (by omega) _) (by omega) hi
  have p := (t 3 (by decide)).br (t 4 (by decide)) (by omega) hi
  rw [Short.expansion] at p
  have v : high 9 (A d FreeBridge.target) :=
    WordFilter.word_high (filtration ℤ hi) (rho d ℤ) pos x y
  refine ⟨v,?_⟩
  intro w hw
  have e : A d (cj FreeBridge.target (x^3)) =
      rho d ℤ ((x^3)⁻¹) * A d FreeBridge.target * rho d ℤ (x^3) := by
    simp only [cj,A,aug,mul_sub,sub_mul,mul_one,← map_mul,inv_mul_cancel,map_one]
  have hL : high 9 (rho d ℤ ((x^3)⁻¹) * A d FreeBridge.target) :=
    WordFilter.left (filtration ℤ hi) (rho d ℤ) pos v _
  rw [← head_left ((x^3)⁻¹) v hw lo, ← head_right (x^3) hL hw lo, ← e]
  exact p.head w hw

theorem charge_actual (lo : 9 ≤ d) (hi : d ≤ 14) :
    Divided.charge (A d FreeBridge.target).cf = -14 := by
  rw [← charge_value]
  apply Divided.charge_congr
  intro w hw
  by_cases h : w.length = 9
  · rw [(target_jet lo hi).head w h]; simp [onlyNine,h]
  · rw [(target_jet lo hi).vanish w (by omega)]; simp [onlyNine,h]

end Burnside.Magnus
#print axioms Burnside.Magnus.charge_actual
