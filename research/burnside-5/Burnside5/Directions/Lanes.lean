-- Burnside5/Directions/Lanes.lean
import Std

namespace Burnside5

/-! Parallel arithmetic in Fin 5 with one field element per bit position.
There is no bound on the number of lanes. Every operation below is
pointwise by the testBit equations, including on all 64 possible pairs
of three-bit inputs. -/
namespace Burnside.Lanes

abbrev K := Fin 5

structure V where
  low : Nat
  med : Nat
  high : Nat

def decode (l m h : Bool) : K :=
  Fin.ofNat 5 (l.toNat + 2*m.toNat + 4*h.toNat)

def get (v : V) (i : Nat) : K :=
  decode (v.low.testBit i) (v.med.testBit i) (v.high.testBit i)

def zero : V := ⟨0,0,0⟩
def one (ones : Nat) : V := ⟨ones,0,0⟩

/-- Compute the four binary digits of the integer sum. Since 4 is -1
modulo 5, subtract its upper pair of bits from its lower pair, then add
5 on underflow. The result is always in the range from 0 to 4. -/
def add (a b : V) : V :=
  let l := a.low ^^^ b.low
  let c := a.low &&& b.low
  let x := a.med ^^^ b.med
  let m := x ^^^ c
  let d := (a.med &&& b.med) ||| (x &&& c)
  let y := a.high ^^^ b.high
  let h := y ^^^ d
  let t := (a.high &&& b.high) ||| (y &&& d)
  let u := l ^^^ h
  let f := u &&& h
  let w := m ^^^ t
  let v := w ^^^ f
  let r := ((t ^^^ f) &&& w) ^^^ f
  let p := u &&& r
  ⟨u ^^^ r, v ^^^ p, v &&& p⟩

def gate (mask : Nat) (a : V) : V :=
  ⟨mask &&& a.low, mask &&& a.med, mask &&& a.high⟩

def mul (k : K) (a : V) : V :=
  match k.val with
  | 0 => zero
  | 1 => a
  | 2 => add a a
  | 3 => add (add a a) a
  | _ => let d := add a a
         add d d

def allZero (mask : Nat) (v : V) : Bool :=
  ((v.low ||| v.med ||| v.high) &&& mask) == 0

@[simp] theorem get_zero (i : Nat) : get zero i = 0 := by
  simp only [get,zero,Nat.zero_testBit]
  rfl

theorem get_one (ones i : Nat) (h : ones.testBit i = true) :
    get (one ones) i = 1 := by
  simp only [get,one,Nat.zero_testBit,h]
  rfl

private theorem table : ∀ a b c d e f : Bool,
    (let l := a ^^ d
     let s := a && d
     let x := b ^^ e
     let m := x ^^ s
     let g := (b && e) || (x && s)
     let y := c ^^ f
     let h := y ^^ g
     let t := (c && f) || (y && g)
     let u := l ^^ h
     let j := u && h
     let w := m ^^ t
     let v := w ^^ j
     let r := ((t ^^ j) && w) ^^ j
     let p := u && r
     decode (u ^^ r) (v ^^ p) (v && p)) =
       decode a b c + decode d e f := by decide +kernel

theorem get_add (a b : V) (i : Nat) :
    get (add a b) i = get a i + get b i := by
  simp only [get,add,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
  exact table (a.low.testBit i) (a.med.testBit i) (a.high.testBit i)
    (b.low.testBit i) (b.med.testBit i) (b.high.testBit i)

theorem get_gate (mask : Nat) (a : V) (i : Nat) :
    get (gate mask a) i = if mask.testBit i then get a i else 0 := by
  cases h : mask.testBit i <;> simp [get,gate,Nat.testBit_and,h]
  rfl

theorem get_mul (k : K) (a : V) (i : Nat) :
    get (mul k a) i = k * get a i := by
  have H : ∀ x : K, 0*x = 0 ∧ 1*x = x ∧ 2*x = x+x ∧
      3*x = x+x+x ∧ 4*x = (x+x)+(x+x) := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4⟩ := H (get a i)
  have cases5 : ∀ z : K, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide +kernel
  rcases cases5 k with rfl|rfl|rfl|rfl|rfl
  · exact (get_zero i).trans h0.symm
  · exact h1.symm
  · exact (get_add a a i).trans h2.symm
  · change get (add (add a a) a) i = 3 * get a i
    rw [get_add,get_add,h3]
  · change get (add (add a a) (add a a)) i = 4 * get a i
    rw [get_add,get_add,h4]

theorem allZero_spec (mask : Nat) (v : V) (i : Nat) (hm : mask.testBit i = true)
    (h : allZero mask v = true) : get v i = 0 := by
  have z := congrArg (fun n : Nat => n.testBit i) (eq_of_beq h)
  simp [Nat.testBit_and,Nat.testBit_or,hm] at z
  simp only [get,z.1.1,z.1.2,z.2]
  rfl

end Burnside.Lanes

end Burnside5
