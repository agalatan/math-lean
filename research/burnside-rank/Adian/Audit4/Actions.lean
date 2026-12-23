import Audit4.Check
import Audit.Data
namespace Wheel125.Cubic
open Network
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def inc (p : ℕ) (c : Bool) :=
  if c then
    let i := p/25
    let j := p/5%5
    let k := p%5
    let g := i^4+2*i*j+(i+3)*k
    4+4*i+4*i^3+g
  else 0

def low (p : ℕ) (c : Bool) : ℕ :=
  net.step p c + 125*((p/125+inc (p%125) c)%5)

def high (p : ℕ) (c : Bool) : ℕ :=
  low (p%625) c + 625*((p/625+(if c then 1+3*(p%125/25)^3 else 0))%5)

def root (j : ℕ) : W :=
  if j < 9 then net.root j
  else if j=9 then [true,false,false,false,false,true,true,true,true,false,false]
  else [false,false,true,true,false,true,true,true,true]

def start (step : ℕ → Bool → ℕ) (size j : ℕ) : Seq :=
  let p := j % size
  let w := quint (root (j/size))
  if walk step p w = p then route step p w else []

def seed : Fin 3 → W
  | 0 => [false,true]
  | 1 => [false,true,false]
  | 2 => [false,true,true,false]
def generation : ℕ → (Fin 3 → W) × (Fin 3 → W)
  | 0 => (seed,seed)
  | k+1 =>
    let (p,q) := generation k
    (fun i => p i ++ q (i+1) ++ p (i+2),
     fun i => q (i+2) ++ p (i+1) ++ q i)

def di (j : Fin 3) : W := (generation 3).1 j ++ (generation 3).2 (j+1)
def flip (l : W) : W := l.reverse.flatMap fun i => [i,i,i,i]
def u : W := di 2 ++ flip (di 0)
def v : W := di 0 ++ flip (di 1)
def w : W := di 1
def iu : W := di 0 ++ flip (di 2)
def iv : W := di 1 ++ flip (di 0)
def rho : W := (iu ++ iv ++ u ++ v) ++ iu ++ (iv ++ iu ++ v ++ u) ++ u

def mark (j : ℕ) := if j=0 then u else if j=1 then v else w

theorem based (j : ℕ) : walk low 0 (mark j) = 0 := by
  unfold mark
  split
  · decide +kernel
  split <;> decide +kernel

theorem endRho : walk high 0 rho = 0 := by decide +kernel

theorem lowBound (p : ℕ) (c : Bool) : low p c < 625 := by
  have b : ∀ i : Fin 125, ∀ b : Bool, net.move i.val b < 125 := by decide +kernel
  have h : net.step p c < 125 := b ⟨p%125,by omega⟩ c
  unfold low
  omega

theorem highBound (p : ℕ) (c : Bool) : high p c < 3125 := by
  have := lowBound (p%625) c
  unfold high
  omega

theorem projection (p : ℕ) (c : Bool) : high p c % 625 = low (p%625) c := by
  have := lowBound (p%625) c
  unfold high
  omega

#print axioms endRho
end Wheel125.Cubic
