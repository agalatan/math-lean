-- codex-2f29. Table construction is untrusted. Only Check.valid is used as evidence.
import Checked
namespace Fifth.Separation.Check
open Kernel

structure Vertex where
  up : Nat
  x : Nat
  y : Nat
deriving Inhabited
abbrev Graph := Array Vertex

private def find (g : Graph) (p : Nat) : Nat := Id.run do
  let mut q := p
  for _ in [:g.size] do
    let r := g[q]!.up
    if r == q then break
    q := r
  return q

private def get (g : Graph) (p : Nat) (b : Bool) :=
  find g (if b then g[p]!.x else g[p]!.y)

private def set (g : Graph) (p : Nat) (b : Bool) (q : Nat) : Graph :=
  g.modify p fun v => if b then {v with x := q} else {v with y := q}

private def trace (g : Graph) (w : Word) : Graph × Nat := Id.run do
  let mut g := g
  let mut p := 1
  for (b,d) in w.reverse do
    if get g p b == 0 then
      let mut a := p
      for _ in [:4] do
        let q := g.size
        g := (set g a b q).push ⟨q,0,0⟩
        a := q
      g := set g a b p
    for _ in [:(if d then 1 else 4)] do
      p := get g p b
  return (g,p)

private def close (g : Graph) (w : Word) : Graph := Id.run do
  let (g,p) := trace g w
  let mut g := g
  let mut todo := [(1,p)]
  for _ in [:2*g.size+1] do
    let (a,b)::rest := todo | break
    todo := rest
    let r := find g a
    let s := find g b
    if r != s then
      let u := min r s
      let v := max r s
      g := g.modify v fun z => {z with up := u}
      for j in [true,false] do
        let i := get g u j
        let k := get g v j
        if k != 0 then
          if i == 0 then g := set g u j k
          else if i != k then todo := (i,k)::todo
  return g

def table (targets loops : List Word) : Tab := Id.run do
  let start : Graph := #[⟨0,0,0⟩,⟨1,0,0⟩]
  let g := targets.foldl (fun g w => (trace g w).1) start
  let g := loops.foldl close g
  let complete := fun b =>
    (Array.range g.size).map fun i =>
      let q := get g i b
      if find g i != i || q == 0 then i else q
  return ⟨complete true, complete false⟩

def build (pos : Bool) (s : String) (n : ℕ) : Tab :=
  table [goal s] (loops pos s n)

def atRadius (n : ℕ) (pos : Bool) : Bool :=
  (words pos).all fun s => valid (build pos s n) pos s n

theorem atRadius_sound (n : ℕ) (pos : Bool) (h : atRadius n pos) :
    ∀ s ∈ words pos, test s ∉ stage pos (others pos s) n :=
  fun s hs => sound _ pos s n (List.all_eq_true.mp h _ hs)

#print axioms atRadius_sound

end Fifth.Separation.Check
