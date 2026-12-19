-- Burnside5/Core/Cache.lean
import Burnside5.Core.Collect
import Burnside5.Core.TDecode

namespace Burnside5

namespace Burnside.PC

def pairs : List W → List (W × W)
  | a::b::t => (a,b) :: pairs t
  | _ => []

abbrev Keys := Array (W × W)
abbrev Products := Array ((W × W) × W)

def prepare (ks : Keys) : Products :=
  ks.map (fun p => (p, pcMul p.1 p.2))

abbrev Index := Std.HashMap (W × W) ℕ

def positions (ks : Keys) : Index := Id.run do
  let mut m : Index := {}
  for h : i in [:ks.size] do
    m := m.insert ks[i] i
  return m

def cached (p : Products) (idx : Index) (a b : W) : W :=
  let key := (a,b)
  match p[idx.getD key 0]? with
  | some (k,v) => if k == key then v else pcMul a b
  | none => pcMul a b
theorem cached_eq (ks : Keys) (idx : Index) (a b : W) :
    cached (prepare ks) idx a b = pcMul a b := by
  simp only [cached]
  split
  next k v h =>
    obtain ⟨i,e⟩ := Array.getElem?_eq_some_iff.mp h
    obtain ⟨⟨c,d⟩,_,he⟩ := Array.mem_map.mp (show (k,v) ∈ prepare ks from
      e ▸ Array.getElem_mem i)
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩
    split
    next t =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (beq_iff_eq.mp t)
      rfl
    rfl
  rfl

def ks : Keys := (pairs (TC.Decoder.words
    ((include_str "../../data/cache.txt")).toUTF8 0).1.toList).toArray
def cacheMul : W → W → W := cached (prepare ks) (positions ks)

theorem cache_eq (a b : W) : cacheMul a b = pcMul a b :=
  cached_eq _ _ _ _
end Burnside.PC

end Burnside5
