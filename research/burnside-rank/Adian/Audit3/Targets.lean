import Audit3.Proof
namespace Wheel125.Polynomial.Area
open BurnsideFrontier

def parse (n : ℕ) : F :=
   if n<5 then FreeGroup.of ⟨n%5, Nat.mod_lt _ (by decide)⟩
   else (FreeGroup.of (⟨n%5, Nat.mod_lt _ (by decide)⟩ : Fin 5))⁻¹

def part (n : ℕ) : N :=
   if n<5 then letter ⟨n%5, Nat.mod_lt _ (by decide)⟩
   else (letter ⟨n%5, Nat.mod_lt _ (by decide)⟩)⁻¹

def literal (ns : List ℕ) : F := (ns.map parse).prod

theorem parsed (ns : List ℕ) : tag (literal ns) = (ns.map part).prod := by
  rw [literal,map_list_prod,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro n _
  simp only [Function.comp_apply,parse,part]
  split <;> simp [letterTag]

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option linter.style.longLine false

/-- eccdBDBEEDbDAecBDcbDeDEEAEcddaEBDaCeADBED -/
def wordU : List ℕ := [4,2,2,3,6,8,6,9,9,8,1,8,5,4,2,6,8,2,1,8,4,8,9,9,5,9,2,3,3,0,9,6,8,0,7,4,5,8,6,9,8]
theorem tagU : tag (literal wordU) = ⟨0,tU⟩ := by
  rw [parsed]
  apply N.ext
  · funext i
    revert i
    decide +kernel
  · funext i
    revert i
    decide +kernel
#print axioms tagU

/-- abEDBeAcEdadEBCaBabCDBBCBDaccbddBAeBebcdeAc -/
def wordV : List ℕ := [0,1,9,8,6,4,5,2,9,3,0,3,9,6,7,0,6,0,1,7,8,6,6,7,6,8,0,2,2,1,3,3,6,5,4,6,4,1,2,3,4,5,2]
theorem tagV : tag (literal wordV) = ⟨0,tV⟩ := by
  rw [parsed]
  apply N.ext
  · funext i
    revert i
    decide +kernel
  · funext i
    revert i
    decide +kernel
#print axioms tagV

/-- dBcdAAbEBdEcecbEDABcBeaBdEBEaEaDBCCaCbcecEaC -/
def wordW : List ℕ := [3,6,2,3,5,5,1,9,6,3,9,2,4,2,1,9,8,5,6,2,6,4,0,6,3,9,6,9,0,9,0,8,6,7,7,0,7,1,2,4,2,9,0,7]
theorem tagW : tag (literal wordW) = ⟨0,tW⟩ := by
  rw [parsed]
  apply N.ext
  · funext i
    revert i
    decide +kernel
  · funext i
    revert i
    decide +kernel
#print axioms tagW

/-- dEcecdBcdAAbEbbeeBADbeBBDCbdEEBdecAAeebCEcbdAc -/
def wordZ : List ℕ := [3,9,2,4,2,3,6,2,3,5,5,1,9,1,1,4,4,6,5,8,1,4,6,6,8,7,1,3,9,9,6,3,4,2,5,5,4,4,1,7,9,2,1,3,5,2]
theorem tagZ : tag (literal wordZ) = ⟨0,tZ⟩ := by
  rw [parsed]
  apply N.ext
  · funext i
    revert i
    decide +kernel
  · funext i
    revert i
    decide +kernel
#print axioms tagZ

theorem independent (a b c d : K)
    (h : ∀ i, a * tU i + b * tV i + c * tW i + d * tZ i = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  revert a b c d
  decide +kernel

#print axioms independent
end Wheel125.Polynomial.Area
