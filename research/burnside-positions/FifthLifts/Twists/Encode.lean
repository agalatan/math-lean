-- codex-2f29, #164. Number the edges of the graph using the model from #163.
import TwistTwoResidualAndQuotients

namespace Fifth.Encode
open Burnside5.Burnside.TwistTwoResidualAndQuotients

private def digit (n i : ℕ) : ZMod 5 := (n / 5 ^ (i+1) : ℕ)

def decode (n : ℕ) : Model3125 where
  s := ⟨n % 5, Nat.mod_lt _ (by decide)⟩
  v := ![digit n 0 - digit n 1, -digit n 0, digit n 3, digit n 2 - digit n 3,
    digit n 1 - digit n 2]
  hsum := by simp; abel

def code (q : Model3125) : ℕ :=
  q.s.val + 5 * ((-q.v 1).val + 5 * ((q.v 4 + q.v 3 + q.v 2).val +
    5 * ((q.v 3 + q.v 2).val + 5 * (q.v 2).val)))

def all := (List.range 3125).map decode

private theorem roundtrip :
    (List.range 3125).all (fun n => decide (code (decode n) = n)) = true := by
  native_decide

theorem covers (q : Model3125) : q ∈ (List.range 3125).map decode := by
  let f : Fin 3125 → Model3125 := fun i => decode i.val
  have inv (i : Fin 3125) : code (f i) = i.val :=
    of_decide_eq_true (List.all_eq_true.mp roundtrip i.val (List.mem_range.mpr i.isLt))
  have inj : Function.Injective f := by
    intro i j e
    exact Fin.ext ((inv i).symm.trans ((congrArg code e).trans (inv j)))
  have sur : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj, by rw [Fintype.card_fin,model3125_card]⟩ |>.2
  obtain ⟨i,hi⟩ := sur q
  exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,hi⟩

#print axioms covers
end Fifth.Encode
