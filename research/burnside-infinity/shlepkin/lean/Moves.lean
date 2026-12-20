import PairLaw

namespace Burnside5.Burnside.Shlepkin.PairLaw
open Letter
theorem oe (w z : Word) (m : ℕ) (s r : Bool) (i : ℕ) (ok : 1 ≤ m ∧ m ≤ 4)
    (e : orient w m s r i = z) : Law z ↔ Law w :=
  e ▸ orientation w m s r i ok
theorem ce (w z : Word) (i : ℕ) (e : clean w i = z) : Law z ↔ Law w :=
  e ▸ law_clean w i
theorem fe (w z : Word) (i : ℕ) (p : Word) (j : ℕ) (e : clean (step i p w) j = z) :
    Law z ↔ Law w :=
  (ce _ _ _ e).trans (law_step _ _ _)
end Burnside5.Burnside.Shlepkin.PairLaw
