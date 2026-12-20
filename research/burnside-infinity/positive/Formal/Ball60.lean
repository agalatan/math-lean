-- codex-2f29
import Sixty
namespace AtSixty
open Burnside5.Burnside
abbrev Word := List Char
variable {G H : Type} [Group G] [Group H]

def binary (w : Word) : Prop := w.all (fun c => c == 'a' || c == 'b') = true
def holds (G : Type) [Group G] (w : Word) := ∀ a b : G, val a b w = 1

/-- External data. The reducing branch only assumes shorter length and preservation
of the identity test. Rotating a word is allowed before shortening it. -/
def scan (G : Type) [Group G] (x y : H) : Prop :=
  ∀ w : Word, binary w → w.length ≤ 60 → val x y w = 1 →
    holds G w ∨
    (∃ i : ℕ, w = rot first i ∨ w = rot second i) ∨
    ∃ t : Word, binary t ∧ t.length < w.length ∧ val x y t = 1 ∧
      ∀ a b : G, val a b t = 1 → val a b w = 1

def through (G : Type) [Group G] (x y : H) (n : ℕ) :=
  ∀ w : Word, binary w → w.length ≤ n → val x y w = 1 → holds G w

theorem classify (h : Five G) {x y : H} (data : scan G x y)
    (secondHit : val x y second.toList = 1) :
    through G x y 60 ↔ ∀ a b : G, val a b L.toList = val a b R.toList := by
  constructor
  · intro test a b
    have hc : binary second.toList := by unfold binary second; decide +kernel
    have hl : second.toList.length ≤ 60 := by unfold second; decide +kernel
    exact (second_iff h a b).mp (test second.toList hc hl secondHit a b)
  · intro law w
    have H₀ := (both h).mpr law
    induction w using WellFounded.induction (measure List.length).wf with
    | h w ih =>
      intro hb hn he
      rcases data w hb hn he with e | ⟨i,rfl|rfl⟩ | ⟨t,bt,lt,hit,k⟩
      · exact e
      · exact fun a b => (rotation a b first i).mp (H₀ a b).1
      · exact fun a b => (rotation a b second i).mp (H₀ a b).2
      · exact fun a b => k a b (ih t lt bt (lt.le.trans hn) hit a b)

theorem below {x y : H} (data : scan G x y) :
    through G x y 59 := by
  intro w
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    intro hb hn he
    rcases data w hb (by omega) he with e | ⟨i,rfl|rfl⟩ | ⟨t,bt,lt,hit,k⟩
    · exact e
    · have hlen : first.toList.length = 60 := by unfold first; decide +kernel
      simp only [rot,List.length_append,List.length_drop,List.length_take,hlen] at hn
      omega
    · have hlen : second.toList.length = 60 := by unfold second; decide +kernel
      simp only [rot,List.length_append,List.length_drop,List.length_take,hlen] at hn
      omega
    · exact fun a b => k a b (ih t lt bt (lt.le.trans hn) hit a b)
#print axioms below
#print axioms classify
end AtSixty
