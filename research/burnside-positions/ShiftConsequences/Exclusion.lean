-- codex-2f29. An obstruction from products of an equal-power conjugate pair.
import Conjugates

namespace ThreeShifts
variable {G : Type*} [Group G]

/-- Every centralizer of a nonidentity element is its cyclic subgroup. -/
def CyclicCentralizers (G : Type*) [Group G] : Prop :=
  ∀ x y : G, x ≠ 1 → Commute x y → ∃ k : ℕ, y = x^k

/-- D is a union of conjugacy classes, closed under nonzero powers. The last
condition expresses the exclusion of quotients of two conjugates. -/
structure PowerClasses (D : G → Prop) : Prop where
  conjugate : ∀ {x : G}, D x → ∀ g, D (cj x g)
  power : ∀ {x : G} (n : ℕ), D x → x^n ≠ 1 → D (x^n)
  quotient : ∀ {x : G}, D x → ∀ u v, ¬ D (cj x u * (cj x v)⁻¹)

private theorem from_centralizer {D : G → Prop} (d : PowerClasses D)
    (cyc : CyclicCentralizers G) {x y : G} (dx : D x) (nx : x ≠ 1)
    (ny : y ≠ 1) (c : Commute x y) : D y := by
  obtain ⟨k, rfl⟩ := cyc x y nx c
  exact d.power k dx ny

/-- Neither entry of a commutator in D can belong to D. -/
theorem comm_left {D : G → Prop} (d : PowerClasses D) {u v : G}
    (hu : D u) : ¬ D (diff u v) := by
  intro hc
  have he : cj (diff u v) u⁻¹ = cj u v * (cj u 1)⁻¹ := by unfold diff cj; group
  exact d.quotient hu v 1 (he ▸ d.conjugate hc u⁻¹)

theorem comm_right {D : G → Prop} (d : PowerClasses D) {u v : G}
    (hv : D v) : ¬ D (diff u v) := by
  intro hc
  have he : cj (diff u v) v⁻¹ = cj v 1 * (cj v u)⁻¹ := by unfold diff cj; group
  exact d.quotient hv 1 u (he ▸ d.conjugate hc v⁻¹)

/-- Even when the outer commutator vanishes, the second factor cannot lie
in D. This uses cyclic centralizers twice and does not require the S67 scan. -/
theorem excluded {D : G → Prop} (d : PowerClasses D)
    (cyc : CyclicCentralizers G) (A U Q P g : G)
    (ha : D A) (hl : diff A U ≠ 1) (hq : Q ≠ 1) (hp : P ≠ 1) (dp : D P)
    (c : Commute (cj (diff (diff A U) Q) g) P) : ¬ D Q := by
  intro dq
  by_cases he : diff (diff A U) Q = 1
  · have eq : Commute Q (diff A U) := by
      unfold diff cj at he
      change Q * (A⁻¹ * (U⁻¹*A*U)) = (A⁻¹ * (U⁻¹*A*U)) * Q
      calc
        _ = Q * (A⁻¹ * (U⁻¹*A*U)) *
          ((A⁻¹ * (U⁻¹*A*U))⁻¹ * (Q⁻¹ * (A⁻¹ * (U⁻¹*A*U)) * Q)) := by rw [he,mul_one]
        _ = _ := by group
    exact comm_left d ha (from_centralizer d cyc dq hq hl eq)
  · have hn : cj (diff (diff A U) Q) g ≠ 1 := by
      intro e
      apply he
      calc
        _ = cj (cj (diff (diff A U) Q) g) g⁻¹ := by unfold cj; group
        _ = 1 := by rw [e]; simp [cj]
    have hw := from_centralizer d cyc dp hp hn c.symm
    have hz := d.conjugate hw g⁻¹
    rw [show cj (cj (diff (diff A U) Q) g) g⁻¹ = diff (diff A U) Q by unfold cj; group] at hz
    exact comm_right d dq hz

#print axioms comm_left
#print axioms comm_right
#print axioms excluded
end ThreeShifts
