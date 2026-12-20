-- codex-2f29
import Planes
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! A sufficient induction on spaces of relations. The spanning hypothesis is open. -/
namespace Star

variable {G V : Type} [Group G] [AddCommGroup V] [Module k V]
variable {D K : Subgroup G}

abbrev Rows (G : Type) := G →₀ k
noncomputable def atom (x : G) : Rows G := Finsupp.single x 1

noncomputable def readRows (h : G → V) : Rows G →ₗ[k] V :=
  Finsupp.linearCombination k h

omit [Group G] in
@[simp] theorem read_atom (h : G → V) (x : G) : readRows h (atom x) = h x := by
  simp [readRows, atom, Finsupp.linearCombination_single]

noncomputable def pack (l : List G) : Rows G := (l.map atom).sum

theorem read_pack (E : Charge D V) (l : List G) (hl : ∀ a ∈ l, a ∈ D) :
    readRows E.h (pack l) = E.h l.prod := by
  induction l with
  | nil =>
    have h := E.mul D.one_mem D.one_mem
    rw [one_mul] at h
    simp only [pack, List.map_nil, List.sum_nil, map_zero, List.prod_nil]
    exact (add_left_cancel (show E.h 1 + E.h 1 = E.h 1 + 0 by rw [← h, add_zero])).symm
  | cons a l ih =>
    have ht : ∀ b ∈ l, b ∈ D := fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
    have h : pack (a :: l) = atom a + pack l := rfl
    rw [h, map_add, read_atom, ih ht, List.prod_cons, E.mul (hl a List.mem_cons_self)
      (D.toSubmonoid.list_prod_mem ht)]

noncomputable def windowRows (z u : G) : Rows G :=
  atom (orbit (z⁻¹ ^ 2) u) + atom (orbit z⁻¹ u) + atom u +
    atom (orbit z u) + atom (orbit (z ^ 2) u)

theorem read_window (E : Charge D k) (z u : G) :
    readRows E.h (windowRows z u) = orbitSum E z u := by
  simp [windowRows, orbitSum]

/-- A resolution with a local potential. Each row has an actual edge description, and
the dependency is balanced even on the resolution. -/
def geometric (E : Charge D k) (r : Rows G) : Prop :=
  ∃ (I P Q : Type) (g : Graph P Q) (w : I → Walk Q) (x y z : Q → k) (a : I → G)
      (c : (I → k) →ₗ[k] k),
    (∀ h : G → k, readRows h r = c (fun i ↦ h (a i))) ∧
    (∀ i, E.h (a i) = area x y (w i) + total z (w i)) ∧
    (∀ i, ∃ s t, follows g s t (w i)) ∧
    (∀ i, total x (w i) = 0 ∧ total y (w i) = 0) ∧ balanced w c ∧
    (small g w x y ∨ small g w y x)

theorem geometric_zero {E : Charge D k} {r : Rows G} (h : geometric E r) :
    readRows E.h r = 0 := by
  obtain ⟨I, P, Q, g, w, x, y, z, a, c, hr, hp, hw, he, hc, hl⟩ := h
  have ha : (fun i ↦ E.h (a i)) =
      (fun i ↦ area x y (w i)) + (fun i ↦ total z (w i)) := funext hp
  rw [hr, ha, map_add, cancel g w x y hw he c hc hl, hc, zero_add]

/-- The four internal letters besides a. The final generator is used via a * e. -/
structure Mark (D : Subgroup G) (E : Charge D k) where
  chart : Chart E
  a : G
  b : G
  c : G
  d : G
  e : G
  mb : b ∈ D
  mc : c ∈ D
  md : d ∈ D
  mae : a * e ∈ D
  tb : orbit a b ∈ D
  tc : orbit a c ∈ D
  td : orbit a d ∈ D
  eb : E.h (orbit a b) = E.h b + 1
  ec : E.h (orbit a c) = E.h c
  ed : E.h (orbit a d) = E.h d - 1

variable {E : Charge D k} (M : Mark D E)

theorem pentagon :
    E.h (M.a * M.e * M.d * M.c * M.b) = E.h (M.a * M.b * M.c * M.d * M.e) := by
  have eq : M.a * M.b * M.c * M.d * M.e =
      orbit M.a M.b * orbit M.a M.c * orbit M.a M.d * (M.a * M.e) := by
    unfold orbit
    group
  have h := D.mul_mem M.mae M.md
  have t := D.mul_mem M.tb M.tc
  rw [eq, E.mul (D.mul_mem h M.mc) M.mb, E.mul h M.mc, E.mul M.mae M.md,
    E.mul (D.mul_mem t M.td) M.mae, E.mul t M.td, E.mul M.tb M.tc, M.eb, M.ec, M.ed]
  abel

/-- Each constructor specifies a rule independently of the vanishing being proved. -/
inductive Rule : Rows G → Prop where
  | one {z u : G} (w : Window D z u) :
    Rule (atom ((z * u) ^ 5) - atom (z ^ 5) - windowRows z u)
  | two {z u : G} (w : Window D z u) :
    Rule (atom ((z ^ 2 * u) ^ 5) - (atom (z ^ 5) + atom (z ^ 5)) - windowRows z u)
  | line (S : Subgroup G) (small : M.chart.line S) (p q : List G)
      (hp : ∀ x ∈ p, x ∈ S) (hq : ∀ x ∈ q, x ∈ S)
      (eq : p.prod = q.prod) : Rule (pack p - pack q)
  | turn {p : G} (hp : p ∈ M.chart.K) (q : G) :
      Rule (atom (orbit p (q^5)) - atom (q^5))
  | product (p q : List G) (hp : ∀ x ∈ p, x ∈ D) (hq : ∀ x ∈ q, x ∈ D)
      (eq : p.prod = q.prod) : Rule (pack p - pack q)
  | reverse (p q : List G) (hp : ∀ x ∈ p, x ∈ D) (hq : ∀ x ∈ q, x ∈ D)
      (ep : p.prod = M.a * M.e * M.d * M.c * M.b)
      (eq : q.prod = M.a * M.b * M.c * M.d * M.e) : Rule (pack p - pack q)

theorem rule_zero {r : Rows G} (hr : Rule M r) : readRows E.h r = 0 := by
  cases hr with
  | one w => rw [map_sub, map_sub, read_atom, read_atom, read_window, norm_one E w]; abel
  | two w => rw [map_sub, map_sub, map_add, read_atom, read_atom, read_window, norm_two E w]; abel
  | line S small p q hp hq eq =>
    let L := M.chart.restrict S small
    change readRows L.h (pack p - pack q) = 0
    rw [map_sub, read_pack L p hp, read_pack L q hq, eq, sub_self]
  | turn hp q => rw [map_sub, read_atom, read_atom, M.chart.turn hp, sub_self]
  | product p q hp hq eq => rw [map_sub, read_pack E p hp, read_pack E q hq, eq, sub_self]
  | reverse p q hp hq ep eq =>
    rw [map_sub, read_pack E p hp, read_pack E q hq, ep, eq, pentagon M, sub_self]

/-- The right hand side of the finite comparison on the star alphabet. -/
def rhs (b c d : G) : G := b * d * b⁻¹ * d * c * b⁻¹ * c * d⁻¹ * c⁻¹ * c⁻¹ * b

theorem rhs_mem {b c d : G} (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K) : rhs b c d ∈ K := by
  unfold rhs
  repeat' first | assumption | apply K.mul_mem | apply K.inv_mem

theorem rhs_read (l : Charge K k) {b c d : G} (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K) :
    l.h (rhs b c d) = l.h d := by
  have u := K.inv_mem hb
  have v := K.inv_mem hc
  have w := K.inv_mem hd
  have h₁ := K.mul_mem hb hd
  have h₂ := K.mul_mem h₁ u
  have h₃ := K.mul_mem h₂ hd
  have h₄ := K.mul_mem h₃ hc
  have h₅ := K.mul_mem h₄ u
  have h₆ := K.mul_mem h₅ hc
  have h₇ := K.mul_mem h₆ w
  have h₈ := K.mul_mem h₇ v
  rw [rhs, l.mul (K.mul_mem h₈ v) hb, l.mul h₈ v, l.mul h₇ v, l.mul h₆ w, l.mul h₅ hc,
    l.mul h₄ u, l.mul h₃ hc, l.mul h₂ hd, l.mul h₁ u, l.mul hb hd, l.inv hb, l.inv hc, l.inv hd]
  abel

def delta : G := orbit M.a M.d * (rhs M.b M.c M.d)⁻¹

theorem delta_value : E.h (delta M) = -1 := by
  have h := rhs_mem M.mb M.mc M.md
  rw [delta, E.mul M.td (D.inv_mem h), M.ed, E.inv h, rhs_read E M.mb M.mc M.md]
  abel

theorem delta_incidence (h : Charge K k) (a : M.a ∈ K) (b : M.b ∈ K)
    (c : M.c ∈ K) (d : M.d ∈ K) : h.h (delta M) = 0 := by
  have r := rhs_mem b c d
  rw [delta, orbit, h.mul (K.mul_mem (K.mul_mem a d) (K.inv_mem a)) (K.inv_mem r),
    h.mul (K.mul_mem a d) (K.inv_mem a), h.mul a d, h.inv a, h.inv r, rhs_read h b c d]
  abel

/-- Kₙ is the actual subgroup used for the incidence test at n, so that a new relation
among earlier rows is included. Length may count syllables, letters, or another exhaustion. -/
structure Tower (M : Mark D E) where
  len : G → ℕ
  sub : ℕ → Subgroup G
  ma : ∀ n, M.a ∈ sub n
  mb : ∀ n, M.b ∈ sub n
  mc : ∀ n, M.c ∈ sub n
  md : ∀ n, M.d ∈ sub n
  powers : ∀ n x, len x ≤ n → x ^ 5 ∈ sub n

variable {M} (T : Tower M)

def shortPower (n : ℕ) (g : G) : Prop := ∃ x : G, T.len x ≤ n ∧ x ^ 5 = g

def relation (n : ℕ) (r : Rows G) : Prop :=
  r ∈ Submodule.span k (atom '' {g | shortPower T n g}) ∧
  ∀ l : Charge (T.sub n) k, readRows l.h r = 0

def Covered : Prop := ∀ n r, relation T n r →
  ∃ p, (p = 0 ∨ ∃ m < n, relation T m p) ∧ r - p ∈ Submodule.span k {v | Rule M v}

theorem induction_step (cover : Covered T) (n : ℕ) :
    ∀ r, relation T n r → readRows E.h r = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hr
    obtain ⟨p, hp, hdiff⟩ := cover n r hr
    have hz : readRows E.h p = 0 := by
      rcases hp with rfl | ⟨m, hm, hrel⟩
      · exact map_zero _
      · exact ih m hm _ hrel
    have sub : Submodule.span k {v | Rule M v} ≤ (readRows E.h).ker := by
      apply Submodule.span_le.mpr
      exact fun _ h ↦ LinearMap.mem_ker.mpr (rule_zero M h)
    have h := LinearMap.mem_ker.mp (sub hdiff)
    rwa [map_sub, hz, sub_zero] at h

theorem pack_mem (l : List G) (n : ℕ) (hl : ∀ x ∈ l, shortPower T n x) :
    pack l ∈ Submodule.span k (atom '' {g | shortPower T n g}) := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons x l ih =>
    have h : pack (x :: l) = atom x + pack l := rfl
    rw [h]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨x, hl x List.mem_cons_self, rfl⟩)
      (ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb))

theorem common_stage (l : List G) : ∃ n, ∀ x ∈ l, T.len x ≤ n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max (T.len a) n, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact le_trans (hn _ h) (le_max_right _ _)

/-- A finite product in the ambient group would define a genuine incidence relation at
some stage. The contradiction uses the marked value and the spanning hypothesis. -/
theorem exclude_product (cover : Covered T) (powers : ∀ x : G, x ^ 5 ∈ D)
    (roots : List G) : (roots.map (fun x ↦ x ^ 5)).prod ≠ delta M := by
  intro eq
  obtain ⟨n, hn⟩ := common_stage T roots
  let l := roots.map (fun x ↦ x ^ 5)
  have short : ∀ y ∈ l, shortPower T n y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨x, hn x hx, rfl⟩
  have rel : relation T n (pack l) := by
    refine ⟨pack_mem T l n short, fun h ↦ ?_⟩
    have mem : ∀ y ∈ l, y ∈ T.sub n := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := short y hy
      exact T.powers n x hx
    rw [read_pack h l mem, show l.prod = delta M from eq]
    exact delta_incidence M h (T.ma n) (T.mb n) (T.mc n) (T.md n)
  have e := induction_step T cover n _ rel
  have memD : ∀ y ∈ l, y ∈ D := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := short y hy
    exact powers x
  rw [read_pack E l memD, show l.prod = delta M from eq, delta_value] at e
  exact (by decide : (1 : k) ≠ 0) (neg_eq_zero.mp e)

end Star
