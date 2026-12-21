-- codex-8e3d, #326
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

/-!
Two changes of basis for the pentagon. The group-theoretic input beyond exponent five is adjacency.
-/
namespace PentagonSelection

variable {G : Type*} [Group G]

def Together (x y : G) : Prop :=
  ∃ S : Subgroup G, Finite S ∧ x ∈ S ∧ y ∈ S

def Adjacent (G : Type*) [Group G] : Prop :=
  ∀ x t : G, Together x (t * x * t⁻¹) → Together x t

def edge (a b : G) := a * b * a⁻¹ * b⁻¹
def mark (c p : G) := p * c * p⁻¹

def place (a b : G) (i r : Fin 5) :=
  (b ^ i.val)⁻¹ * a * b ^ (3 * i.val) * b ^ r.val

def Frame (L : G → Prop) (a b : G) : Prop :=
  ∃ r : Fin 4 → Fin 5, Function.Injective r ∧
    ∀ j : Fin 4, ∃ i : Fin 5, L (mark (edge a b) (place a b i (r j)))

lemma Together.change {x y : G} (h : Together x y) (t : G) :
    Together (t⁻¹ * x * t) (t⁻¹ * y * t) := by
  obtain ⟨S, hS, hx, hy⟩ := h
  let f : G →* G := {
    toFun := fun z => t⁻¹ * z * t
    map_one' := by group
    map_mul' := by intros; group }
  refine ⟨S.map f, ?_, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
  exact Finite.of_surjective (fun z : S => (⟨f z, ⟨z, z.property, rfl⟩⟩ : S.map f))
    (by rintro ⟨z, u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩)

lemma relative (adj : Adjacent G) (c p q : G)
    (h : Together (mark c p) (mark c q)) : Together c (p⁻¹ * q) := by
  apply adj
  have hh := h.change p
  unfold mark at hh
  rw [show p⁻¹ * (p * c * p⁻¹) * p = c by group,
    show p⁻¹ * (q * c * q⁻¹) * p = p⁻¹ * q * c * (p⁻¹ * q)⁻¹ by group] at hh
  exact hh

lemma shear_edge (a b : G) (j : ℕ) : edge (a * b ^ j) b = edge a b := by
  unfold edge
  group

lemma edge_second (adj : Adjacent G) (a b : G)
    (h : Together (edge a b) b) : Together a b := by
  obtain ⟨S, hS, hc, hb⟩ := h
  have e : a * b * a⁻¹ ∈ S := by
    simpa [edge, mul_assoc] using S.mul_mem hc hb
  obtain ⟨H, hH, hb', ha⟩ := adj b a ⟨S, hS, hb, e⟩
  exact ⟨H, hH, ha, hb'⟩

lemma edge_first (adj : Adjacent G) (a b : G)
    (h : Together (edge a b) a) : Together a b := by
  obtain ⟨S, hS, hc, ha⟩ := h
  have e : b * a * b⁻¹ ∈ S := by
    rw [show b * a * b⁻¹ = (edge a b)⁻¹ * a by unfold edge; group]
    exact S.mul_mem (S.inv_mem hc) ha
  exact adj a b ⟨S, hS, ha, e⟩

def Small (L : G → Prop) : Prop := ∀ x y, L x → L y → Together x y

lemma pow_reduce (b : G) (five : b^5 = 1) (n : ℕ) : b ^ n = b ^ (n % 5) := by
  calc b ^ n = b ^ (n % 5 + 5 * (n / 5)) := congrArg (b ^ ·) (Nat.mod_add_div n 5).symm
       _ = b ^ (n % 5) := by rw [pow_add, pow_mul, five, one_pow, mul_one]

lemma row (adj : Adjacent G) (a b : G) (five : b^5 = 1)
    (i r s : Fin 5) (ne : r ≠ s)
    (h : Together (mark (edge a b) (place a b i r)) (mark (edge a b) (place a b i s))) :
    Together a b := by
  apply edge_second adj
  have hh := relative adj _ _ _ h
  have inv : (b ^ r.val)⁻¹ = b ^ (5 - r.val) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt r.isLt), five]
  have e : (place a b i r)⁻¹ * place a b i s = b ^ (5 - r.val + s.val) := by
    unfold place
    rw [pow_add, ← inv]
    group
  rw [e] at hh
  obtain ⟨S, hS, hc, hb⟩ := hh
  have fact : ∀ u v : Fin 5, u ≠ v → ∃ n : Fin 5, ((5 - u.val + v.val)*n.val)%5 = 1 := by
    decide
  obtain ⟨n, hn⟩ := fact r s ne
  have mem := S.pow_mem hb n.val
  rw [← pow_mul, pow_reduce b five, hn, pow_one] at mem
  exact ⟨S, hS, hc, mem⟩

lemma rows (adj : Adjacent G) (a b : G) (five : b^5 = 1)
    {L : G → Prop} (small : Small L) (frame : Frame L a b) (inf : ¬Together a b) :
    ∃ i r : Fin 4 → Fin 5, Function.Injective i ∧
      ∀ j, L (mark (edge a b) (place a b (i j) (r j))) := by
  obtain ⟨r, hr, h⟩ := frame
  choose i hi using h
  refine ⟨i, r, ?_, hi⟩
  intro j k e
  by_contra ne
  have hk := hi k
  rw [← e] at hk
  exact inf (row adj a b five _ _ _ (hr.ne ne) (small _ _ (hi j) hk))

lemma four_rows (i : Fin 4 → Fin 5) (hi : Function.Injective i)
    (u v : Fin 5) (h : u ≠ v) : ∃ j, i j = u ∨ i j = v := by
  by_contra hn
  have avoid (j : Fin 4) : i j ≠ u ∧ i j ≠ v := not_or.mp (fun h => hn ⟨j,h⟩)
  let f : Option (Fin 4) → Fin 5 := fun x => x.elim u i
  have hf : Function.Injective f := by
    intro x y he
    cases x <;> cases y
    · rfl
    · exact False.elim ((avoid _).1 he.symm)
    · exact False.elim ((avoid _).1 he)
    · exact congrArg some (hi he)
  have sur : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp⟩ |>.2
  obtain ⟨x, hx⟩ := sur v
  cases x with
  | none => exact h hx
  | some j => exact (avoid j).2 hx

lemma unshear (adj : Adjacent G) (a b : G) (k : ℕ)
    (h : Together (edge a b) (a * b^k)) : Together a b := by
  rw [← shear_edge a b k] at h
  obtain ⟨S, hS, hab, hb⟩ := edge_first adj _ _ h
  have ha := S.mul_mem hab (S.inv_mem (S.pow_mem hb k))
  rw [mul_inv_cancel_right] at ha
  exact ⟨S, hS, ha, hb⟩

lemma blocked (adj : Adjacent G) (a b : G) (five : b^5 = 1)
    {L : G → Prop} (small : Small L) (frame : Frame L a b)
    (root : L (mark (edge a b) b⁻¹)) : Together a b := by
  by_contra inf
  obtain ⟨i, r, hi, h⟩ := rows adj a b five small frame inf
  obtain ⟨j, hj⟩ := four_rows i hi 0 1 (by decide)
  have both := small _ _ root (h j)
  apply inf
  rcases hj with hj | hj
  · rw [hj] at both
    have e : mark (edge a b) b⁻¹ = mark (edge a b) (b⁻¹ * (edge a b)⁻¹) := by
      unfold mark
      group
    rw [e] at both
    have rel := relative adj _ _ _ both
    have eq : (b⁻¹ * (edge a b)⁻¹)⁻¹ * place a b 0 (r j) =
        a * b ^ (1 + (r j).val) := by
      simp only [place, edge, Fin.val_zero, mul_zero, pow_zero, pow_add, pow_one]
      group
    rw [eq] at rel
    exact unshear adj a b _ rel
  · rw [hj] at both
    have rel := relative adj _ _ _ both
    have eq : (b⁻¹)⁻¹ * place a b 1 (r j) = a * b ^ (3 + (r j).val) := by
      simp only [place, Fin.val_one, mul_one, pow_one, pow_add]
      group
    rw [eq] at rel
    exact unshear adj a b _ rel

lemma special (a b : G) (five : b^5 = 1) (i r : Fin 5) (h : i = 0 ∨ i = 4) :
    ∃ (d : G) (j : Fin 5), (d = 1 ∨ d = (edge a b)⁻¹) ∧
      place a b i r = d * (a * b ^ j.val) := by
  rcases h with rfl | rfl
  · exact ⟨1, r, Or.inl rfl, by simp [place]⟩
  · let n := 1 + 3 * (4 : Fin 5).val + r.val
    refine ⟨(edge a b)⁻¹, ⟨n % 5, Nat.mod_lt _ (by decide)⟩, Or.inr rfl, ?_⟩
    have inv : (b ^ (4 : Fin 5).val)⁻¹ = b := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ]
      exact five
    change place a b 4 r = (edge a b)⁻¹ * (a * b ^ (n % 5))
    rw [← pow_reduce b five n]
    unfold place n edge
    rw [inv, pow_add, pow_add, pow_one]
    group

def childA (p b d : G) := d * (p * b * p⁻¹) * d⁻¹
def childB (p d : G) := d * p⁻¹ * d⁻¹

lemma child_edge (p b d : G) (hd : d = 1 ∨ d = (edge p b)⁻¹) :
    edge (childA p b d) (childB p d) = edge p b := by
  have eq : edge (childA p b d) (childB p d) = d * edge p b * d⁻¹ := by
    unfold edge childA childB
    group
  rw [eq]
  rcases hd with rfl | rfl <;> group

lemma child_mark (p b d : G) (hd : d = 1 ∨ d = (edge p b)⁻¹) :
    mark (edge (childA p b d) (childB p d)) (childB p d)⁻¹ =
    mark (edge p b) (d * p) := by
  rw [child_edge _ _ _ hd]
  unfold mark childB
  rcases hd with rfl | rfl <;> group

lemma child_finite (p b d : G) (h : Together (childA p b d) (childB p d)) :
    Together p b := by
  have hh := h.change d
  unfold childA childB at hh
  rw [show d⁻¹ * (d * (p * b * p⁻¹) * d⁻¹) * d = p * b * p⁻¹ by group,
    show d⁻¹ * (d * p⁻¹ * d⁻¹) * d = p⁻¹ by group] at hh
  obtain ⟨S, hS, h1, h2⟩ := hh
  have hp := S.inv_mem h2
  rw [inv_inv] at hp
  have hb := S.mul_mem (S.mul_mem h2 h1) hp
  rw [show p⁻¹ * (p * b * p⁻¹) * p = b by group] at hb
  exact ⟨S, hS, hp, hb⟩

/-- Four distinct shears may be chosen separately in each of the eleven frames. -/
theorem finite_of_small (adj : Adjacent G) (five : ∀ x : G, x^5 = 1)
    (a b : G) {L : G → Prop} (small : Small L)
    (base : Frame L a b)
    (children : ∀ (d : G) (j : Fin 5), (d = 1 ∨ d = (edge a b)⁻¹) →
      Frame L (childA (a * b ^ j.val) b d) (childB (a * b ^ j.val) d)) :
    Together a b := by
  by_contra inf
  obtain ⟨i, r, hi, h⟩ := rows adj a b (five b) small base inf
  obtain ⟨k, hk⟩ := four_rows i hi 0 4 (by decide)
  obtain ⟨d, j, hd, he⟩ := special a b (five b) _ (r k) hk
  let p := a * b ^ j.val
  have hd' : d = 1 ∨ d = (edge p b)⁻¹ := by
    simpa only [p, shear_edge] using hd
  have root : L (mark (edge (childA p b d) (childB p d)) (childB p d)⁻¹) := by
    rw [child_mark _ _ _ hd', show edge p b = edge a b from shear_edge a b j.val]
    rw [← show place a b (i k) (r k) = d * p from he]
    exact h k
  have hf := blocked adj _ _ (five _) small (children d j hd) root
  obtain ⟨S, hS, hp, hb⟩ := child_finite _ _ _ hf
  have ha := S.mul_mem hp (S.inv_mem (S.pow_mem hb j.val))
  change (a * b ^ j.val) * (b ^ j.val)⁻¹ ∈ S at ha
  rw [mul_inv_cancel_right] at ha
  exact inf ⟨S, hS, ha, hb⟩

/-- At least two of the available marks generate an infinite subgroup. -/
theorem select_pair (adj : Adjacent G) (five : ∀ x : G, x^5 = 1)
    (a b : G) {L : G → Prop} (inf : ¬Together a b)
    (base : Frame L a b)
    (children : ∀ (d : G) (j : Fin 5), (d = 1 ∨ d = (edge a b)⁻¹) →
      Frame L (childA (a * b ^ j.val) b d) (childB (a * b ^ j.val) d)) :
    ∃ x y, L x ∧ L y ∧ ¬Together x y := by
  by_contra h
  apply inf
  refine finite_of_small adj five a b (L := L) ?_ base children
  intro x y hx hy
  by_contra hn
  exact h ⟨x, y, hx, hy, hn⟩

#print axioms finite_of_small
#print axioms select_pair

end PentagonSelection
