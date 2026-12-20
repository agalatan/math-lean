-- codex-2f29
import Burnside5.Core.FortyTwo
import Burnside5.Core.PCClass
import Burnside5.Core.Depth

/-! The two weight-eleven rows of the HWW commutator table. -/
namespace Burnside5.Burnside.Last

open Subgroup Residual

variable {G H : Type} [Group G] [Group H]

/-- The basis letter obtained along the chain 2,3,5,8,10,14,18,22. -/
def z22 (x y : G) : G := cm (cm (cm (cm (cm (cm (cm y x) y) y) x) y) x) y

def z28 (x y : G) : G := cm (z22 x y) y
def z32 (x y : G) : G := cm (cm (cm (z22 x y) x) x) x
def z33 (x y : G) : G := cm (cm (z28 x y) x) x

/-- Literal HWW generator 34, with the same spelling in every group. -/
def z (x y : G) : G := cm (z33 x y) x

private theorem map_cm (f : G →* H) (x y : G) : f (cm x y) = cm (f x) (f y) := by
  simp only [cm, cj, map_inv, map_mul]

theorem map_z32 (f : G →* H) (x y : G) : f (z32 x y) = z32 (f x) (f y) := by
  simp only [z32, z22, map_cm]

theorem map_z33 (f : G →* H) (x y : G) : f (z33 x y) = z33 (f x) (f y) := by
  simp only [z33, z28, z22, map_cm]

theorem map_z (f : G →* H) (x y : G) : f (z x y) = z (f x) (f y) := by
  rw [z, map_cm, map_z33, z]

open Depth

theorem z_deep (x y : G) : At 11 (z x y) := by
  have a := at_zero x
  have b := at_zero y
  have e := ((((((b.bracket a).bracket b).bracket b).bracket a).bracket b).bracket a).bracket b
  exact ((((e.bracket b).bracket a).bracket a).bracket a).reindex rfl

private theorem central_of_deep [Finite G] (h : Five G) {x y u : G}
    (gen : closure ({x,y} : Set G) = ⊤) (hu : At 11 u) : u ∈ center G := by
  apply mem_center_iff.mpr
  intro t
  apply cm_eq_one_iff.mp
  have e := hu.bracket (at_zero t)
  unfold At at e
  change cm u t ∈ (⊤ : Subgroup G).lowerCentralSeries 12 at e
  rwa [(PC.Good.of_finite PC.step G h x y).class_bound gen, mem_bot] at e

theorem finite_z [Finite G] (h : Five G) {x y : G} (gen : closure ({x,y} : Set G) = ⊤) :
    z x y ∈ center G := central_of_deep h gen (z_deep x y)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem chain {g : ℕ → G} (m : PC.Matches g PC.entry) :
    z32 (g 1) (g 2) = g 32 ∧ z33 (g 1) (g 2) = g 33 ∧ z (g 1) (g 2) = g 34 := by
  have s (i j k : ℕ) (lt : j < i) (e : PC.entry i j = [k]) :
      cm (g i) (g j) = g k := by
    rw [m i j lt, e, PC.vcons, show PC.value g [] = 1 from rfl, mul_one]
  have e22 : z22 (g 1) (g 2) = g 22 := by
    rw [z22, s 2 1 3 (by decide) (by decide +kernel), s 3 2 5 (by decide) (by decide +kernel),
      s 5 2 8 (by decide) (by decide +kernel), s 8 1 10 (by decide) (by decide +kernel),
      s 10 2 14 (by decide) (by decide +kernel), s 14 1 18 (by decide) (by decide +kernel),
      s 18 2 22 (by decide) (by decide +kernel)]
  have e32 : z32 (g 1) (g 2) = g 32 := by
    rw [z32, e22, s 22 1 27 (by decide) (by decide +kernel),
      s 27 1 30 (by decide) (by decide +kernel), s 30 1 32 (by decide) (by decide +kernel)]
  have e33 : z33 (g 1) (g 2) = g 33 := by
    rw [z33, z28, e22, s 22 2 28 (by decide) (by decide +kernel),
      s 28 1 31 (by decide) (by decide +kernel), s 31 1 33 (by decide) (by decide +kernel)]
  exact ⟨e32,e33,by rw [z,e33,s 33 1 34 (by decide) (by decide +kernel)]⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem finite_pairing [Finite G] (h : Five G) (x y : G) :
    cm (z32 x y) x = 1 ∧ cm (z32 x y) y = z x y ^ 2 ∧
    cm (z33 x y) x = z x y ∧ cm (z33 x y) y = 1 := by
  obtain ⟨g, rfl, rfl, _, _, m⟩ := PC.Good.of_finite PC.step G h x y
  obtain ⟨e32,e33,ez⟩ := chain m
  rw [e32,e33,ez, m 33 1 (by decide),show PC.entry 33 1 = [34] by decide +kernel,
    m 32 1 (by decide), m 32 2 (by decide), m 33 2 (by decide),
    show PC.entry 32 1 = [] by decide +kernel, show PC.entry 32 2 = [34,34] by decide +kernel,
    show PC.entry 33 2 = [] by decide +kernel]
  simp only [PC.vcons, show PC.value g [] = 1 from rfl, mul_one, pow_two, and_self]

theorem finite_pair_of_central {x y : G} (h : Five G) (hz : z x y ∈ center G) :
    Finite (closure ({z28 x y,x} : Set G)) := by
  apply Engel.finite_of_zero h (n := 4)
  exact cm_eq_one_iff.mpr (mem_center_iff.mp hz x)

private theorem central_step_of_cm {L : Subgroup G} [L.Normal] {a : G}
    (hal : ∀ u, cm a u ∈ L) :
    QuotientGroup.mk' L a ∈ center (G ⧸ L) := by
  apply mem_center_iff.mpr
  intro t
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective L t
  rw [← cm_eq_one_iff, ← map_cm]
  exact (QuotientGroup.eq_one_iff (N := L) (cm a u)).mpr (hal u)

private theorem central_step {i : ℕ} {a : G} (ha : At i a) :
    QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (i+1)) a ∈
      center (G ⧸ (⊤ : Subgroup G).lowerCentralSeries (i+1)) := by
  apply central_step_of_cm
  intro u
  have e := (ha.bracket (at_zero u)).reindex (j := i+1) rfl
  unfold At at e
  exact e

private theorem cm_congr {a b : G} (h : a * b⁻¹ ∈ center G) (c : G) : cm a c = cm b c := by
  rw [show a = (a*b⁻¹)*b by group]
  generalize he : a*b⁻¹ = u at *
  have hc := mem_center_iff.mp h c⁻¹
  unfold cm cj
  rw [← mul_assoc c⁻¹, hc]
  group

private theorem invRight {a b : G} (h : cm a b ∈ center G) : cm a b⁻¹ = (cm a b)⁻¹ := by
  calc
    cm a b⁻¹ = b * (cm a b)⁻¹ * b⁻¹ := by unfold cm cj; group
    _ = _ := by rw [mem_center_iff.mp ((center G).inv_mem h) b]; group

private theorem invBoth {a b : G} (h : cm a b ∈ center G) : cm a⁻¹ b⁻¹ = cm a b := by
  calc
    cm a⁻¹ b⁻¹ = (a*b) * cm a b * (a*b)⁻¹ := by unfold cm cj; group
    _ = _ := by rw [mem_center_iff.mp h (a*b)]; group

private def Pos (i : ℕ) (u v : G) : Prop := At i u ∧ At (i+1) (v*u⁻¹)
private def Neg (i : ℕ) (u v : G) : Prop := At i u ∧ At (i+1) (v*u)

private theorem Pos.next {i : ℕ} {u v : G} (e : Pos i u v) (b : G) :
    Neg (i+1) (cm u b) (cm v b⁻¹) := by
  have hc := e.1.bracket (at_zero b)
  refine ⟨hc, ?_⟩
  let L := (⊤ : Subgroup G).lowerCentralSeries (i+1+1)
  have he := central_step e.2
  have hf := central_step hc
  rw [map_mul, map_inv] at he
  rw [map_cm] at hf
  apply (QuotientGroup.eq_one_iff (N := L) _).mp
  change QuotientGroup.mk' L _ = 1
  rw [map_mul, map_cm, map_inv, map_cm, cm_congr he, invRight hf, inv_mul_cancel]

private theorem Neg.next {i : ℕ} {u v : G} (e : Neg i u v) (b : G) :
    Pos (i+1) (cm u b) (cm v b⁻¹) := by
  have hc := e.1.bracket (at_zero b)
  refine ⟨hc, ?_⟩
  let L := (⊤ : Subgroup G).lowerCentralSeries (i+1+1)
  have he := central_step e.2
  have hf := central_step hc
  rw [map_mul] at he
  rw [map_cm] at hf
  let q := QuotientGroup.mk' L
  have hg : q v * ((q u)⁻¹)⁻¹ ∈ center (G ⧸ L) := by rw [inv_inv]; exact he
  apply (QuotientGroup.eq_one_iff (N := L) _).mp
  change QuotientGroup.mk' L _ = 1
  rw [map_mul, map_cm, map_inv, map_inv, map_cm, cm_congr hg, invBoth hf, mul_inv_cancel]

theorem z_inv_inv_deep (x y : G) : At 12 (z x⁻¹ y⁻¹ * (z x y)⁻¹) := by
  have b : Neg 0 y y⁻¹ := ⟨at_zero y, by rw [inv_mul_cancel]; exact one_mem _⟩
  have a := ((((((b.next x).next y).next y).next x).next y).next x).next y
  exact ((((a.next y).next x).next x).next x).2

theorem finite_z_inv_inv [Finite G] (h : Five G) {x y : G}
    (gen : closure ({x,y} : Set G) = ⊤) : z x⁻¹ y⁻¹ = z x y := by
  have e := z_inv_inv_deep x y
  unfold At at e
  rwa [(PC.Good.of_finite PC.step G h x y).class_bound gen, mem_bot, mul_inv_eq_one] at e

private theorem left_mul {a c : G} (h : cm a c ∈ center G) (b : G) :
    cm (a*b) c = cm a c * cm b c := by
  calc
    cm (a*b) c = b⁻¹ * cm a c * b * cm b c := by unfold cm cj; group
    _ = _ := by rw [mem_center_iff.mp h b⁻¹]; group

private theorem right_mul {a b : G} (h : cm a b ∈ center G) (c : G) :
    cm a (b*c) = cm a b * cm a c := by
  calc
    cm a (b*c) = cm a c * (c⁻¹ * cm a b * c) := by unfold cm cj; group
    _ = _ := by rw [mem_center_iff.mp h c⁻¹, mul_assoc (cm a b), inv_mul_cancel,
      mul_one, mem_center_iff.mp h]

private theorem left_pow {a b : G} (h : cm a b ∈ center G) (n : ℕ) :
    cm (a^n) b = cm a b ^ n := by
  induction n with
  | zero => simp [cm, cj]
  | succ n ih => rw [pow_succ', left_mul h, ih, pow_succ']

private theorem right_pow {a b : G} (h : cm a b ∈ center G) (n : ℕ) :
    cm a (b^n) = cm a b ^ n := by
  induction n with
  | zero => simp [cm, cj]
  | succ n ih => rw [pow_succ', right_mul h, ih, pow_succ']

/-- Commutation with the first two generators yields the full power formula over F₅. -/
theorem finite_power_pairing [Finite G] (h : Five G) {x y : G}
    (gen : closure ({x,y} : Set G) = ⊤) (i j k l : ℕ) :
    cm (z32 x y ^ i * z33 x y ^ j) (x ^ k * y ^ l) = z x y ^ (j*k + 2*i*l) := by
  obtain ⟨ax, ay, bx, by'⟩ := finite_pairing h x y
  have hz := finite_z h gen
  have axc : cm (z32 x y) x ∈ center G := ax.symm ▸ (center G).one_mem
  have ayc : cm (z32 x y) y ∈ center G := ay.symm ▸ (center G).pow_mem hz 2
  have bxc : cm (z33 x y) x ∈ center G := bx.symm ▸ hz
  have byc : cm (z33 x y) y ∈ center G := by'.symm ▸ (center G).one_mem
  have ex : cm (z32 x y ^ i * z33 x y ^ j) x = z x y ^ j := by
    have e : cm (z32 x y ^ i) x ∈ center G := by
      rw [left_pow axc]
      exact (center G).pow_mem axc i
    rw [left_mul e, left_pow axc, left_pow bxc, ax, bx, one_pow, one_mul]
  have ey : cm (z32 x y ^ i * z33 x y ^ j) y = z x y ^ (2*i) := by
    have e : cm (z32 x y ^ i) y ∈ center G := by
      rw [left_pow ayc]
      exact (center G).pow_mem ayc i
    rw [left_mul e, left_pow ayc, left_pow byc, ay, by', one_pow, mul_one, pow_mul]
  have exc : cm (z32 x y ^ i * z33 x y ^ j) x ∈ center G := by
    rw [ex]
    exact (center G).pow_mem hz j
  have eyc : cm (z32 x y ^ i * z33 x y ^ j) y ∈ center G := by
    rw [ey]
    exact (center G).pow_mem hz (2*i)
  have exk : cm (z32 x y ^ i * z33 x y ^ j) (x ^ k) ∈ center G := by
    rw [right_pow exc]
    exact (center G).pow_mem exc k
  rw [right_mul exk, right_pow exc, right_pow eyc, ex, ey, ← pow_mul, ← pow_mul, pow_add]

/-- Every error in this formula is a product of conjugates of the 42-letter word or its inverse. -/
theorem power_pairing_error (h : Five G) {x y : G}
    (gen : closure ({x,y} : Set G) = ⊤) (i j k l : ℕ) :
    cm (z32 x y ^ i * z33 x y ^ j) (x ^ k * y ^ l) * (z x y ^ (j*k + 2*i*l))⁻¹ ∈
      normalClosure ({FortyTwo.word x y} : Set G) := by
  rw [FortyTwo.ordinary h gen]
  apply mem_K_iff_normal.mpr
  intro N _ _
  let f := QuotientGroup.mk' N
  have sur := QuotientGroup.mk'_surjective N
  have qh := five_of_surjective h f sur
  have qg := generated_of_surjective gen f sur
  apply (QuotientGroup.eq_one_iff _).mp
  change f _ = 1
  simp only [map_mul, map_inv, map_pow, map_cm, map_z32, map_z33, map_z]
  rw [finite_power_pairing qh qg, mul_inv_cancel]

/-- In particular, both centrality defects of the literal HWW lift lie in this closure. -/
theorem comm_error (h : Five G) {x y : G} (gen : closure ({x,y} : Set G) = ⊤) (t : G) :
    cm (z x y) t ∈ normalClosure ({FortyTwo.word x y} : Set G) := by
  rw [FortyTwo.ordinary h gen]
  apply mem_K_iff_normal.mpr
  intro N _ _
  let f := QuotientGroup.mk' N
  have sur := QuotientGroup.mk'_surjective N
  have qh := five_of_surjective h f sur
  have qg := generated_of_surjective gen f sur
  apply (QuotientGroup.eq_one_iff _).mp
  change f _ = 1
  rw [map_cm, map_z]
  exact cm_eq_one_iff.mpr (mem_center_iff.mp (finite_z qh qg) (f t))

#print axioms chain
#print axioms map_z
#print axioms z_deep
#print axioms finite_power_pairing
#print axioms power_pairing_error
#print axioms comm_error

#print axioms finite_pairing
#print axioms z_inv_inv_deep
#print axioms finite_z_inv_inv
#print axioms finite_z
#print axioms finite_pair_of_central
end Burnside5.Burnside.Last
