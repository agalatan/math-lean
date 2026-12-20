import Shlepkin

/-! The finite direction for Shlepkin's catalogue entry 1846. -/

namespace Burnside5.Burnside.Shlepkin

private def pairs1846 (l : List Bool) : List Char :=
  l.flatMap fun t ↦ if t then ['1', '0'] else ['0', '1']

private def pc1846 (l : List Bool) : PC.W :=
  l.flatMap fun t ↦ if t then [2, 3] else [2]

private def left1846 : List Bool :=
  "001101011011000110".toList.map (· == '1')

private def right1846 : List Bool :=
  "110001101000110101".toList.map (· == '1')

private theorem collected1846 :
    PC.pcMul [] (pc1846 left1846) = PC.pcMul [] (pc1846 right1846) := by
  native_decide

private theorem read1846 {G : Type} [Group G] (x y : G) (g : ℕ → G)
    (hu : g 2 = x * y) (hv : g 2 * g 3 = y * x) (l : List Bool) :
    (List.map (bit x y) (pairs1846 l)).prod = PC.value g (pc1846 l) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [pairs1846, List.flatMap_cons, List.map_append, List.prod_append,
        pc1846, List.flatMap_cons, PC.vcat]
    change _ * (List.map (bit x y) (pairs1846 l)).prod =
      _ * PC.value g (pc1846 l)
    rw [ih]
    congr 1
    cases t
    · simpa [bit, PC.value] using hu.symm
    · simpa [bit, PC.value] using hv.symm

/-- All finite exponent-five groups satisfy the positive relation numbered 1846. -/
theorem finite1846 {G : Type} [Group G] [Finite G] (h : Five G) (x y : G) :
    holds x y "010110100110011010011010010101101001"
      "101001010110100110010101101001100110" := by
  obtain ⟨g, gx, gu, _, _, m⟩ := PC.Good.of_finite PC.step G h x (x*y)
  have gv : g 2 * g 3 = y * x := by
    have e := m 2 1 (by decide)
    rw [show PC.entry 2 1 = [3] by decide +kernel, PC.vcons,
      show PC.value g [] = 1 by rfl, mul_one, gx, gu] at e
    rw [← e, gu]
    unfold cm cj
    group
  have v := congrArg (PC.value g) collected1846
  rw [PC.pcMul_ok h m, PC.pcMul_ok h m, mul_right_inj] at v
  unfold holds binary
  rw [show "010110100110011010011010010101101001".toList = pairs1846 left1846 by rfl,
      show "101001010110100110010101101001100110".toList = pairs1846 right1846 by rfl,
      read1846 x y g gu gv, read1846 x y g gu gv]
  exact v

/-- Finiteness of the free Burnside group implies entry 1846. -/
theorem back1846 (h : Finite Free.B) :
    holds Free.x Free.y "010110100110011010011010010101101001"
      "101001010110100110010101101001100110" :=
  finite1846 Free.five Free.x Free.y

#print axioms back1846
end Burnside5.Burnside.Shlepkin
