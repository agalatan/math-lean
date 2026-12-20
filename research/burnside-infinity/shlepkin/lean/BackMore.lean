import Shlepkin
namespace Burnside5.Burnside.Shlepkin
private def pairs33 (l : List Bool) : List Char :=
  l.flatMap fun t ↦ if t then ['1', '0'] else ['0', '1']

private def pc33 (l : List Bool) : PC.W :=
  l.flatMap fun t ↦ if t then [2, 3] else [2]

private def left33 : List Bool :=
  "0101101010010110".toList.map (· == '1')

private def right33 : List Bool :=
  "1010010110011001".toList.map (· == '1')

private theorem collected33 :
    PC.pcMul [] (pc33 left33) = PC.pcMul [] (pc33 right33) := by
  native_decide

private theorem read33 {G : Type} [Group G] (x y : G) (g : ℕ → G)
    (hu : g 2 = x * y) (hv : g 2 * g 3 = y * x) (l : List Bool) :
    (List.map (bit x y) (pairs33 l)).prod = PC.value g (pc33 l) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [pairs33, List.flatMap_cons, List.map_append, List.prod_append,
        pc33, List.flatMap_cons, PC.vcat]
    change _ * (List.map (bit x y) (pairs33 l)).prod =
      _ * PC.value g (pc33 l)
    rw [ih]
    congr 1
    cases t
    · simpa [bit, PC.value] using hu.symm
    · simpa [bit, PC.value] using hv.symm

/-- All finite exponent-five groups satisfy the positive relation numbered 33. -/
theorem finite33 {G : Type} [Group G] [Finite G] (h : Five G) (x y : G) :
    holds x y "01100110100110011001011001101001"
      "10011001011001101001011010010110" := by
  obtain ⟨g, gx, gu, _, _, m⟩ := PC.Good.of_finite PC.step G h x (x*y)
  have gv : g 2 * g 3 = y * x := by
    have e := m 2 1 (by decide)
    rw [show PC.entry 2 1 = [3] by decide +kernel, PC.vcons,
      show PC.value g [] = 1 by rfl, mul_one, gx, gu] at e
    rw [← e, gu]
    unfold cm cj
    group
  have v := congrArg (PC.value g) collected33
  rw [PC.pcMul_ok h m, PC.pcMul_ok h m, mul_right_inj] at v
  unfold holds binary
  rw [show "01100110100110011001011001101001".toList = pairs33 left33 by rfl,
      show "10011001011001101001011010010110".toList = pairs33 right33 by rfl,
      read33 x y g gu gv, read33 x y g gu gv]
  exact v

/-- Finiteness of the free Burnside group implies entry 33. -/
theorem back33 (h : Finite Free.B) :
    holds Free.x Free.y "01100110100110011001011001101001"
      "10011001011001101001011010010110" :=
  finite33 Free.five Free.x Free.y

#print axioms back33
private def pairs25 (l : List Bool) : List Char :=
  l.flatMap fun t ↦ if t then ['1', '0'] else ['0', '1']

private def pc25 (l : List Bool) : PC.W :=
  l.flatMap fun t ↦ if t then [2, 3] else [2]

private def left25 : List Bool :=
  "0011001011011010".toList.map (· == '1')

private def right25 : List Bool :=
  "1000111000101101".toList.map (· == '1')

private theorem collected25 :
    PC.pcMul [] (pc25 left25) = PC.pcMul [] (pc25 right25) := by
  native_decide

private theorem read25 {G : Type} [Group G] (x y : G) (g : ℕ → G)
    (hu : g 2 = x * y) (hv : g 2 * g 3 = y * x) (l : List Bool) :
    (List.map (bit x y) (pairs25 l)).prod = PC.value g (pc25 l) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [pairs25, List.flatMap_cons, List.map_append, List.prod_append,
        pc25, List.flatMap_cons, PC.vcat]
    change _ * (List.map (bit x y) (pairs25 l)).prod =
      _ * PC.value g (pc25 l)
    rw [ih]
    congr 1
    cases t
    · simpa [bit, PC.value] using hu.symm
    · simpa [bit, PC.value] using hv.symm

/-- All finite exponent-five groups satisfy the positive relation numbered 25. -/
theorem finite25 {G : Type} [Group G] [Finite G] (h : Five G) (x y : G) :
    holds x y "01011010010110011010011010011001"
      "10010101101010010101100110100110" := by
  obtain ⟨g, gx, gu, _, _, m⟩ := PC.Good.of_finite PC.step G h x (x*y)
  have gv : g 2 * g 3 = y * x := by
    have e := m 2 1 (by decide)
    rw [show PC.entry 2 1 = [3] by decide +kernel, PC.vcons,
      show PC.value g [] = 1 by rfl, mul_one, gx, gu] at e
    rw [← e, gu]
    unfold cm cj
    group
  have v := congrArg (PC.value g) collected25
  rw [PC.pcMul_ok h m, PC.pcMul_ok h m, mul_right_inj] at v
  unfold holds binary
  rw [show "01011010010110011010011010011001".toList = pairs25 left25 by rfl,
      show "10010101101010010101100110100110".toList = pairs25 right25 by rfl,
      read25 x y g gu gv, read25 x y g gu gv]
  exact v

/-- Finiteness of the free Burnside group implies entry 25. -/
theorem back25 (h : Finite Free.B) :
    holds Free.x Free.y "01011010010110011010011010011001"
      "10010101101010010101100110100110" :=
  finite25 Free.five Free.x Free.y

#print axioms back25
private def pairs297 (l : List Bool) : List Char :=
  l.flatMap fun t ↦ if t then ['1', '0'] else ['0', '1']

private def pc297 (l : List Bool) : PC.W :=
  l.flatMap fun t ↦ if t then [2, 3] else [2]

private def left297 : List Bool :=
  "01100011011000110".toList.map (· == '1')

private def right297 : List Bool :=
  "10001101010110001".toList.map (· == '1')

private theorem collected297 :
    PC.pcMul [] (pc297 left297) = PC.pcMul [] (pc297 right297) := by
  native_decide

private theorem read297 {G : Type} [Group G] (x y : G) (g : ℕ → G)
    (hu : g 2 = x * y) (hv : g 2 * g 3 = y * x) (l : List Bool) :
    (List.map (bit x y) (pairs297 l)).prod = PC.value g (pc297 l) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [pairs297, List.flatMap_cons, List.map_append, List.prod_append,
        pc297, List.flatMap_cons, PC.vcat]
    change _ * (List.map (bit x y) (pairs297 l)).prod =
      _ * PC.value g (pc297 l)
    rw [ih]
    congr 1
    cases t
    · simpa [bit, PC.value] using hu.symm
    · simpa [bit, PC.value] using hv.symm

/-- All finite exponent-five groups satisfy the positive relation numbered 297. -/
theorem finite297 {G : Type} [Group G] [Finite G] (h : Five G) (x y : G) :
    holds x y "0110100101011010011010010101101001"
      "1001010110100110011001101001010110" := by
  obtain ⟨g, gx, gu, _, _, m⟩ := PC.Good.of_finite PC.step G h x (x*y)
  have gv : g 2 * g 3 = y * x := by
    have e := m 2 1 (by decide)
    rw [show PC.entry 2 1 = [3] by decide +kernel, PC.vcons,
      show PC.value g [] = 1 by rfl, mul_one, gx, gu] at e
    rw [← e, gu]
    unfold cm cj
    group
  have v := congrArg (PC.value g) collected297
  rw [PC.pcMul_ok h m, PC.pcMul_ok h m, mul_right_inj] at v
  unfold holds binary
  rw [show "0110100101011010011010010101101001".toList = pairs297 left297 by rfl,
      show "1001010110100110011001101001010110".toList = pairs297 right297 by rfl,
      read297 x y g gu gv, read297 x y g gu gv]
  exact v

/-- Finiteness of the free Burnside group implies entry 297. -/
theorem back297 (h : Finite Free.B) :
    holds Free.x Free.y "0110100101011010011010010101101001"
      "1001010110100110011001101001010110" :=
  finite297 Free.five Free.x Free.y

#print axioms back297
end Burnside5.Burnside.Shlepkin
