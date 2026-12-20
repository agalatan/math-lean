import J1

/-!
For each offset in J₁, test the next 2p+1 letters in the periodic
repetition, for p=1,...,41. A period p would require the first p+1
letters to agree with the p+1 letters starting p positions later.
This covers every interval in either J₁ or J₁² of length exceeding 2p.
-/
namespace J1Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def noLongRun (w : Word) (p : ℕ) : Bool :=
  let v := w ++ w ++ w
  (List.range w.length).all fun i =>
    (v.drop i).take (p+1) != (v.drop (i+p)).take (p+1)
def testWord (w : Word) : Bool :=
  (List.range (w.length-1)).all fun j => noLongRun w (j+1)

theorem no_overlap : testWord target = true := by decide +kernel
#print axioms no_overlap
end J1Certificate
