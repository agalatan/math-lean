import Moves
/-! An additional 42-letter HWW collision that holds in all exponent-five groups.
The words record alternating powers of x and y, starting with x. -/
namespace Burnside5.Burnside.Moves
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
variable {G : Type*} [Group G]

def w0 : W := digits [1,1,1,1,4,1,4,4,1,4,1,1,4,3,4,4,1,2,1,1,3,4,2,1,4,2,4,4,1,3,1,1,4,4,4,4] false
def w1 : W := digits [1,1,1,1,2,1,1,1,4,1,4,4,1,4,1,1,4,3,4,4,1,2,1,1,3,4,2,1,4,2,4,4,1,3,1,2] false
def w2 : W := digits [1,1,1,1,1,3,4,2,3,2,2,2,1,3,3,3,4,4,1,1,4,2,3,2,1,3,2,3,4,2,1,2,1,3,4,3,4,3] false
def w3 : W := digits [1,1,1,1,1,2,4,3,1,2,2,2,2,2,1,3,1,3,1,2,4,2,4,3,1,4,1,2,4,1,4,3,2,2,3,3,1,1,1,3] false
def w4 : W := digits [1,1,1,1,1,3,4,2,1,3,4,2,2,2,1,2,2,2,1,2,2,1,1,1,4,2,3,2,1,3,2,3,4,2,1,2,1,3,4,3,4,3] false
def w5 : W := digits [1,1,1,1,1,2,3,2,2,3,3,3,4,3,4,2,2,2,1,2,1,3,4,4,1,1,1,2,3,2,3,2,1,3,4,2,1,3,4,2] false
def w6 : W := digits [1,1,1,1,2,1,3,4,2,4,4,2,4,1,4,1,1,4,4,1,1,4,1,4,2,4,4,2,4,3,1,1,4,4,4,4,3,4] false
def w7 : W := digits [1,1,1,1,4,1,2,4,4,4,1,4,3,1,2,4,3,4,3,1,2,1,3,4,2,3,2,1,3,4,2,3,2,1,3,4,2,4] false
def w8 : W := digits [1,1,1,1,1,3,4,2,1,3,2,3,4,2,1,3,3,3,4,3,4,2,1,3,4,1,4,4,4,2,1,4] false
def w9 : W := digits [1,1,1,1,2,1,4,4,1,1,2,1,3,1,4,4,1,1,4,1,4,2,4,4,1,1,4,3,4,4] false
def w10 : W := digits [1,1,1,1,1,2,4,3,1,4,1,2,1,2,4,3,1,2,2,2,3,2,4,3,1,2,4,3,1,3] false
def w11 : W := digits [1,1,1,1,2,1,4,4,3,4,2,4,1,1,4,4,1,1,4,4,1,3,1,2,1,1,4,4] false
def w12 : W := digits [1,1,1,1,1,3,4,2,1,3,1,3,2,3,4,2,3,2,3,2,4,3,1,2,4,3] false
def w13 : W := digits [1,1,1,1,1,1,1,2,4,1,4,3,1,2,1,2,1,2,1,3,4,2] false
def w14 : W := digits [1,1,1,1,1,1,1,3,4,2,4,2,4,2,4,3] false
def w15 : W := digits [1,1,1,1,1,1,1,1,1,1] false
private theorem law16 (_h : Five G) : law G [] := nil_law G
private theorem law15 (h : Five G) : law G w15 := by
  apply undo_power h _ 0 2
  apply unred h 0
  have e := normalized h (law16 h) [(false,1)] [(true,1)] false 0
  exact (show _ from e)

private theorem law14 (h : Five G) : law G w14 := by
  apply undo_power h _ 0 2
  apply unred h 1
  have e := normalized h (law15 h) [(false,4)] [(true,2)] false 0
  exact (show _ from e)

private theorem law13 (h : Five G) : law G w13 := by
  apply undo_power h _ 0 2
  apply unred h 1
  have e := normalized h (law14 h) [(false,4)] [(true,1)] false 2
  exact (show _ from e)

private theorem law12 (h : Five G) : law G w12 := by
  apply pull h _ [(false,1),(true,2)] [(true,1)] [(false,1),(true,3)] [(true,1)] (by decide +kernel) (by decide +kernel)
  apply unred h 0
  have e := normalized h (law13 h) [(true,2)] [(false,2)] true 4
  exact (show _ from e)

private theorem law11 (h : Five G) : law G w11 := by
  apply undo_power h _ 11 4
  apply unred h 1
  have e := normalized h (law12 h) [(false,1)] [(true,2)] false 19
  exact (show _ from e)

private theorem law10 (h : Five G) : law G w10 := by
  apply undo_power h _ 0 2
  apply unred h 1
  have e := normalized h (law11 h) [(true,3)] [(false,4)] true 16
  exact (show _ from e)

private theorem law9 (h : Five G) : law G w9 := by
  apply undo_power h _ 0 2
  apply unred h 1
  have e := normalized h (law10 h) [(false,1)] [(true,2)] true 29
  exact (show _ from e)

private theorem law8 (h : Five G) : law G w8 := by
  apply undo_power h _ 0 2
  apply unred h 1
  have e := normalized h (law9 h) [(true,3)] [(false,1)] true 24
  exact (show _ from e)

private theorem law7 (h : Five G) : law G w7 := by
  apply undo_power h _ 20 6
  apply unred h 1
  have e := normalized h (law8 h) [(true,4)] [(false,4)] true 16
  exact (show _ from e)

private theorem law6 (h : Five G) : law G w6 := by
  apply pull h _ [(false,1)] [(true,1),(false,1)] [(false,1)] [(true,1),(false,4)] (by decide +kernel) (by decide +kernel)
  apply unred h 0
  have e := normalized h (law7 h) [(false,2)] [(true,4)] true 31
  exact (show _ from e)

private theorem law5 (h : Five G) : law G w5 := by
  apply undo_power h _ 31 4
  apply unred h 1
  have e := normalized h (law6 h) [(false,1)] [(true,2)] true 16
  exact (show _ from e)

private theorem law4 (h : Five G) : law G w4 := by
  apply pull h _ [(true,3),(false,4)] [(true,1)] [(false,4),(true,3)] [(true,1)] (by decide +kernel) (by decide +kernel)
  apply unred h 0
  have e := normalized h (law5 h) [(true,3)] [(false,2)] false 26
  exact (show _ from e)

private theorem law3 (h : Five G) : law G w3 := by
  apply undo_power h _ 35 4
  apply unred h 1
  have e := normalized h (law4 h) [(true,3)] [(false,3)] true 21
  exact (show _ from e)

private theorem law2 (h : Five G) : law G w2 := by
  apply undo_power h _ 9 2
  apply unred h 1
  have e := normalized h (law3 h) [(true,2)] [(false,2)] true 35
  exact (show _ from e)

private theorem law1 (h : Five G) : law G w1 := by
  apply undo_power h _ 3 2
  apply unred h 1
  have e := normalized h (law2 h) [(true,1)] [(false,2)] true 33
  exact (show _ from e)

private theorem law0 (h : Five G) : law G w0 := by
  apply undo_power h _ 7 2
  apply unred h 1
  have e := normalized h (law1 h) [(false,1)] [(true,4)] true 32
  exact (show _ from e)

theorem extra42 (h : Five G) (x y : G) : val x y w0 = 1 := law0 h x y
#print axioms extra42
end Burnside5.Burnside.Moves
