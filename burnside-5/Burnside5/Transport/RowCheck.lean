-- burnside-5/Burnside5/Transport/RowCheck.lean
import Burnside5.Transport.Transport

namespace Burnside5

namespace Burnside.Transport
open PC Engel
variable {G : Type} [Group G]

def actor (x y : G) := cm (seq y x 3)⁻¹ ((seq y x 2)⁻¹*x^2)
def partB (c d e : G) := cm (cm e d) c
def partC (c d e : G) := cm (cm e c) d
def partM (c e : G) := cm (cm e c) c
def rhs (c d e : G) :=
  (partM c e)^3 * (partB c d e)^3 * (partC c d e)^4 * cm (partM c e) c
def rhs4 (c d e : G) :=
  partM c e * (partB c d e)^3 * partC c d e * (cm (partM c e) c)^3

def B0 : W := [29,29,32,32]
def C0 : W := [23,23,29,29,32,32]
def D0 : W := [29,29,34,34,34,34]
def M : W := [19,19,23,23,24,25,29,30,32,32,34,34,34]
def A0 : W := [6,19,19,19,23,24,25,29,29,29,29,30,30,30,32,32,32,34,34,34,34]
def A1 : W := [6,11,16,19,19,23,23,23,24,24,24,26,26,26,26,29,29,29,29,30,31,31,32,32,33,33,33,33,34,34,34]
def R0 : W := [11,11,11,11,16,16,16,16,19,19,19,23,23,24,24,26,29,30,30,30,30,31,31,31,32,32,32,33,34,34]
def R1 : W := [11,11,11,11,15,16,16,19,19,19,19,20,20,20,21,21,21,23,23,25,25,26,26,26,27,27,27,29,29,29,30,31,31,31,31,32,32,32,33]
def W0 : W := [19,23,23,23,23,24,24,24,25,25,25,29,29,29,29,30,30,30,34,34,34]
def E4y : W := [11,11,11,15,15,16,16,16,16,19,19,19,19,20,21,23,23,24,24,25,25,25,25,26,27,29,29,29,29,30,30,31,31,31,33,34,34,34,34]
def E4w : W := [19,19,23,23,23,23,24,25,30]

def bracket (w : W) (i : ℕ) (v : W) := pcMul w [i] = i :: pcMul w v
def cube (w : W) := pcMul (pcMul w w) w
def fourth (w : W) := pcMul (cube w) w
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 32768 in
theorem chains :
    entry 2 1 = [3] ∧ entry 3 1 = [4] ∧ entry 4 1 = [6] ∧
    bracket (entry 6 4) 3 B0 ∧ bracket (entry 6 3) 4 C0 ∧
    bracket (entry 6 3) 3 M ∧ bracket M 3 D0 ∧
    pcMul (pcMul (pcMul (cube M) (cube B0)) (fourth C0)) D0 = W0 ∧
    pcMul (pcMul (pcMul M (cube B0)) C0) (cube D0) = E4w := by
  unfold bracket fourth cube
  decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 65536 in
theorem moves :
    pcMul A0 [4] = [4,6] ∧ pcMul A0 [1,1] = 1::1::A1 ∧ pcMul R0 A1 = [6] ∧
    pcMul R0 [2] = 2::R1 ∧ bracket R1 1 W0 ∧
    pcMul (entry 6 1) [2] = 2::E4y ∧ bracket E4y 1 E4w := by
  unfold bracket
  decide +kernel

end Burnside.Transport

end Burnside5
