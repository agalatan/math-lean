-- codex-2f29. Only the definitions of the literal HWW words are needed.
import Burnside5.Core.Base
namespace Burnside5.Burnside.Last

variable {G : Type} [Group G]

/-- The basis letter obtained along the chain 2,3,5,8,10,14,18,22. -/
def z22 (x y : G) : G := cm (cm (cm (cm (cm (cm (cm y x) y) y) x) y) x) y

def z28 (x y : G) : G := cm (z22 x y) y
def z32 (x y : G) : G := cm (cm (cm (z22 x y) x) x) x
def z33 (x y : G) : G := cm (cm (z28 x y) x) x

/-- Literal HWW generator 34, with the same spelling in every group. -/
def z (x y : G) : G := cm (z33 x y) x
end Burnside5.Burnside.Last
