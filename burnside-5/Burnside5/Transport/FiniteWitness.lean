-- burnside-5/Burnside5/Transport/FiniteWitness.lean
import Init

namespace Burnside5

/- Standalone check with Lean 4.36.0, using only kernel reduction.
   The four constants have one 15-bit block per q, least significant
   block first. A block stores the new q (7 bits), slope (4 bits)
   and intercept (4 bits) of a map on Fin 11. No external files,
   information about the construction, or primality test are needed. -/
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace FiniteWitness
inductive Letter where | x | y | X | Y deriving DecidableEq
open Letter
abbrev Word := List Letter
def dtab : Letter → Nat
 | x => 0xdf01c6038807080e0038203140e200c30484028c05380a6014a029004280890110021c04301e401d0099c07300e5018c032806480c8558f0aa005600ab015408a4045018e031a023004580e901da03b007580ea0496073c067024d039802b405880b0855e02b804780930124024404800ee01e403c407800ef01a00350069c2d203a2b2c805b42b5016802cc04a0098012e025804aa2f304ee03d807a80f401aa036412c00d701ac08dc05d80ba0172b2e010c809d0338026c04d00f804f803ec07d00f901b4b37a16e80dc01b602f012000bf017c02f404f00a20142028004f80800108020c0410081
 | y => 0xe801ce0398072826401f803ec07d00f901f003dc13b00f501e807cc07900f104e003bc07700ed03d807ac07500e9039e093806680cc5597538c07100e103c1477c06f01dd01b8036c0ed2cd901b0b35c12b00d501a8034e16900d101a002d805a8234016602c80e500c90390031c06300c50388030c06100c1048008fc05f00bd017802ec05d00b9017002dc04e809c5936026804c80b101610abc05700ad01590aac05500a90150029d65300a50148b28c05100a10140027e14f00840106020804080800130025c04b00950128024c04900910120023c047008d0118022c04500890110021c0430085
 | X => 0x197012c025404a0098035602a805480a8895802fc05f00bd0178030006980d201a2034006a00e703cc0394072026801f603e807c80f801f90a496488090011e024c05301a50148028c05380ba0172b2e011b80bb049c03340e6024b039e038807080e0a9be038c07b027501e807cc13b818d0118022c045008e0142028004fc29e034402d565a00b301650ad806480c8598e031806500dd01b8036c0ed2cde01e203c007780ee01e402200438086010a022404e021b013402640ce80b0015e02b805680b10188030c06100c1018a096012b80d601aa036407600eb01d403a40768083010402040400084
 | Y => 0xf701ec03d407a00f301e407c407800ef04dc03b407601eb01d403a4074026704cc039407200fc01f603e807c81f855bc037406e025b44b4036412c00d701ac095616a00d385a4074406800cf019cb33406600cb04c6078807080e0a9be0914062024301840304060023f017c02f405e01bb037402e405c00b7016c02d405a00b30164032806481c8018e031805600ab595402a405400a7594c029405200a301450a84050009f853c027404e009b0134b26405880b0855e02b8056809301240244048008f011c0234046008b011402240440087010c02140420083010402040400098012e025804a8094
structure Transport where
 q : Nat
 a : Nat
 b : Nat
def step (l : Letter) (q : Nat) : Transport :=
 let n := (dtab l) >>> (15*q)
 ⟨n % 128 % 125, n / 128 % 16, n / 2048 % 16⟩
def product (u v : Transport) : Transport :=
 ⟨v.q, (u.a*v.a)%11, (u.b*v.a+v.b)%11⟩
def trace : Word → Nat → Transport
 | [], q => ⟨q,1,0⟩
 | l :: w,q =>
   let u := step l q
   product u (trace w u.q)
def check (w : Word) (q : Nat) : Bool :=
 let v := trace w q
 v.q == q && v.a == 1 && v.b == 0
def fifth (w : Word) : Word := w ++ w ++ w ++ w ++ w
def silent : List Word := [
  [X],
  [Y],
  [X,y],
  [X,Y],
  [X,X,y],
  [X,X,Y],
  [X,y,y],
  [X,Y,Y],
  [X,X,y,y],
  [X,X,Y,Y],
  [X,Y,x,y],
  [X,Y,x,Y],
  [X,Y,X,y],
  [X,X,y,x,y],
  [X,X,y,X,y],
  [X,X,Y,X,Y],
  [X,Y,x,y,y],
  [X,Y,x,Y,Y],
  [X,Y,X,y,y],
  [X,Y,Y,x,y],
  [X,X,Y,x,x,y]]
def prims : List Word := [
  [x],
  [y],
  [x,y],
  [x,Y],
  [x,x,y],
  [x,y,y],
  [x,x,Y],
  [x,Y,Y],
  [x,x,y,x,y],
  [x,Y,x,Y,Y],
  [x,x,x,y,x,x,y],
  [x,Y,Y,x,Y,Y,Y]]
def target : Word := [Y,x,y,X,Y,X,y,x,Y,x,y,x,Y,X,y,X,Y,x,y,x,Y,X,y,x,Y,x,y,X,Y,X,y,y,x,Y,Y,x,y,x,Y,X,y,X,Y,x,y,X,Y,X,y,x,Y,x,y,X,Y,X,y,X,Y,x,y,x,Y,X,y,X,X,y,x,x,Y,x,y,x,x,Y,x,x,y,x,Y,x,y,x,Y,X,X,y,x,Y,x,x,y,x,Y,X,X,y,x,Y]
def rows (w : Word) := (List.range 125).all (check w)
def back : Letter → Letter
 | x => X | X => x | y => Y | Y => y
def pairs : List Word := [[x,X],[y,Y],[X,x],[Y,y]]
def xp : List Word := [[x],[x,x],[X,X],[X]]
def yp : List Word := [[y],[y,y],[Y,Y],[Y]]
/-- Nonzero syllables mod 5. The third and fourth clauses overlap
    precisely on squares, which are kept only once. -/
def patterns : List Word := xp.flatMap fun u => yp.flatMap fun v =>
  [u ++ v, u ++ v ++ u.map back ++ v.map back] ++
  xp.map (fun t => u ++ v ++ t ++ v) ++
  (yp.filter (fun t => t != v)).map (fun t => u ++ v ++ u ++ t)
private theorem expandPatterns : patterns = [
  [x,y],
  [x,y,X,Y],
  [x,y,x,y],
  [x,y,x,x,y],
  [x,y,X,X,y],
  [x,y,X,y],
  [x,y,x,y,y],
  [x,y,x,Y,Y],
  [x,y,x,Y],
  [x,y,y],
  [x,y,y,X,Y,Y],
  [x,y,y,x,y,y],
  [x,y,y,x,x,y,y],
  [x,y,y,X,X,y,y],
  [x,y,y,X,y,y],
  [x,y,y,x,y],
  [x,y,y,x,Y,Y],
  [x,y,y,x,Y],
  [x,Y,Y],
  [x,Y,Y,X,y,y],
  [x,Y,Y,x,Y,Y],
  [x,Y,Y,x,x,Y,Y],
  [x,Y,Y,X,X,Y,Y],
  [x,Y,Y,X,Y,Y],
  [x,Y,Y,x,y],
  [x,Y,Y,x,y,y],
  [x,Y,Y,x,Y],
  [x,Y],
  [x,Y,X,y],
  [x,Y,x,Y],
  [x,Y,x,x,Y],
  [x,Y,X,X,Y],
  [x,Y,X,Y],
  [x,Y,x,y],
  [x,Y,x,y,y],
  [x,Y,x,Y,Y],
  [x,x,y],
  [x,x,y,X,X,Y],
  [x,x,y,x,y],
  [x,x,y,x,x,y],
  [x,x,y,X,X,y],
  [x,x,y,X,y],
  [x,x,y,x,x,y,y],
  [x,x,y,x,x,Y,Y],
  [x,x,y,x,x,Y],
  [x,x,y,y],
  [x,x,y,y,X,X,Y,Y],
  [x,x,y,y,x,y,y],
  [x,x,y,y,x,x,y,y],
  [x,x,y,y,X,X,y,y],
  [x,x,y,y,X,y,y],
  [x,x,y,y,x,x,y],
  [x,x,y,y,x,x,Y,Y],
  [x,x,y,y,x,x,Y],
  [x,x,Y,Y],
  [x,x,Y,Y,X,X,y,y],
  [x,x,Y,Y,x,Y,Y],
  [x,x,Y,Y,x,x,Y,Y],
  [x,x,Y,Y,X,X,Y,Y],
  [x,x,Y,Y,X,Y,Y],
  [x,x,Y,Y,x,x,y],
  [x,x,Y,Y,x,x,y,y],
  [x,x,Y,Y,x,x,Y],
  [x,x,Y],
  [x,x,Y,X,X,y],
  [x,x,Y,x,Y],
  [x,x,Y,x,x,Y],
  [x,x,Y,X,X,Y],
  [x,x,Y,X,Y],
  [x,x,Y,x,x,y],
  [x,x,Y,x,x,y,y],
  [x,x,Y,x,x,Y,Y],
  [X,X,y],
  [X,X,y,x,x,Y],
  [X,X,y,x,y],
  [X,X,y,x,x,y],
  [X,X,y,X,X,y],
  [X,X,y,X,y],
  [X,X,y,X,X,y,y],
  [X,X,y,X,X,Y,Y],
  [X,X,y,X,X,Y],
  [X,X,y,y],
  [X,X,y,y,x,x,Y,Y],
  [X,X,y,y,x,y,y],
  [X,X,y,y,x,x,y,y],
  [X,X,y,y,X,X,y,y],
  [X,X,y,y,X,y,y],
  [X,X,y,y,X,X,y],
  [X,X,y,y,X,X,Y,Y],
  [X,X,y,y,X,X,Y],
  [X,X,Y,Y],
  [X,X,Y,Y,x,x,y,y],
  [X,X,Y,Y,x,Y,Y],
  [X,X,Y,Y,x,x,Y,Y],
  [X,X,Y,Y,X,X,Y,Y],
  [X,X,Y,Y,X,Y,Y],
  [X,X,Y,Y,X,X,y],
  [X,X,Y,Y,X,X,y,y],
  [X,X,Y,Y,X,X,Y],
  [X,X,Y],
  [X,X,Y,x,x,y],
  [X,X,Y,x,Y],
  [X,X,Y,x,x,Y],
  [X,X,Y,X,X,Y],
  [X,X,Y,X,Y],
  [X,X,Y,X,X,y],
  [X,X,Y,X,X,y,y],
  [X,X,Y,X,X,Y,Y],
  [X,y],
  [X,y,x,Y],
  [X,y,x,y],
  [X,y,x,x,y],
  [X,y,X,X,y],
  [X,y,X,y],
  [X,y,X,y,y],
  [X,y,X,Y,Y],
  [X,y,X,Y],
  [X,y,y],
  [X,y,y,x,Y,Y],
  [X,y,y,x,y,y],
  [X,y,y,x,x,y,y],
  [X,y,y,X,X,y,y],
  [X,y,y,X,y,y],
  [X,y,y,X,y],
  [X,y,y,X,Y,Y],
  [X,y,y,X,Y],
  [X,Y,Y],
  [X,Y,Y,x,y,y],
  [X,Y,Y,x,Y,Y],
  [X,Y,Y,x,x,Y,Y],
  [X,Y,Y,X,X,Y,Y],
  [X,Y,Y,X,Y,Y],
  [X,Y,Y,X,y],
  [X,Y,Y,X,y,y],
  [X,Y,Y,X,Y],
  [X,Y],
  [X,Y,x,y],
  [X,Y,x,Y],
  [X,Y,x,x,Y],
  [X,Y,X,X,Y],
  [X,Y,X,Y],
  [X,Y,X,y],
  [X,Y,X,y,y],
  [X,Y,X,Y,Y]] := by decide +kernel
def generators := silent ++ prims ++ patterns
def laws := pairs ++ generators.map fifth
private theorem okInv : pairs.all rows = true := by decide +kernel
private theorem ok0 : rows (fifth [X]) = true := by decide +kernel
private theorem ok1 : rows (fifth [Y]) = true := by decide +kernel
private theorem ok2 : rows (fifth [X,y]) = true := by decide +kernel
private theorem ok3 : rows (fifth [X,Y]) = true := by decide +kernel
private theorem ok4 : rows (fifth [X,X,y]) = true := by decide +kernel
private theorem ok5 : rows (fifth [X,X,Y]) = true := by decide +kernel
private theorem ok6 : rows (fifth [X,y,y]) = true := by decide +kernel
private theorem ok7 : rows (fifth [X,Y,Y]) = true := by decide +kernel
private theorem ok8 : rows (fifth [X,X,y,y]) = true := by decide +kernel
private theorem ok9 : rows (fifth [X,X,Y,Y]) = true := by decide +kernel
private theorem ok10 : rows (fifth [X,Y,x,y]) = true := by decide +kernel
private theorem ok11 : rows (fifth [X,Y,x,Y]) = true := by decide +kernel
private theorem ok12 : rows (fifth [X,Y,X,y]) = true := by decide +kernel
private theorem ok13 : rows (fifth [X,X,y,x,y]) = true := by decide +kernel
private theorem ok14 : rows (fifth [X,X,y,X,y]) = true := by decide +kernel
private theorem ok15 : rows (fifth [X,X,Y,X,Y]) = true := by decide +kernel
private theorem ok16 : rows (fifth [X,Y,x,y,y]) = true := by decide +kernel
private theorem ok17 : rows (fifth [X,Y,x,Y,Y]) = true := by decide +kernel
private theorem ok18 : rows (fifth [X,Y,X,y,y]) = true := by decide +kernel
private theorem ok19 : rows (fifth [X,Y,Y,x,y]) = true := by decide +kernel
private theorem ok20 : rows (fifth [X,X,Y,x,x,y]) = true := by decide +kernel
private theorem ok21 : rows (fifth [x]) = true := by decide +kernel
private theorem ok22 : rows (fifth [y]) = true := by decide +kernel
private theorem ok23 : rows (fifth [x,y]) = true := by decide +kernel
private theorem ok24 : rows (fifth [x,Y]) = true := by decide +kernel
private theorem ok25 : rows (fifth [x,x,y]) = true := by decide +kernel
private theorem ok26 : rows (fifth [x,y,y]) = true := by decide +kernel
private theorem ok27 : rows (fifth [x,x,Y]) = true := by decide +kernel
private theorem ok28 : rows (fifth [x,Y,Y]) = true := by decide +kernel
private theorem ok29 : rows (fifth [x,x,y,x,y]) = true := by decide +kernel
private theorem ok30 : rows (fifth [x,Y,x,Y,Y]) = true := by decide +kernel
private theorem ok31 : rows (fifth [x,x,x,y,x,x,y]) = true := by decide +kernel
private theorem ok32 : rows (fifth [x,Y,Y,x,Y,Y,Y]) = true := by decide +kernel
private theorem ok33 : rows (fifth [x,y,X,Y]) = true := by decide +kernel
private theorem ok34 : rows (fifth [x,y,x,y]) = true := by decide +kernel
private theorem ok35 : rows (fifth [x,y,x,x,y]) = true := by decide +kernel
private theorem ok36 : rows (fifth [x,y,X,X,y]) = true := by decide +kernel
private theorem ok37 : rows (fifth [x,y,X,y]) = true := by decide +kernel
private theorem ok38 : rows (fifth [x,y,x,y,y]) = true := by decide +kernel
private theorem ok39 : rows (fifth [x,y,x,Y,Y]) = true := by decide +kernel
private theorem ok40 : rows (fifth [x,y,x,Y]) = true := by decide +kernel
private theorem ok41 : rows (fifth [x,y,y,X,Y,Y]) = true := by decide +kernel
private theorem ok42 : rows (fifth [x,y,y,x,y,y]) = true := by decide +kernel
private theorem ok43 : rows (fifth [x,y,y,x,x,y,y]) = true := by decide +kernel
private theorem ok44 : rows (fifth [x,y,y,X,X,y,y]) = true := by decide +kernel
private theorem ok45 : rows (fifth [x,y,y,X,y,y]) = true := by decide +kernel
private theorem ok46 : rows (fifth [x,y,y,x,y]) = true := by decide +kernel
private theorem ok47 : rows (fifth [x,y,y,x,Y,Y]) = true := by decide +kernel
private theorem ok48 : rows (fifth [x,y,y,x,Y]) = true := by decide +kernel
private theorem ok49 : rows (fifth [x,Y,Y,X,y,y]) = true := by decide +kernel
private theorem ok50 : rows (fifth [x,Y,Y,x,Y,Y]) = true := by decide +kernel
private theorem ok51 : rows (fifth [x,Y,Y,x,x,Y,Y]) = true := by decide +kernel
private theorem ok52 : rows (fifth [x,Y,Y,X,X,Y,Y]) = true := by decide +kernel
private theorem ok53 : rows (fifth [x,Y,Y,X,Y,Y]) = true := by decide +kernel
private theorem ok54 : rows (fifth [x,Y,Y,x,y]) = true := by decide +kernel
private theorem ok55 : rows (fifth [x,Y,Y,x,y,y]) = true := by decide +kernel
private theorem ok56 : rows (fifth [x,Y,Y,x,Y]) = true := by decide +kernel
private theorem ok57 : rows (fifth [x,Y,X,y]) = true := by decide +kernel
private theorem ok58 : rows (fifth [x,Y,x,Y]) = true := by decide +kernel
private theorem ok59 : rows (fifth [x,Y,x,x,Y]) = true := by decide +kernel
private theorem ok60 : rows (fifth [x,Y,X,X,Y]) = true := by decide +kernel
private theorem ok61 : rows (fifth [x,Y,X,Y]) = true := by decide +kernel
private theorem ok62 : rows (fifth [x,Y,x,y]) = true := by decide +kernel
private theorem ok63 : rows (fifth [x,Y,x,y,y]) = true := by decide +kernel
private theorem ok64 : rows (fifth [x,x,y,X,X,Y]) = true := by decide +kernel
private theorem ok65 : rows (fifth [x,x,y,x,x,y]) = true := by decide +kernel
private theorem ok66 : rows (fifth [x,x,y,X,X,y]) = true := by decide +kernel
private theorem ok67 : rows (fifth [x,x,y,X,y]) = true := by decide +kernel
private theorem ok68 : rows (fifth [x,x,y,x,x,y,y]) = true := by decide +kernel
private theorem ok69 : rows (fifth [x,x,y,x,x,Y,Y]) = true := by decide +kernel
private theorem ok70 : rows (fifth [x,x,y,x,x,Y]) = true := by decide +kernel
private theorem ok71 : rows (fifth [x,x,y,y]) = true := by decide +kernel
private theorem ok72 : rows (fifth [x,x,y,y,X,X,Y,Y]) = true := by decide +kernel
private theorem ok73 : rows (fifth [x,x,y,y,x,y,y]) = true := by decide +kernel
private theorem ok74 : rows (fifth [x,x,y,y,x,x,y,y]) = true := by decide +kernel
private theorem ok75 : rows (fifth [x,x,y,y,X,X,y,y]) = true := by decide +kernel
private theorem ok76 : rows (fifth [x,x,y,y,X,y,y]) = true := by decide +kernel
private theorem ok77 : rows (fifth [x,x,y,y,x,x,y]) = true := by decide +kernel
private theorem ok78 : rows (fifth [x,x,y,y,x,x,Y,Y]) = true := by decide +kernel
private theorem ok79 : rows (fifth [x,x,y,y,x,x,Y]) = true := by decide +kernel
private theorem ok80 : rows (fifth [x,x,Y,Y]) = true := by decide +kernel
private theorem ok81 : rows (fifth [x,x,Y,Y,X,X,y,y]) = true := by decide +kernel
private theorem ok82 : rows (fifth [x,x,Y,Y,x,Y,Y]) = true := by decide +kernel
private theorem ok83 : rows (fifth [x,x,Y,Y,x,x,Y,Y]) = true := by decide +kernel
private theorem ok84 : rows (fifth [x,x,Y,Y,X,X,Y,Y]) = true := by decide +kernel
private theorem ok85 : rows (fifth [x,x,Y,Y,X,Y,Y]) = true := by decide +kernel
private theorem ok86 : rows (fifth [x,x,Y,Y,x,x,y]) = true := by decide +kernel
private theorem ok87 : rows (fifth [x,x,Y,Y,x,x,y,y]) = true := by decide +kernel
private theorem ok88 : rows (fifth [x,x,Y,Y,x,x,Y]) = true := by decide +kernel
private theorem ok89 : rows (fifth [x,x,Y,X,X,y]) = true := by decide +kernel
private theorem ok90 : rows (fifth [x,x,Y,x,Y]) = true := by decide +kernel
private theorem ok91 : rows (fifth [x,x,Y,x,x,Y]) = true := by decide +kernel
private theorem ok92 : rows (fifth [x,x,Y,X,X,Y]) = true := by decide +kernel
private theorem ok93 : rows (fifth [x,x,Y,X,Y]) = true := by decide +kernel
private theorem ok94 : rows (fifth [x,x,Y,x,x,y]) = true := by decide +kernel
private theorem ok95 : rows (fifth [x,x,Y,x,x,y,y]) = true := by decide +kernel
private theorem ok96 : rows (fifth [x,x,Y,x,x,Y,Y]) = true := by decide +kernel
private theorem ok97 : rows (fifth [X,X,y,x,x,Y]) = true := by decide +kernel
private theorem ok98 : rows (fifth [X,X,y,x,x,y]) = true := by decide +kernel
private theorem ok99 : rows (fifth [X,X,y,X,X,y]) = true := by decide +kernel
private theorem ok100 : rows (fifth [X,X,y,X,X,y,y]) = true := by decide +kernel
private theorem ok101 : rows (fifth [X,X,y,X,X,Y,Y]) = true := by decide +kernel
private theorem ok102 : rows (fifth [X,X,y,X,X,Y]) = true := by decide +kernel
private theorem ok103 : rows (fifth [X,X,y,y,x,x,Y,Y]) = true := by decide +kernel
private theorem ok104 : rows (fifth [X,X,y,y,x,y,y]) = true := by decide +kernel
private theorem ok105 : rows (fifth [X,X,y,y,x,x,y,y]) = true := by decide +kernel
private theorem ok106 : rows (fifth [X,X,y,y,X,X,y,y]) = true := by decide +kernel
private theorem ok107 : rows (fifth [X,X,y,y,X,y,y]) = true := by decide +kernel
private theorem ok108 : rows (fifth [X,X,y,y,X,X,y]) = true := by decide +kernel
private theorem ok109 : rows (fifth [X,X,y,y,X,X,Y,Y]) = true := by decide +kernel
private theorem ok110 : rows (fifth [X,X,y,y,X,X,Y]) = true := by decide +kernel
private theorem ok111 : rows (fifth [X,X,Y,Y,x,x,y,y]) = true := by decide +kernel
private theorem ok112 : rows (fifth [X,X,Y,Y,x,Y,Y]) = true := by decide +kernel
private theorem ok113 : rows (fifth [X,X,Y,Y,x,x,Y,Y]) = true := by decide +kernel
private theorem ok114 : rows (fifth [X,X,Y,Y,X,X,Y,Y]) = true := by decide +kernel
private theorem ok115 : rows (fifth [X,X,Y,Y,X,Y,Y]) = true := by decide +kernel
private theorem ok116 : rows (fifth [X,X,Y,Y,X,X,y]) = true := by decide +kernel
private theorem ok117 : rows (fifth [X,X,Y,Y,X,X,y,y]) = true := by decide +kernel
private theorem ok118 : rows (fifth [X,X,Y,Y,X,X,Y]) = true := by decide +kernel
private theorem ok119 : rows (fifth [X,X,Y,x,Y]) = true := by decide +kernel
private theorem ok120 : rows (fifth [X,X,Y,x,x,Y]) = true := by decide +kernel
private theorem ok121 : rows (fifth [X,X,Y,X,X,Y]) = true := by decide +kernel
private theorem ok122 : rows (fifth [X,X,Y,X,X,y]) = true := by decide +kernel
private theorem ok123 : rows (fifth [X,X,Y,X,X,y,y]) = true := by decide +kernel
private theorem ok124 : rows (fifth [X,X,Y,X,X,Y,Y]) = true := by decide +kernel
private theorem ok125 : rows (fifth [X,y,x,Y]) = true := by decide +kernel
private theorem ok126 : rows (fifth [X,y,x,y]) = true := by decide +kernel
private theorem ok127 : rows (fifth [X,y,x,x,y]) = true := by decide +kernel
private theorem ok128 : rows (fifth [X,y,X,X,y]) = true := by decide +kernel
private theorem ok129 : rows (fifth [X,y,X,y]) = true := by decide +kernel
private theorem ok130 : rows (fifth [X,y,X,y,y]) = true := by decide +kernel
private theorem ok131 : rows (fifth [X,y,X,Y,Y]) = true := by decide +kernel
private theorem ok132 : rows (fifth [X,y,X,Y]) = true := by decide +kernel
private theorem ok133 : rows (fifth [X,y,y,x,Y,Y]) = true := by decide +kernel
private theorem ok134 : rows (fifth [X,y,y,x,y,y]) = true := by decide +kernel
private theorem ok135 : rows (fifth [X,y,y,x,x,y,y]) = true := by decide +kernel
private theorem ok136 : rows (fifth [X,y,y,X,X,y,y]) = true := by decide +kernel
private theorem ok137 : rows (fifth [X,y,y,X,y,y]) = true := by decide +kernel
private theorem ok138 : rows (fifth [X,y,y,X,y]) = true := by decide +kernel
private theorem ok139 : rows (fifth [X,y,y,X,Y,Y]) = true := by decide +kernel
private theorem ok140 : rows (fifth [X,y,y,X,Y]) = true := by decide +kernel
private theorem ok141 : rows (fifth [X,Y,Y,x,y,y]) = true := by decide +kernel
private theorem ok142 : rows (fifth [X,Y,Y,x,Y,Y]) = true := by decide +kernel
private theorem ok143 : rows (fifth [X,Y,Y,x,x,Y,Y]) = true := by decide +kernel
private theorem ok144 : rows (fifth [X,Y,Y,X,X,Y,Y]) = true := by decide +kernel
private theorem ok145 : rows (fifth [X,Y,Y,X,Y,Y]) = true := by decide +kernel
private theorem ok146 : rows (fifth [X,Y,Y,X,y]) = true := by decide +kernel
private theorem ok147 : rows (fifth [X,Y,Y,X,y,y]) = true := by decide +kernel
private theorem ok148 : rows (fifth [X,Y,Y,X,Y]) = true := by decide +kernel
private theorem ok149 : rows (fifth [X,Y,x,x,Y]) = true := by decide +kernel
private theorem ok150 : rows (fifth [X,Y,X,X,Y]) = true := by decide +kernel
private theorem ok151 : rows (fifth [X,Y,X,Y]) = true := by decide +kernel
private theorem ok152 : rows (fifth [X,Y,X,Y,Y]) = true := by decide +kernel
theorem lawsOK : laws.all rows = true := by
   simp only [laws, List.all_append, okInv, Bool.true_and, generators, List.map_append,
     silent, prims, expandPatterns, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
     ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19, ok20, ok21, ok22, ok23, ok24, ok25, ok26, ok27, ok28, ok29, ok30, ok31, ok32, ok33, ok34, ok35, ok36, ok37, ok38, ok39, ok40, ok41, ok42, ok43, ok44, ok45, ok46, ok47, ok48, ok49, ok50, ok51, ok52, ok53, ok54, ok55, ok56, ok57, ok58, ok59, ok60, ok61, ok62, ok63, ok64, ok65, ok66, ok67, ok68, ok69, ok70, ok71, ok72, ok73, ok74, ok75, ok76, ok77, ok78, ok79, ok80, ok81, ok82, ok83, ok84, ok85, ok86, ok87, ok88, ok89, ok90, ok91, ok92, ok93, ok94, ok95, ok96, ok97, ok98, ok99, ok100, ok101, ok102, ok103, ok104, ok105, ok106, ok107, ok108, ok109, ok110, ok111, ok112, ok113, ok114, ok115, ok116, ok117, ok118, ok119, ok120, ok121, ok122, ok123, ok124, ok125, ok126, ok127, ok128, ok129, ok130, ok131, ok132, ok133, ok134, ok135, ok136, ok137, ok138, ok139, ok140, ok141, ok142, ok143, ok144, ok145, ok146, ok147, ok148, ok149, ok150, ok151, ok152]

abbrev Point := Fin 125 × Fin 11
def act (u : Transport) (z : Fin 11) : Point :=
  (⟨u.q % 125, Nat.mod_lt _ (by decide)⟩,
   ⟨(z.val*u.a + u.b) % 11, Nat.mod_lt _ (by decide)⟩)
def tick (p : Point) (l : Letter) := act (step l p.1.val) p.2
def run (w : Word) (p : Point) := w.foldl tick p
theorem actId (p : Point) : act ⟨p.1.val,1,0⟩ p.2 = p := by
   apply Prod.ext
   · apply Fin.ext
     exact Nat.mod_eq_of_lt p.1.isLt
   · apply Fin.ext
     simp [act,Nat.mod_eq_of_lt p.2.isLt]
theorem actProduct (u v : Transport) (z : Fin 11) :
    act (product u v) z = act v (act u z).2 := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    simp only [act,product]
    rw [Nat.add_mod (z.val * _), Nat.mul_mod_mod, Nat.mod_mod,
      Nat.add_mod (_ % 11 * _), Nat.mod_mul_mod]
    simp only [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]
theorem runTrace (w : Word) (p : Point) :
    run w p = act (trace w p.1.val) p.2 := by
  induction w generalizing p with
  | nil => exact (actId p).symm
  | cons l w ih =>
    change run w (tick p l) = _
    rw [ih,trace]
    simp only [actProduct]
    simp only [tick, step, act, Nat.mod_mod]
theorem lawActs (w : Word) (hw : w ∈ laws) (p : Point) : run w p = p := by
  have hr := List.all_eq_true.mp lawsOK w hw
  have h := List.all_eq_true.mp hr p.1.val (List.mem_range.mpr p.1.isLt)
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  have ht : trace w p.1.val = ⟨p.1.val,1,0⟩ := by
    generalize trace w p.1.val = u at *
    cases u
    rw [← h.1.1, ← h.1.2, ← h.2]
  rw [runTrace,ht,actId]

/-- Equality in the presentation on the four signed letters. The four inverse
    rules let every class have an inverse, so this is a group presentation. -/
inductive Derives : Word → Word → Prop where
  | refl (a : Word) : Derives a a
  | symm {a b} : Derives a b → Derives b a
  | trans {a b c} : Derives a b → Derives b c → Derives a c
  | context (left right : Word) {a b} :
      Derives a b → Derives (left ++ a ++ right) (left ++ b ++ right)
  | cancel (l : Letter) : Derives [l,back l] []
  | fifthPower (w : Word) : w ∈ generators → Derives (fifth w) []
theorem sound {a b : Word} (h : Derives a b) (p : Point) : run a p = run b p := by
  induction h generalizing p with
  | refl => rfl
  | symm _ ih => exact (ih p).symm
  | trans _ _ i j => exact (i p).trans (j p)
  | context left right _ ih =>
    unfold run at *
    simp only [List.foldl_append,ih]
  | cancel l =>
    exact lawActs _ (List.mem_append.mpr (Or.inl (by cases l <;> simp [pairs,back]))) p
  | fifthPower w hw =>
    exact lawActs _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨w,hw,rfl⟩))) p

theorem displaced : run target (0,0) = (0,5) := by
  rw [runTrace]
  decide +kernel
theorem obstruction : ¬ Derives target [] := by
  intro h
  have hh := sound h (0,0)
  rw [displaced] at hh
  exact (by decide : (0,5) ≠ ((0,0) : Point)) hh
def inverse : Word → Word
 | [] => []
 | l :: w => inverse w ++ [back l]
theorem cancelTail (w : Word) : Derives (w ++ inverse w) [] := by
  induction w with
  | nil => exact .refl []
  | cons l w ih =>
    have h := Derives.context [l] [back l] ih
    simp only [List.append_assoc,List.cons_append,List.nil_append] at h
    simp only [inverse,List.cons_append]
    exact .trans h (.cancel l)
/-- A signed relator is either a given fifth power or its inverse. -/
def factor (c r : Word) (positive : Bool) : Word :=
  c ++ (if positive then fifth r else inverse (fifth r)) ++ inverse c
theorem killFactor (c r : Word) (positive : Bool) (hr : r ∈ generators) :
    Derives (factor c r positive) [] := by
  have h := Derives.fifthPower r hr
  have hh : Derives (if positive then fifth r else inverse (fifth r)) [] := by
    cases positive
    · have h' := (Derives.context [] (inverse (fifth r)) h).symm
      exact .trans h' (cancelTail _)
    · exact h
  have hc := Derives.context c (inverse c) hh
  rw [List.append_nil] at hc
  exact .trans hc (cancelTail c)

def Valid (w : Word) := ∃ c r s, r ∈ generators ∧ w = factor c r s
theorem noProduct (L : List Word) (h : ∀ w ∈ L, Valid w) :
    ¬ Derives target L.flatten := by
  suffices hh : Derives L.flatten [] from fun h' => obstruction (.trans h' hh)
  induction L with
  | nil => exact .refl []
  | cons w tail ih =>
    obtain ⟨c,r,s,hr,rfl⟩ := h w (by simp)
    exact .trans (Derives.context [] tail.flatten (killFactor c r s hr))
      (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))
end FiniteWitness

end Burnside5
