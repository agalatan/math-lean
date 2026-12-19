-- Burnside5/Tools/SeedCover.lean
import Init
set_option maxHeartbeats 0
namespace SeedCover
inductive Letter where | x | y | X | Y deriving DecidableEq
open Letter
abbrev Word := List Letter
def seeds : List Word := [
  [x],
  [x,y],
  [x,y,X,Y],
  [x,y,x,y],
  [x,y,x,x,y],
  [x,y,X,X,y],
  [x,y,X,y],
  [x,y,y],
  [x,y,y,X,Y,Y],
  [x,y,y,x,y,y],
  [x,y,y,x,x,y,y],
  [x,y,y,X,X,y,y],
  [x,y,y,X,y,y],
  [x,y,y,x,Y,Y],
  [x,x,y,y],
  [x,x,y,y,X,X,Y,Y],
  [x,x,y,y,x,x,y,y],
  [x,x,y,y,X,X,y,y]]
def back : Letter → Letter
 | x => X | X => x | y => Y | Y => y
def xp : List Word := [[x],[x,x],[X,X],[X]]
def yp : List Word := [[y],[y,y],[Y,Y],[Y]]
def patterns : List Word := xp.flatMap fun u => yp.flatMap fun v =>
  [u ++ v, u ++ v ++ u.map back ++ v.map back] ++
  xp.map (fun t => u ++ v ++ t ++ v) ++
  (yp.filter (fun t => t != v)).map (fun t => u ++ v ++ u ++ t)
def silent : List Word := [[X],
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
  [X,Y,X,y,y],
  [X,X,Y,x,x,y]]
def rename (n : Fin 8) (l : Letter) : Letter :=
 let a := if n.val < 4 then x else y
 let b := if n.val < 4 then y else x
 let u := if n.val % 2 == 1 then back a else a
 let v := if n.val / 2 % 2 == 1 then back b else b
 match l with
 | x => u | y => v | X => back u | Y => back v
structure Witness where
 seed : Fin 18
 sign : Fin 8
 cut : Nat
def make (w : Witness) : Word :=
 let s := seeds[w.seed.val]'(by exact w.seed.isLt)
 let t := (s.reverse.map back).map (rename w.sign)
 t.drop w.cut ++ t.take w.cut
def a : List Witness := [
  ⟨1,7,0⟩,
  ⟨2,7,2⟩,
  ⟨3,7,2⟩,
  ⟨4,3,4⟩,
  ⟨5,3,4⟩,
  ⟨6,3,3⟩,
  ⟨4,7,3⟩,
  ⟨5,7,3⟩,
  ⟨6,7,2⟩,
  ⟨7,3,2⟩,
  ⟨8,2,2⟩,
  ⟨9,3,5⟩,
  ⟨10,3,6⟩,
  ⟨11,3,6⟩,
  ⟨12,3,5⟩,
  ⟨4,7,0⟩,
  ⟨13,3,2⟩,
  ⟨5,6,0⟩,
  ⟨7,1,2⟩,
  ⟨8,3,5⟩,
  ⟨9,1,5⟩,
  ⟨10,1,6⟩,
  ⟨11,1,6⟩,
  ⟨12,1,5⟩,
  ⟨5,7,0⟩,
  ⟨13,3,5⟩,
  ⟨4,6,0⟩,
  ⟨1,6,0⟩,
  ⟨2,6,2⟩,
  ⟨3,6,2⟩,
  ⟨4,1,4⟩,
  ⟨5,1,4⟩,
  ⟨6,1,3⟩,
  ⟨6,7,0⟩,
  ⟨5,6,3⟩,
  ⟨4,6,3⟩,
  ⟨7,7,0⟩,
  ⟨8,7,3⟩,
  ⟨4,3,1⟩,
  ⟨9,7,3⟩,
  ⟨13,7,3⟩,
  ⟨5,2,1⟩,
  ⟨10,7,4⟩,
  ⟨11,7,4⟩,
  ⟨12,7,3⟩,
  ⟨14,7,0⟩,
  ⟨15,7,4⟩,
  ⟨10,3,2⟩,
  ⟨16,7,4⟩,
  ⟨17,3,6⟩,
  ⟨11,2,2⟩,
  ⟨10,7,0⟩,
  ⟨17,7,4⟩,
  ⟨11,6,0⟩,
  ⟨14,6,0⟩,
  ⟨15,6,4⟩,
  ⟨10,1,2⟩,
  ⟨16,6,4⟩,
  ⟨17,1,6⟩,
  ⟨11,0,2⟩,
  ⟨11,7,0⟩,
  ⟨17,7,0⟩,
  ⟨10,6,0⟩,
  ⟨7,6,0⟩,
  ⟨8,6,3⟩,
  ⟨4,1,1⟩,
  ⟨9,6,3⟩,
  ⟨13,6,3⟩,
  ⟨5,0,1⟩,
  ⟨12,7,0⟩,
  ⟨11,6,4⟩,
  ⟨10,6,4⟩,
  ⟨7,5,0⟩,
  ⟨8,6,0⟩,
  ⟨5,3,1⟩,
  ⟨13,7,0⟩,
  ⟨9,5,3⟩,
  ⟨4,2,1⟩,
  ⟨10,5,4⟩,
  ⟨11,5,4⟩,
  ⟨12,5,3⟩,
  ⟨14,5,0⟩,
  ⟨15,6,0⟩,
  ⟨11,3,2⟩,
  ⟨17,3,2⟩,
  ⟨16,5,4⟩,
  ⟨10,2,2⟩,
  ⟨10,5,0⟩,
  ⟨17,5,4⟩,
  ⟨11,4,0⟩,
  ⟨14,4,0⟩,
  ⟨15,7,0⟩,
  ⟨11,1,2⟩,
  ⟨17,1,2⟩,
  ⟨16,4,4⟩,
  ⟨10,0,2⟩,
  ⟨11,5,0⟩,
  ⟨17,5,0⟩,
  ⟨10,4,0⟩,
  ⟨7,4,0⟩,
  ⟨8,7,0⟩,
  ⟨5,1,1⟩,
  ⟨13,6,0⟩,
  ⟨9,4,3⟩,
  ⟨4,0,1⟩,
  ⟨12,5,0⟩,
  ⟨11,4,4⟩,
  ⟨10,4,4⟩,
  ⟨1,5,0⟩,
  ⟨2,6,0⟩,
  ⟨6,3,1⟩,
  ⟨5,2,4⟩,
  ⟨4,2,4⟩,
  ⟨3,5,2⟩,
  ⟨4,5,3⟩,
  ⟨5,5,3⟩,
  ⟨6,5,2⟩,
  ⟨7,2,2⟩,
  ⟨8,3,2⟩,
  ⟨12,3,2⟩,
  ⟨11,2,6⟩,
  ⟨10,2,6⟩,
  ⟨9,2,5⟩,
  ⟨4,5,0⟩,
  ⟨13,2,2⟩,
  ⟨5,4,0⟩,
  ⟨7,0,2⟩,
  ⟨8,2,5⟩,
  ⟨12,1,2⟩,
  ⟨11,0,6⟩,
  ⟨10,0,6⟩,
  ⟨9,0,5⟩,
  ⟨5,5,0⟩,
  ⟨13,2,5⟩,
  ⟨4,4,0⟩,
  ⟨1,4,0⟩,
  ⟨2,7,0⟩,
  ⟨6,1,1⟩,
  ⟨5,0,4⟩,
  ⟨4,0,4⟩,
  ⟨3,4,2⟩,
  ⟨6,5,0⟩,
  ⟨5,4,3⟩,
  ⟨4,4,3⟩]
def b : List Witness := [
  ⟨0,2,0⟩,
  ⟨0,6,0⟩,
  ⟨1,5,0⟩,
  ⟨1,4,0⟩,
  ⟨7,5,0⟩,
  ⟨7,4,0⟩,
  ⟨7,2,2⟩,
  ⟨7,0,2⟩,
  ⟨14,5,0⟩,
  ⟨14,4,0⟩,
  ⟨2,7,0⟩,
  ⟨6,1,1⟩,
  ⟨6,5,0⟩,
  ⟨5,3,1⟩,
  ⟨4,2,1⟩,
  ⟨4,0,1⟩,
  ⟨5,4,3⟩,
  ⟨8,7,0⟩]
theorem coverA : patterns = a.map make := by decide +kernel
theorem coverB : silent = b.map make := by decide +kernel
theorem covered (w : Word) (h : w ∈ patterns ∨ w ∈ silent) : ∃ v, make v = w := by
  rw [coverA,coverB] at h
  rcases h with ha|hb
  · obtain ⟨v,_,hv⟩ := List.mem_map.mp ha
    exact ⟨v,hv⟩
  · obtain ⟨v,_,hv⟩ := List.mem_map.mp hb
    exact ⟨v,hv⟩
#print axioms covered
abbrev Table := Letter → Nat
structure Transport where
 q : Nat
 a : Nat
 b : Nat
def raw (n q : Nat) : Transport :=
 let t := n >>> (15*q)
 ⟨t % 128 % 125, t / 128 % 16, t / 2048 % 16⟩
def product (u v : Transport) : Transport :=
 ⟨v.q, (u.a*v.a)%11, (u.b*v.a+v.b)%11⟩
def trace (r : Table) : Word → Nat → Transport
 | [], q => ⟨q,1,0⟩
 | l :: w,q =>
   let u := raw (r l) q
   product u (trace r w u.q)
def r0 : Table
 | x => 0xdf01c6038807080e0038203140e200c30484028c05380a6014a029004280890110021c04301e401d0099c07300e5018c032806480c8558f0aa005600ab015408a4045018e031a023004580e901da03b007580ea0496073c067024d039802b405880b0855e02b804780930124024404800ee01e403c407800ef01a00350069c2d203a2b2c805b42b5016802cc04a0098012e025804aa2f304ee03d807a80f401aa036412c00d701ac08dc05d80ba0172b2e010c809d0338026c04d00f804f803ec07d00f901b4b37a16e80dc01b602f012000bf017c02f404f00a20142028004f80800108020c0410081
 | y => 0xe801ce0398072826401f803ec07d00f901f003dc13b00f501e807cc07900f104e003bc07700ed03d807ac07500e9039e093806680cc5597538c07100e103c1477c06f01dd01b8036c0ed2cd901b0b35c12b00d501a8034e16900d101a002d805a8234016602c80e500c90390031c06300c50388030c06100c1048008fc05f00bd017802ec05d00b9017002dc04e809c5936026804c80b101610abc05700ad01590aac05500a90150029d65300a50148b28c05100a10140027e14f00840106020804080800130025c04b00950128024c04900910120023c047008d0118022c04500890110021c0430085
 | X => 0x197012c025404a0098035602a805480a8895802fc05f00bd0178030006980d201a2034006a00e703cc0394072026801f603e807c80f801f90a496488090011e024c05301a50148028c05380ba0172b2e011b80bb049c03340e6024b039e038807080e0a9be038c07b027501e807cc13b818d0118022c045008e0142028004fc29e034402d565a00b301650ad806480c8598e031806500dd01b8036c0ed2cde01e203c007780ee01e402200438086010a022404e021b013402640ce80b0015e02b805680b10188030c06100c1018a096012b80d601aa036407600eb01d403a40768083010402040400084
 | Y => 0xf701ec03d407a00f301e407c407800ef04dc03b407601eb01d403a4074026704cc039407200fc01f603e807c81f855bc037406e025b44b4036412c00d701ac095616a00d385a4074406800cf019cb33406600cb04c6078807080e0a9be0914062024301840304060023f017c02f405e01bb037402e405c00b7016c02d405a00b30164032806481c8018e031805600ab595402a405400a7594c029405200a301450a84050009f853c027404e009b0134b26405880b0855e02b8056809301240244048008f011c0234046008b011402240440087010c02140420083010402040400098012e025804a8094
def swapped : Letter → Letter
 | x => y | y => x | X => Y | Y => X
def bad (u : Word) : List Word := yp.flatMap fun v => xp.flatMap fun t =>
  (yp.filter (fun z => t != u && z != v && (t != u.map back || z != v.map back))).map
    (fun z => u ++ v ++ t ++ z)
def detects (w : Word) : Bool :=
  [w,w.map swapped].any fun v => [0,1,2].any fun q =>
    (trace r0 (v ++ v ++ v ++ v ++ v) q).b != 0
theorem negativeX : (bad [x]).all detects = true := by decide +kernel
theorem negativeXX : (bad [x,x]).all detects = true := by decide +kernel
theorem negativeI : (bad [X]).all detects = true := by decide +kernel
theorem negativeII : (bad [X,X]).all detects = true := by decide +kernel
theorem negative (w : Word) (h : w ∈ xp.flatMap bad) : detects w = true := by
  apply List.all_eq_true.mp _ w h
  simp only [xp,List.flatMap_cons,List.flatMap_nil,List.all_append,List.all_nil,
    negativeX,negativeXX,negativeI,negativeII,Bool.true_and]
#print axioms negative
end SeedCover
