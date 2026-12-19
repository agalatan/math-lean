-- Burnside5/Core/TDecode.lean
import Burnside5.Core.TWords

namespace Burnside5

/-!
Compact ASCII trace decoder. This code only recovers candidate data.
The mathematical checks on every entry belong to the separate verifier.
-/
namespace Burnside.TC

structure Instruction where
  e : Arrow
  kind : Nat
  refs : List Nat
  deriving Inhabited

structure Data where
  reps : Array Word
  rels : Array Word
  sub : List Word
  steps : Array Instruction
  paths : List (List Nat)
  live : List Nat
  edges : List Nat
  deriving Inhabited

namespace Decoder

/-- Each continuation carries five further bits, least significant first.
The byte count gives a structural recursion bound, without a stack of
parser state or an intermediate list of characters. -/
private def varAux (src : ByteArray) (i shift acc : Nat) : Nat → Nat × Nat
  | 0 => (acc, i)
  | fuel + 1 =>
    let code := src[i]!.toNat - 48
    let value := acc + ((code % 32) <<< shift)
    if code < 32 then (value, i+1)
    else varAux src (i+1) (shift+5) value fuel

@[inline] def number (src : ByteArray) (i : Nat) : Nat × Nat :=
  varAux src i 0 0 (src.size - i)

def numbers (src : ByteArray) (i : Nat) : List Nat × Nat := Id.run do
  let (n,start) := number src i
  let mut pos := start
  let mut out : List Nat := []
  for _ in [:n] do
    let (a,next) := number src pos
    out := a :: out
    pos := next
  return (out.reverse,pos)

def words (src : ByteArray) (i : Nat) : Array Word × Nat := Id.run do
  let (n,start) := number src i
  let mut pos := start
  let mut out : Array Word := Array.emptyWithCapacity n
  for _ in [:n] do
    let (w,next) := numbers src pos
    out := out.push w
    pos := next
  return (out,pos)

def instructions (src : ByteArray) (i : Nat) : Array Instruction × Nat := Id.run do
  let (n,start) := number src i
  let mut pos := start
  let mut out : Array Instruction := Array.emptyWithCapacity n
  for _ in [:n] do
    let (a,j) := number src pos
    let (l,k) := number src j
    let (b,p) := number src k
    let (kind,q) := number src p
    let (refs,next) := numbers src q
    out := out.push ⟨(a,l,b),kind,refs⟩
    pos := next
  return (out,pos)

end Decoder

def decode (localMode : Bool) (s : String) : Data :=
  let src := s.toUTF8
  let (reps,i) := Decoder.words src 0
  let (rels,j) := Decoder.words src i
  let (sub,k) := Decoder.words src j
  let (steps,p) := Decoder.instructions src k
  if localMode then
    let (paths,_) := Decoder.words src p
    ⟨reps,rels,sub.toList,steps,paths.toList,[],[]⟩
  else
    let (live,q) := Decoder.numbers src p
    let (edges,_) := Decoder.numbers src q
    ⟨reps,rels,sub.toList,steps,[],live,edges⟩

end Burnside.TC

end Burnside5
