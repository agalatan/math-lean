-- burnside-5/Burnside5/Tools/BasisReflection.lean
import Burnside5.Tools.DiagonalObstruction
import Burnside5.Core.SecondFortyTwo
import Burnside5.Transport.WProducts

namespace Burnside5.Schreier
open Letter Move

private theorem post {g} (h : Basis g) (m : Move) :
    Basis (fun l => (g l).flatMap (move m)) := by
  induction h with
  | init =>
    simpa using Basis.step .init m
  | @step g _ n ih =>
    simp only [List.flatMap_assoc]
    exact .step ih n

private theorem pairsFour (l k : Letter) : Derives [l,k,back k,back l] [] :=
  .trans (.context [l] [back l] (.cancel k)) (.cancel l)

private theorem push {a b : Word} (h : Derives a b) (m : Move) :
    Derives (a.flatMap (move m)) (b.flatMap (move m)) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ i j => exact .trans i j
  | context left right _ ih =>
    simp only [List.flatMap_append]
    exact .context _ _ ih
  | cancel l =>
    cases m <;> cases l <;>
      first
      | exact .cancel x
      | exact .cancel X
      | exact .cancel y
      | exact .cancel Y
      | exact pairsFour x y
      | exact pairsFour Y X
  | fifthPower w hw =>
    obtain ⟨g,u,hg,hu,rfl⟩ := hw
    simp only [fifth,List.flatMap_append,List.flatMap_nil,List.flatMap_assoc]
    exact .fifthPower _ ⟨_,u,post hg m,hu,rfl⟩

private def undo : Move → Sub
 | sw => move sw
 | Move.flip => move Move.flip
 | sh => fun l => ((move Move.flip l).flatMap (move sh)).flatMap (move Move.flip)

private theorem backwards (m : Move) (l : Letter) :
    Derives ((move m l).flatMap (undo m)) [l] := by
  cases m <;> cases l <;> try exact .refl _
  · exact .context [] [y] (.cancel x)
  · exact .context [Y] [] (.cancel x)

private theorem restore (m : Move) (w : Word) :
    Derives ((w.flatMap (move m)).flatMap (undo m)) w := by
  induction w with
  | nil => exact .refl _
  | cons l w ih =>
    rw [List.flatMap_cons,List.flatMap_append]
    have left := Derives.context [] ((w.flatMap (move m)).flatMap (undo m)) (backwards m l)
    have right := Derives.context [l] [] ih
    rw [List.append_nil,List.append_nil] at right
    exact .trans left right

private theorem reflect_one {w : Word} (m : Move) (h : Derives (w.flatMap (move m)) []) :
    Derives w [] := by
  apply (restore m w).symm.trans
  cases m with
  | sw => exact push h sw
  | flip => exact push h Move.flip
  | sh =>
    have t := push (push (push h flip) sh) Move.flip
    simp only [List.flatMap_assoc,List.flatMap_nil] at t
    simpa only [undo,List.flatMap_assoc] using t

theorem reflect {g} (hg : Basis g) (w : Word) :
    Derives (w.flatMap g) [] → Derives w [] := by
  induction hg generalizing w with
  | init => simp
  | @step g _ m ih =>
    intro h
    apply reflect_one m
    apply ih
    simpa only [List.flatMap_assoc] using h

def read (s : String) : Word :=
  s.toList.map fun c => if c = 'x' then x else if c = 'y' then y else if c = 'X' then X else Y

open Burnside

def shortTargets : List Word := [read Short.letters,read FortyTwo.letters,
  read SecondFortyTwo.letters,read Transport.letters84]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem displace_short {w} (h : w ∈ shortTargets) : ∃ p, run r0 w p ≠ p := by
  simp only [shortTargets,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · refine ⟨(5,0),?_⟩; rw [runTrace]; decide +kernel
  · refine ⟨(0,0),?_⟩; rw [runTrace]; decide +kernel
  · refine ⟨(1,0),?_⟩; rw [runTrace]; decide +kernel
  · refine ⟨(0,0),?_⟩; rw [runTrace]; decide +kernel

theorem no_short_product {g} (hg : Basis g) {w} (h : w ∈ shortTargets)
    (L : List Word) (v : ∀ l ∈ L, Valid l) :
    ¬ Derives (w.flatMap g) L.flatten := by
  obtain ⟨p,hp⟩ := displace_short h
  suffices hh : Derives L.flatten [] from fun d => hp (sound (reflect hg w (.trans d hh)) p)
  induction L with
  | nil => exact .refl []
  | cons l tail ih =>
    obtain ⟨c,r,s,hr,rfl⟩ := v l (by simp)
    exact .trans (Derives.context [] tail.flatten (killFactor c r s hr))
      (ih (fun u hu => v u (List.mem_cons_of_mem _ hu)))

end Burnside5.Schreier
