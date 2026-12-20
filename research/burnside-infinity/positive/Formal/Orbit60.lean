-- codex-2f29
import Ball60
namespace AtSixty
open Burnside5.Burnside

def orbit : List Word :=
  (List.range 60).map (rot first) ++ (List.range 60).map (rot second)

theorem count : orbit.length = 120 ∧ orbit.Nodup ∧
    orbit.all (fun w => decide (w.length = 60) &&
      w.all (fun c => c == 'a' || c == 'b')) = true := by native_decide

theorem mem_orbit (i : ℕ) {w : Word} (e : w = rot first i ∨ w = rot second i) :
    w ∈ orbit := by
  have cut (s : String) (h : s.toList.length = 60) :
      rot s i ∈ (List.range 60).map (rot s) := by
    apply List.mem_map.mpr
    by_cases c : i < 60
    · exact ⟨i,List.mem_range.mpr c,rfl⟩
    refine ⟨0,List.mem_range.mpr (by decide),?_⟩
    have d : s.toList.length ≤ i := by omega
    simp [rot,List.take_of_length_le d,List.drop_eq_nil_of_le d]
  apply List.mem_append.mpr
  rcases e with rfl|rfl
  · exact Or.inl (cut first (by unfold first; decide +kernel))
  · exact Or.inr (cut second (by unfold second; decide +kernel))

variable {G H : Type} [Group G] [Group H]
def fails (G : Type) [Group G] (x y : H) (w : Word) : Prop :=
  binary w ∧ w.length ≤ 60 ∧ val x y w = 1 ∧ ¬holds G w

theorem exact_failures (h : Five G) {x y : H} (data : scan G x y)
    (fp : val x y first.toList = 1) (fq : val x y second.toList = 1) (w : Word) :
    fails G x y w ↔
      (¬∀ a b : G, val a b L.toList = val a b R.toList) ∧ w ∈ orbit := by
  constructor
  · rintro ⟨hb,hn,he,bad⟩
    refine ⟨fun law => bad ((classify h data fq).mpr law w hb hn he),?_⟩
    rcases data w hb hn he with e | ⟨i,e⟩ | ⟨t,bt,lt,hit,k⟩
    · exact (bad e).elim
    · exact mem_orbit i e
    · exact (bad (fun a b => k a b (below data t bt (by omega) hit a b))).elim
  · rintro ⟨bad,mem⟩
    have e := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp count.2.2 w mem)
    have hl : w.length = 60 := of_decide_eq_true e.1
    refine ⟨e.2,hl.le,?_⟩
    rcases List.mem_append.mp mem with r|r
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp r
      exact ⟨(rotation x y first i).mp fp,fun eq => bad (fun a b =>
        (first_iff h b a).mp ((rotation b a first i).mpr (eq b a)))⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp r
      exact ⟨(rotation x y second i).mp fq,fun eq => bad (fun a b =>
        (second_iff h a b).mp ((rotation a b second i).mpr (eq a b)))⟩
#print axioms exact_failures
end AtSixty
