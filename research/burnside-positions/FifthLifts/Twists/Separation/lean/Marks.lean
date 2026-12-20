-- codex-2f29, #167. Ordinary generation by the original E marks alone.
import MarkData

namespace Fifth.Marks
open Subgroup Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients
open Syllable Residual
open Table (Entry starts)
open Kernel (conjugate route)

private theorem tree (pos : Bool) (q : Model3125) (hz : (entry pos q).rank = 0) :
    Gauge.routes pos true q = Gauge.routes pos false q := by
  have t : [true,false].all (fun s => Encode.all.all fun p =>
      decide ((entry s p).rank ≠ 0 ∨ Gauge.routes s true p = Gauge.routes s false p)) = true := by
    native_decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp t pos (by cases pos <;> simp))
    q (Encode.covers q)
  exact (of_decide_eq_true h).resolve_left (not_not.mpr hz)

variable {G : Type} [Group G] (pos : Bool) (x y : G)

def generators : List G :=
  (starts pos).map (conjugate pos x y)

private theorem legal_mem (h : Five G) (ht : TwistTest y x (exponent pos))
    (t : Entry) (e : legal pos t = true) :
    route pos x y true (Encode.decode t.start) * Grid.eval x y t.word *
      (route pos x y true (Encode.decode t.start))⁻¹ ∈
        closure {g | g ∈ generators pos x y} := by
  change _ * Syllable.eval x y t.word * _ ∈ _
  simp only [legal,Bool.or_eq_true,decide_eq_true_eq] at e
  rcases e with hrel|⟨he,hs⟩
  · rw [rel_sound h ht hrel,mul_one,mul_inv_cancel]
    exact one_mem _
  · rw [he,eval_E h]
    apply subset_closure
    exact List.mem_map.mpr ⟨t.start,hs,rfl⟩

private theorem map_eval (φ : G →* Model3125) (w : Syllable.Word) :
    φ (Grid.eval x y w) = Grid.eval (φ x) (φ y) w := by
  induction w with
  | nil => exact map_one _
  | cons a w ih =>
    change φ (y ^ a.1 * x ^ a.2 * Grid.eval x y w) = _
    rw [map_mul,ih,map_mul,map_pow,map_pow]
    rfl

theorem generate (h : Five G) (ht : TwistTest y x (exponent pos))
    (gen : closure ({x,y} : Set G) = ⊤)
    (φ : G →* Model3125) (mx : φ x = modelU0) (my : φ y = modelA0) :
    φ.ker ≤ closure {g | g ∈ generators pos x y} := by
  let sx := route pos x y true
  let sy := route pos x y false
  have sx1 : sx 1 = 1 := by
    unfold sx route
    rw [Gauge.at_one]
    rfl
  have hx (q) : sx (q * φ x) = sx q * x := by
    unfold sx route
    rw [mx,Gauge.right_x,Gauge.eval_step h]
    rfl
  have hy (q) : sy (q * φ y) = sy q * y := by
    unfold sy route
    rw [my,Gauge.right_y,Gauge.eval_step h]
    rfl
  apply Grid.ker_le gen sx1 hx hy
  intro p
  induction p using WellFounded.induction
    (measure (fun q => (entry pos q).rank)).wf with
  | h p ih =>
    rcases checks pos p with base | ok
    · have eq : sx p = sy p := congrArg (Gauge.eval x y) (tree pos p base)
      rw [Grid.edge,eq,mul_inv_cancel]
      exact one_mem _
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    obtain ⟨⟨⟨hr,hl⟩,once⟩,rest⟩ := ok
    have loop : φ (Grid.eval x y (entry pos p).word) = 1 := by
      rw [map_eval,mx,my]
      exact hl
    apply Grid.force hx hy loop (legal_mem pos x y h ht _ hr)
    · rw [mx,my]
      exact once
    · rw [mx,my]
      intro a ha ne
      exact ih a ((rest a ha).resolve_left ne)


local notation "j" => exponent pos
local notation "T" => TwistGroup j

theorem ordinary :
    closure {g | g ∈ generators pos (twistU j) (twistA j)} = K T := by
  obtain ⟨ha,hu,_⟩ := twistGroup_lift_spec j model3125_five modelA0 modelU0
    (model3125_twistTest j)
  apply le_antisymm
  · rw [← Kernel.ordinary pos]
    exact closure_mono fun _ hg ↦ List.mem_cons_of_mem _ hg
  rw [twistGroup_K_eq_toModel_ker]
  exact generate pos (twistU j) (twistA j) (twistGroup_five j) (twistGroup_twistTest j)
    (by rw [Set.pair_comm,twistGroup_generated]) (twistGroupToModel j) hu ha

#print axioms generate
#print axioms ordinary
end Fifth.Marks
