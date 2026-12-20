-- codex-2f29, #167. Recover edge values as words in the negative marks.
import Translate
import Mathlib.GroupTheory.FreeGroup.Reduce

namespace Fifth.Omit
open Subgroup Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients
open Kernel (conjugate route)
open Table (starts entry)
abbrev T := TwistGroup (-2)
abbrev Q := Model3125
abbrev M := FreeGroup ℕ
abbrev x : T := twistU (-2)
abbrev y : T := twistA (-2)

def mark (i : ℕ) : T := if i ∈ starts false then conjugate false x y i else 1
def value : M →* T := FreeGroup.lift mark

def index (c : Char) := (starts false)[c.toLower.toNat - 97]?.getD 0
def read (s : String) : M :=
  FreeGroup.mk (s.toList.map fun c ↦ (index c,c.isLower))

def corners (q : ℕ) (w : Syllable.Word) :=
  Grid.walk modelU0 modelA0 (Encode.decode q) w

def product {H : Type} [Group H] (v : Q → H) (l : List Q) :=
  (l.map v).alternatingProd

private theorem mapped (v : Q → M) (l : List Q) :
    product (value ∘ v) l = value (product v l) := by
  match l with
  | [] => simp [product]
  | [q] => simp [product]
  | a::b::t =>
    have ih := mapped v t
    unfold product at *
    rw [List.map_cons,List.map_cons,List.alternatingProd_cons_cons',
      List.map_cons,List.map_cons,List.alternatingProd_cons_cons',map_mul,map_mul,map_inv,ih]
    rfl

private theorem inject {H : Type} [Group H] (u v : Q → H) (l : List Q) (p : Q)
    (once : l.count p = 1) (same : ∀ q ∈ l, q ≠ p → u q = v q)
    (eq : product u l = product v l) : u p = v p := by
  match l with
  | [] => simp at once
  | [a] =>
    by_cases h : a = p
    · subst a; exact eq
    · rw [List.count_cons_of_ne h] at once; simp at once
  | a::b::t =>
    unfold product at eq
    simp only [List.map_cons,List.alternatingProd_cons_cons'] at eq
    have tail (ht : t.count p = 0) : t.map u = t.map v := by
      apply List.map_congr_left
      intro q hq
      exact same q (by simp [hq]) (fun h ↦ List.count_eq_zero.mp ht (h ▸ hq))
    by_cases h : a = p
    · subst a
      rw [List.count_cons_self,Nat.add_left_inj,List.count_eq_zero,List.mem_cons,not_or] at once
      rw [tail (List.count_eq_zero.mpr once.2),same b (by simp) (Ne.symm once.1)] at eq
      exact mul_right_cancel (mul_right_cancel eq)
    rw [List.count_cons_of_ne h] at once
    rw [same a (by simp) h] at eq
    by_cases k : b = p
    · subst b
      rw [List.count_cons_self,Nat.add_left_inj] at once
      rw [tail once] at eq
      exact inv_injective (mul_left_cancel (mul_right_cancel eq))
    rw [List.count_cons_of_ne k] at once
    rw [same b (by simp) k] at eq
    exact inject u v t p once (fun q hq ↦ same q (by simp [hq])) (mul_left_cancel eq)

def sx := route false x y true
def sy := route false x y false
def actual := Grid.edge sx sy
def rhs (i : ℕ) (w : Syllable.Word) : M :=
  if w = Syllable.E then FreeGroup.of i else 1
def allowed (i : ℕ) (w : Syllable.Word) :=
  Syllable.rel false w || decide (w = Syllable.E ∧ i ∈ starts false)

set_option maxHeartbeats 900000 in
theorem equation (i : ℕ) (w : Syllable.Word)
    (ok : allowed i w = true) (loop : Grid.eval modelU0 modelA0 w = 1) :
    product actual (corners i w) = value (rhs i w) := by
  let f : T →* Q := twistGroupToModel (-2)
  have h := twistGroup_five (-2)
  obtain ⟨ha,hu,_⟩ := twistGroup_lift_spec (-2) model3125_five modelA0 modelU0
    (model3125_twistTest (-2))
  change f x = modelU0 at hu
  change f y = modelA0 at ha
  have hx (q) : sx (q * f x) = sx q * x := by
    unfold sx route
    rw [hu,Gauge.right_x,Gauge.eval_step h]
    rfl
  have hy (q) : sy (q * f y) = sy q * y := by
    unfold sy route
    rw [ha,Gauge.right_y,Gauge.eval_step h]
    rfl
  have hh : f (Grid.eval x y w) = 1 := by
    simp only [Grid.eval,map_list_prod,List.map_map,Function.comp_def,map_mul,map_pow,ha,hu]
    exact loop
  unfold product actual corners
  rw [← hu,← ha,Grid.telescope hx hy,hh,mul_one]
  change sx _ * Syllable.eval x y w * _ = _
  unfold rhs
  split
  next e =>
    subst w
    have hi : i ∈ starts false := by
      have ne : Syllable.rel false Syllable.E = false := by decide
      simpa only [allowed,ne,Bool.false_or,decide_eq_true_eq,true_and] using ok
    rw [Syllable.eval_E h,value,FreeGroup.lift_apply_of,mark,ite_eq_left hi]
    rfl
  next ne =>
    have hr : Syllable.rel false w = true := by simp [allowed,ne] at ok; exact ok
    rw [Syllable.rel_sound (x := x) (y := y) (pos := false) h (twistGroup_twistTest (-2)) hr,
      mul_one,mul_inv_cancel,map_one]
private def data : List (ℕ × String) := [
  (7,(
      "DJGCDJCAhaledcgDJCAhaledFAHkcgDJCAhaledFAHcGCkDELAHahafDkcgDJCAhaledFAHDCAha" ++
      "ledFAH")),
  (27,"a"),
  (29,"hal"),
  (30,"ELAH"),
  (31,""),
  (52,"haf"),
  (53,"hal"),
  (81,"GC"),
  (107,"kcg"),
  (131,"hafDELAHac"),
  (182,"d"),
  (183,"dE"),
  (207,"jdcg"),
  (231,"GCKhafDELAHacjdGCDELAHacjdcgELAHacjdGCDELAHacdhafDELAHacjdGCKdFAHAhaledK"),
  (281,"dFAH"),
  (300,"DC"),
  (307,""),
  (331,"GCkDELAHa"),
  (356,"GCKhafDELAHacjdGCDELAHacjdcgdFAH"),
  (381,"hafcgDJCAhaledFAH"),
  (406,"dhafDELAHacjdGCKdFAHAhaledKKhafDELAHacjdGCDELAHacjdcgdFAHAhaledK"),
  (425,"D"),
  (456,"DCAhaledKcgCCAhaleGCDJCAhaledcgDJCAhaledFAHkcgDJCAhaledFAH"),
  (457,"DCAhaledKcg"),
  (481,"DJCAhaledFAH"),
  (507,"GCkDELAHahafDkcgDJCAhaledFAHDCAhaledFAH"),
  (530,"C"),
  (545,"jdcgC"),
  (551,"F"),
  (556,"c"),
  (675,""),
  (679,"LcGCDJ"),
  (3029,"A")]

def label (q : Q) : M :=
  read ((data.lookup (Encode.code q)).getD "")

def active (q : Q) : Bool :=
  (data.lookup (Encode.code q)).isSome ||
  decide (Gauge.routes false true q = Gauge.routes false false q)

def valid (p : Q) : Bool :=
  let t := entry false p
  let l := corners t.start t.word
  (decide (Gauge.routes false true p = Gauge.routes false false p) && decide (label p = 1)) ||
   (allowed t.start t.word && decide (Grid.eval modelU0 modelA0 t.word = 1) &&
     decide (l.count p = 1) && decide (product label l = rhs t.start t.word) &&
     l.all fun q ↦ decide (q = p ∨ (active q = true ∧ (entry false q).rank < t.rank)))

private theorem checked (p : Q) (hp : active p = true) : valid p = true := by
  have t : Encode.all.all (fun q ↦ !active q || valid q) = true := by native_decide
  simpa only [hp,Bool.not_true,Bool.false_or] using List.all_eq_true.mp t p (Encode.covers p)

theorem correct (p : Q) (hp : active p = true) : actual p = value (label p) := by
  induction p using WellFounded.induction (measure (fun q ↦ (entry false q).rank)).wf with
  | h p ih =>
    have ok := checked p hp
    simp only [valid,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    rcases ok with ⟨eq,e⟩ | ⟨⟨⟨⟨hr,hl⟩,once⟩,formula⟩,rest⟩
    · have r : sx p = sy p := congrArg (Gauge.eval x y) eq
      rw [actual,Grid.edge,r,mul_inv_cancel,e,map_one]
    · apply inject actual (value ∘ label) _ p once
      · intro q hq ne
        obtain ⟨a,b⟩ := (rest q hq).resolve_left ne
        exact ih q b a
      · rw [mapped,formula]
        exact equation _ _ hr hl

def legal (i : ℕ) (w : Syllable.Word) :=
  allowed i w && decide (Grid.eval modelU0 modelA0 w = 1) &&
    decide (rhs i w = 1) && (corners i w).all active

theorem vanishes (i : ℕ) (w : Syllable.Word) (ok : legal i w = true) :
    value (product label (corners i w)) = 1 := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := ok
  have eq := equation i w a b
  rw [c,map_one] at eq
  rw [← mapped,← eq]
  exact congrArg List.alternatingProd (List.map_congr_left (fun q h ↦ (correct q (d q h)).symm))

#print axioms equation
#print axioms correct
#print axioms vanishes

end Fifth.Omit
