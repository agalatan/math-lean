-- codex-2f29. Check finite actions for bounded independence of the actual tests.
import Separation

namespace Fifth.Separation.Check
open Burnside5.Burnside Subgroup Kernel

abbrev Letter := Bool × Bool
abbrev Word := List Letter
def inv (w : Word) : Word := FreeGroup.invRev w
def comm (a b : Word) := inv a ++ inv b ++ a ++ b
def parse (s : String) : Word :=
  s.toList.map fun c => (c == 'x' || c == 'X', c == 'x' || c == 'y')

def goal (s : String) : Word :=
  comm (parse FortyTwo.letters) (parse s ++ parse "YXYxyXyx" ++ inv (parse s))

def rel (pos : Bool) : Word :=
  comm (parse "y") (parse "Xyx" ++ (if pos then parse "yy" else parse "YY") ++ parse "XXYxx")

def fifth (w : Word) := w ++ w ++ w ++ w ++ w

theorem mk_fifth (w : Word) : FreeGroup.mk (fifth w) = (FreeGroup.mk w : F)^5 := by
  change FreeGroup.mk w * FreeGroup.mk w * FreeGroup.mk w * FreeGroup.mk w * FreeGroup.mk w = _
  simp only [show (5:ℕ) = 4+1 by rfl,pow_succ,pow_zero,one_mul]

theorem mk_comm (a b : Word) : FreeGroup.mk (comm a b) = cm (FreeGroup.mk a) (FreeGroup.mk b) := by
  change (FreeGroup.mk a)⁻¹ * (FreeGroup.mk b)⁻¹ * (FreeGroup.mk a) * (FreeGroup.mk b) = _
  simp only [cm,cj,mul_assoc]

private theorem parse_mk (s : String) :
    FreeGroup.mk (parse s) = (s.toList.map (Short.letter x y)).prod := by
  unfold parse
  induction s.toList with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,← ih]
    change FreeGroup.mk [(_, _)] * FreeGroup.mk _ = _ * _
    congr 1
    unfold Short.letter
    split_ifs with a b d
    · subst c; rfl
    · subst c; rfl
    · subst c; rfl
    · rw [beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b,beq_eq_false_iff_ne.mpr d]
      rfl

theorem goal_mk (s : String) : FreeGroup.mk (goal s) = test s := by
  unfold goal test
  rw [mk_comm]
  change cm _ ((FreeGroup.mk (parse s)) * cm y (cj y x) * (FreeGroup.mk (parse s))⁻¹) = _
  rw [parse_mk,parse_mk]
  rfl

theorem rel_mk (pos : Bool) : FreeGroup.mk (rel pos) = twist pos := by
  unfold rel twist
  rw [mk_comm]
  cases pos
  · rw [show Syllable.exponent false = -(2:ℤ) by rfl,zpow_neg,zpow_ofNat,pow_two,pow_two]
    rfl
  · rw [show Syllable.exponent true = (2:ℤ) by rfl,zpow_ofNat,pow_two,pow_two]
    rfl

def alphabet : List Letter := [(true,true),(false,true),(true,false),(false,false)]

def allWords : ℕ → List Word
  | 0 => [[]]
  | n+1 => [] :: alphabet.flatMap fun c => (allWords n).map (c :: ·)

theorem covered (w : Word) (n : ℕ) (h : w.length ≤ n) : w ∈ allWords n := by
  induction n generalizing w with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : w.length = 0)]
    exact List.mem_cons_self ..
  | succ n ih =>
    cases w with
    | nil => exact List.mem_cons_self ..
    | cons c cs =>
      have hc : c ∈ alphabet := by rcases c with ⟨_|_,_|_⟩ <;> decide
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨_,hc,List.mem_map.mpr ⟨_,ih cs (Nat.le_of_succ_le_succ h),rfl⟩⟩)

/-- A finite table extended by fixed points. -/
structure Tab where
  xs : Array Nat
  ys : Array Nat

def step (t : Tab) (b : Bool) (p : ℕ) : ℕ :=
  (if b then t.xs else t.ys)[p]?.getD p

def back (t : Tab) (b : Bool) (p : ℕ) : ℕ :=
  step t b (step t b (step t b (step t b p)))

def good (t : Tab) (b : Bool) : Bool :=
  (List.range (if b then t.xs else t.ys).size).all fun p => step t b (back t b p) == p

theorem inverse (t : Tab) (b : Bool) (h : good t b) (p : ℕ) : step t b (back t b p) = p := by
  by_cases hp : p < (if b then t.xs else t.ys).size
  · exact eq_of_beq (List.all_eq_true.mp h p (List.mem_range.mpr hp))
  have ne : step t b p = p := by
    unfold step
    rw [Array.getElem?_eq_none (Nat.le_of_not_gt hp)]
    rfl
  simp only [back,ne]

def perm (t : Tab) (b : Bool) (h : good t b) : Equiv.Perm ℕ where
  toFun := step t b
  invFun := back t b
  left_inv := inverse t b h
  right_inv := inverse t b h

def act (t : Tab) (w : Word) (p : ℕ) :=
  w.foldr (fun c q => if c.2 then step t c.1 q else back t c.1 q) p

def action (t : Tab) (h : ∀ b, good t b) : F →* Equiv.Perm ℕ :=
  FreeGroup.lift (fun b => perm t b (h b))

theorem act_mk (t : Tab) (h : ∀ b, good t b) (w : Word) (p : ℕ) :
    action t h (FreeGroup.mk w) p = act t w p := by
  simp only [action,FreeGroup.lift_mk]
  induction w with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨c,_|_⟩ <;>
      rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,ih] <;> rfl

def others (pos : Bool) (s : String) : Set String := {t | t ∈ words pos ∧ t ≠ s}

def loops (pos : Bool) (s : String) (n : ℕ) : List Word :=
  let rs := rel pos :: ((words pos).filter (· != s)).map goal
  (allWords n).flatMap fun w => fifth w :: rs.map (fun r => w ++ r ++ inv w)

theorem includes (pos : Bool) (s : String) (n : ℕ) :
    stage pos (others pos s) n ≤ closure (FreeGroup.mk '' {w | w ∈ loops pos s n}) := by
  apply (closure_le _).mpr
  rintro z ⟨_,⟨w,hw,rfl⟩,hz⟩
  apply subset_closure
  have hw' := covered w n hw
  rcases hz with rfl|⟨r,hr,rfl⟩
  · exact ⟨_,List.mem_flatMap.mpr ⟨_,hw',List.mem_cons_self ..⟩,mk_fifth w⟩
  have ex : ∃ v ∈ rel pos :: ((words pos).filter (· != s)).map goal, FreeGroup.mk v = r := by
    rcases hr with rfl | ⟨t,⟨ht,hne⟩,rfl⟩
    · exact ⟨_,List.mem_cons_self ..,rel_mk _⟩
    · exact ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨t,List.mem_filter.mpr ⟨ht,bne_iff_ne.mpr hne⟩,rfl⟩),goal_mk _⟩
  obtain ⟨v,hv,rfl⟩ := ex
  exact ⟨_,List.mem_flatMap.mpr ⟨_,hw',List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨_,hv,rfl⟩)⟩,rfl⟩

def valid (t : Tab) (pos : Bool) (s : String) (n : ℕ) : Bool :=
  good t true && good t false && act t (goal s) 1 != 1 &&
    (loops pos s n).all (fun w => act t w 1 == 1)

theorem sound (t : Tab) (pos : Bool) (s : String) (n : ℕ) (h : valid t pos s n) :
    test s ∉ stage pos (others pos s) n := by
  simp only [valid,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨ht,hf⟩,ne⟩,fix⟩ := h
  have all : ∀ b, good t b := by rintro (_|_) <;> assumption
  let f := action t all
  have fixed (w : F) (hw : w ∈ closure (FreeGroup.mk '' {w | w ∈ loops pos s n})) :
      f w 1 = 1 := by
    induction hw using closure_induction with
    | mem w hw =>
      obtain ⟨v,hv,rfl⟩ := hw
      exact (act_mk t all v 1).trans (fix _ hv)
    | one => rw [map_one f]; rfl
    | mul u v _ _ hu hv => rw [map_mul,Equiv.Perm.mul_apply,hv,hu]
    | inv u _ hu => rw [map_inv,Equiv.Perm.inv_eq_iff_eq,hu]
  intro mem
  have h := fixed _ (includes pos s n mem)
  rw [← goal_mk] at h
  exact ne ((act_mk t all _ _).symm.trans h)

#print axioms mk_fifth
#print axioms mk_comm
#print axioms goal_mk
#print axioms rel_mk
#print axioms covered
#print axioms inverse
#print axioms act_mk
#print axioms includes
#print axioms sound

end Fifth.Separation.Check
