-- codex-2f29. A single sequence of prefix relators. Tags carry no group information.
import PrefixBlocks
namespace Burnside5.Burnside.Morse
open Subgroup

def encode (tags : ℕ → Bool) : ℕ → W → W
  | _, [] => []
  | i, c::w => tile c (tags i) ++ encode tags (i+1) w

def star : W → W
  | [] => []
  | c::w => star w ++ [c,c,c,c]

def history (u : ℕ → W) : ℕ → W
  | 0 => []
  | n+1 => history u n ++ u n ++ star (u n)

def cut (u : ℕ → W) (tags : ℕ → Bool) (n : ℕ) :=
  first ++ encode tags 0 (history u n ++ u n)

/-- Any enumeration containing each nonempty positive word works. -/
def ListsAll (u : ℕ → W) := ∀ w : W, w ≠ [] → ∃ n, u n = w

variable {u : ℕ → W} {tags : ℕ → Bool}
variable {G : Type*} [Group G] {a b : G}

private theorem encode_cat (t : ℕ → Bool) (i : ℕ) (v w : W) :
    encode t i (v++w) = encode t i v ++ encode t (i+v.length) w := by
  induction v generalizing i with
  | nil => simp [encode]
  | cons c v ih =>
    rw [List.cons_append,encode,encode,ih,List.append_assoc,List.length_cons]
    rw [show i+1+v.length = i+(v.length+1) by omega]

theorem nested (u : ℕ → W) (t : ℕ → Bool) (n : ℕ) :
    List.IsPrefix (cut u t n) (cut u t (n+1)) := by
  unfold cut
  rw [history,List.append_assoc (history u n ++ u n),encode_cat t 0 (history u n ++ u n)]
  exact ⟨_,List.append_assoc ..⟩

private theorem ev_star (ha : a^5 = 1) (hb : b^5 = 1) (w : W) :
    ev a b (star w) = (ev a b w)⁻¹ := by
  have inv (c : Bool) : ev a b [c,c,c,c] = (if c then b else a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    cases c
    · simpa only [ev,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
        Bool.false_eq_true,ite_false,pow_succ,pow_zero,one_mul,mul_assoc] using ha
    · simpa only [ev,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
        ite_true,pow_succ,pow_zero,one_mul,mul_assoc] using hb
  induction w with
  | nil => simp [star,ev]
  | cons c w ih =>
    rw [star,cat,ih,inv]
    exact (mul_inv_rev (if c then b else a) (ev a b w)).symm

theorem at_cut (h : StartLaw a b) (u : ℕ → W) (t : ℕ → Bool) (n : ℕ) :
    ev a b (cut u t n) = b * ev a b (u n) := by
  obtain ⟨ha,hb,hw⟩ := bootstrap h
  have old (k : ℕ) : ev a b (history u k) = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [history,cat,cat,ih,one_mul,ev_star ha hb,mul_inv_cancel]
  have code (i : ℕ) (w : W) : ev a b (encode t i w) = ev a b w := by
    induction w generalizing i with
    | nil => rfl
    | cons c w ih => rw [encode,cat,decoded hw,ih]; rfl
  rw [cut,cat,code,cat,old,one_mul,first,cat,hw,one_mul]
  simp [ev]

private theorem positive (gen : closure ({a,b} : Set G) = ⊤)
    (ha : a^5 = 1) (hb : b^5 = 1) (z : G) : ∃ w, ev a b w = z := by
  have hz : z ∈ closure ({a,b} : Set G) := gen.symm ▸ mem_top z
  induction hz using Subgroup.closure_induction with
  | mem g h =>
    rcases Set.mem_insert_iff.mp h with rfl | h
    · exact ⟨[false],by simp [ev]⟩
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨[true],by simp [ev]⟩
  | one => exact ⟨[],rfl⟩
  | mul _ _ _ _ ih jh =>
    obtain ⟨v,rfl⟩ := ih
    obtain ⟨w,rfl⟩ := jh
    exact ⟨v++w,cat ..⟩
  | inv _ _ ih =>
    obtain ⟨w,rfl⟩ := ih
    exact ⟨star w,ev_star ha hb w⟩

theorem onto (gen : closure ({a,b} : Set G) = ⊤) (h : StartLaw a b)
    (hu : ListsAll u) (t : ℕ → Bool) : Function.Surjective fun n => ev a b (cut u t n) := by
  obtain ⟨ha,hb,_⟩ := bootstrap h
  intro z
  obtain ⟨w,hw⟩ := positive gen ha hb z
  obtain ⟨n,e⟩ := hu ([true,true,true,true] ++ w) (by simp)
  refine ⟨n,?_⟩
  change ev a b (cut u t n) = z
  rw [at_cut h,e,cat,hw,← mul_assoc]
  have f : b * ev a b [true,true,true,true] = 1 := by
    simpa [ev,pow_succ,mul_assoc] using hb
  rw [f,one_mul]

/-- At the five initial cuts and the outward end of each excursion we impose
only the fifth power of the specified positive prefix. -/
theorem presentation (gen : closure ({a,b} : Set G) = ⊤) (hu : ListsAll u) (t : ℕ → Bool) :
    Five G ↔ StartLaw a b ∧ ∀ n, ev a b (cut u t n)^5 = 1 := by
  constructor
  · intro h
    exact ⟨fun _ _ => h _,fun _ => h _⟩
  · rintro ⟨h,hh⟩ z
    obtain ⟨n,rfl⟩ := onto gen h hu t z
    exact hh n

#print axioms nested
#print axioms at_cut
#print axioms onto
#print axioms presentation
end Burnside5.Burnside.Morse
