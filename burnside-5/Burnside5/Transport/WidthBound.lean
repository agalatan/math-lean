-- burnside-5/Burnside5/Transport/WidthBound.lean
import Burnside5.Transport.Adjusted

/-! A conditional edge integral bound on the number of signed conjugates of
the 31 chosen relators. The integer certificate is checked outside Lean. -/
namespace Burnside.WidthBound
open Transport

abbrev F := FreeGroup Bool

def parse (s : String) : F :=
  (s.toList.map (Short.letter (FreeGroup.of false) (FreeGroup.of true))).prod

def roots : List String :=
  ["X","Y","Xy","XY","XXy","XXY","Xyy","XYY","XXyy","XXYY","XYxy","XYxY",
   "XYXy","XXyxy","XXyxY","XXyXy","XXyXY","XXYxy","XXYXY","XYxyy","XYxYY",
   "XYXyy","XYYxy","XXyxyy","XXyxYY","XXyXyy","XXyXYY","XXyyxY","XXyyXY",
   "XXYxxy","XXYxYY"]

theorem roots_length : roots.length = 31 := by rfl

theorem parse_target : parse letters100 = oneTarget :=
  literalOne (FreeGroup.of false) (FreeGroup.of true)

/-- The permutations label outgoing positive edges, and each edge has a weight. -/
structure Graph (V : Type) where
  step : Bool → Equiv.Perm V
  weight : Bool → V → ℤ

variable {V : Type} (G : Graph V)

def edge (b : Bool) : Equiv.Perm (V × ℤ) where
  toFun p := (G.step b p.1, p.2 + G.weight b p.1)
  invFun p := ((G.step b).symm p.1, p.2 - G.weight b ((G.step b).symm p.1))
  left_inv := by intro p; simp
  right_inv := by intro p; simp

/-- Left-to-right path evaluation, starting at an arbitrary integer height. -/
def run (w : F) : Equiv.Perm (V × ℤ) :=
  FreeGroup.lift (fun b => (edge G b)⁻¹) w⁻¹

theorem run_mul (w z : F) (p : V × ℤ) :
    run G (w*z) p = run G z (run G w p) := by
  unfold run
  rw [mul_inv_rev, map_mul]
  rfl

theorem run_one (p : V × ℤ) : run G 1 p = p := by
  simp [run]

theorem run_of (b : Bool) : run G (FreeGroup.of b) = edge G b := by
  simp [run]

theorem run_inv_of (b : Bool) : run G (FreeGroup.of b)⁻¹ = (edge G b)⁻¹ := by
  simp [run]

def shift (a : ℤ) (p : V × ℤ) := (p.1, p.2 + a)

/-- The scan is the elementary edge-by-edge checker, with inverse
weights read at the preimage vertex. The input alphabet uses X,Y for inverses. -/
def scanStep (p : V × ℤ) (c : Char) : V × ℤ :=
  if c = 'x' then edge G false p else
  if c = 'y' then edge G true p else
  if c = 'X' then (edge G false).symm p else (edge G true).symm p

theorem run_letter (c : Char) (p : V × ℤ) :
    run G (Short.letter (FreeGroup.of false) (FreeGroup.of true) c) p =
    scanStep G p c := by
  unfold Short.letter scanStep
  split
  · rw [run_of]
  · split
    · rw [run_of]
    · split <;> rw [run_inv_of] <;> rfl

theorem run_list (l : List Char) (p : V × ℤ) :
    run G (l.map (Short.letter (FreeGroup.of false) (FreeGroup.of true))).prod p =
    l.foldl (scanStep G) p := by
  induction l generalizing p with
  | nil => rw [List.map_nil,List.prod_nil,run_one,List.foldl_nil]
  | cons c l ih =>
    rw [List.map_cons,List.prod_cons,run_mul,run_letter,ih,List.foldl_cons]

theorem run_parse (s : String) (p : V × ℤ) :
    run G (parse s) p = s.toList.foldl (scanStep G) p :=
  run_list G s.toList p

def fiveCopies (s : String) :=
  s.toList ++ s.toList ++ s.toList ++ s.toList ++ s.toList

theorem run_fifth (s : String) (p : V × ℤ) :
    run G ((parse s)^5) p = (fiveCopies s).foldl (scanStep G) p := by
  simp only [pow_succ,pow_zero,one_mul,run_mul,run_parse,fiveCopies,List.foldl_append]

theorem shift_run (w : F) (p : V × ℤ) (a : ℤ) :
    run G w (shift a p) = shift a (run G w p) := by
  induction w using FreeGroup.induction_on generalizing p with
  | one => rw [run_one, run_one]
  | of b =>
    rw [run_of]
    apply Prod.ext
    · rfl
    · change p.2 + a + G.weight b p.1 = p.2 + G.weight b p.1 + a
      omega
  | inv_of b _ =>
    rw [run_inv_of]
    apply Prod.ext
    · rfl
    · change p.2 + a - G.weight b ((G.step b).symm p.1) =
        p.2 - G.weight b ((G.step b).symm p.1) + a
      omega
  | mul u v hu hv => rw [run_mul, run_mul, hu, hv]

def bounded (B : ℤ) (w : F) : Prop :=
  ∀ v : V, ∃ d : ℤ, -B ≤ d ∧ d ≤ B ∧ run G w (v,0) = (v,d)

variable {G} {B C : ℤ} {u w : F}

theorem bounded.at_height (h : bounded G B w) (p : V × ℤ) :
    ∃ d : ℤ, -B ≤ d ∧ d ≤ B ∧ run G w p = shift d p := by
  obtain ⟨d,l,r,e⟩ := h p.1
  refine ⟨d,l,r,?_⟩
  have t := shift_run G w (p.1,0) p.2
  rw [e] at t
  simpa [shift,add_comm] using t

theorem bounded.inv (h : bounded G B w) : bounded G B w⁻¹ := by
  intro v
  obtain ⟨d,l,r,e⟩ := h v
  refine ⟨-d,by omega,by omega,?_⟩
  apply (run G w).injective
  rw [← run_mul,inv_mul_cancel,run_one]
  have t := shift_run G w (v,0) (-d)
  rw [e] at t
  simpa [shift] using t.symm

theorem bounded.conj (h : bounded G B w) (z : F) : bounded G B (cj w z) := by
  intro v
  obtain ⟨d,l,r,e⟩ := h.at_height (run G z⁻¹ (v,0))
  refine ⟨d,l,r,?_⟩
  rw [cj,run_mul,run_mul,e,shift_run,← run_mul,inv_mul_cancel,run_one]
  simp [shift]

theorem bounded.mul (a : bounded G B u) (b : bounded G C w) :
    bounded G (B+C) (u*w) := by
  intro v
  obtain ⟨d,l,r,e⟩ := a v
  obtain ⟨f,s,t,g⟩ := b.at_height (v,d)
  exact ⟨d+f,by omega,by omega,by rw [run_mul,e,g]; rfl⟩

/-- The factor can use an arbitrary conjugator and either sign. -/
def factor (S : List String) (w : F) : Prop :=
  ∃ s ∈ S, ∃ z : F, w = cj ((parse s)^5) z ∨ w = cj ((parse s)^5)⁻¹ z

theorem bounded_product {S : List String}
    (check : ∀ s ∈ S, bounded G B ((parse s)^5))
    (l : List F) (hl : ∀ g ∈ l, factor S g) :
    bounded G ((l.length : ℤ) * B) l.prod := by
  induction l with
  | nil =>
    intro v
    exact ⟨0, by simp, by simp, by rw [List.prod_nil,run_one]⟩
  | cons g l ih =>
    obtain ⟨s,hs,z,e⟩ := hl g (by simp)
    have hg : bounded G B g := by
      rcases e with rfl | rfl
      · exact (check s hs).conj z
      · exact (check s hs).inv.conj z
    have t := ih (fun u h => hl u (List.mem_cons_of_mem _ h))
    rw [List.prod_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact hg.mul t

def integral (G : Graph V) (v : V) (w : F) : ℤ := (run G w (v,0)).2

/-- At each start vertex the integral of a product is bounded in absolute value. -/
theorem integral_bounds {S : List String} (v : V)
    (check : ∀ s ∈ S, bounded G B ((parse s)^5))
    (l : List F) (hl : ∀ g ∈ l, factor S g) :
    -((l.length : ℤ)*B) ≤ integral G v l.prod ∧
    integral G v l.prod ≤ (l.length : ℤ)*B := by
  obtain ⟨d,a,b,e⟩ := bounded_product check l hl v
  unfold integral
  rw [e]
  exact ⟨a,b⟩

/-- A numerical lower bound also holds when the integral is specified only
modulo a positive integer. The integer interval from -N*B to N*B cannot
contain any representative of the target residue. -/
theorem width_mod {S : List String} {M t : ℤ} {N : ℕ} (v : V)
    (check : ∀ s ∈ S, bounded G B ((parse s)^5))
    (nonneg : 0 ≤ B) (gap : (N : ℤ)*B < t) (half : 2*t ≤ M)
    (l : List F) (hl : ∀ g ∈ l, factor S g)
    (he : ∃ k : ℤ, integral G v l.prod = t + k*M) :
    N < l.length := by
  by_contra hn
  have sm : (l.length : ℤ) ≤ N := by omega
  have h0 := mul_le_mul_of_nonneg_right (show (0:ℤ) ≤ N by omega) nonneg
  have h1 := mul_le_mul_of_nonneg_right sm nonneg
  obtain ⟨l0,l1⟩ := integral_bounds v check l hl
  obtain ⟨k,hk⟩ := he
  have hm : 0 ≤ M := by rw [zero_mul] at h0; omega
  by_cases a : k < 0
  · have e := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) hm
    rw [neg_one_mul] at e
    omega
  · have e := mul_nonneg (show 0 ≤ k by omega) hm
    omega

/-- These are exactly the loop and target-integral tests needed from
the external finite certificate. -/
structure Witness (G : Graph V) (o : V) : Prop where
  loops : ∀ s ∈ roots, bounded G 1480 ((parse s)^5)
  target : integral G o (parse letters100) = 194119

theorem witness_of_scan (o : V)
    (loops : ∀ s ∈ roots, ∀ v : V, ∃ d : ℤ,
      -1480 ≤ d ∧ d ≤ 1480 ∧
      (fiveCopies s).foldl (scanStep G) (v,0) = (v,d))
    (target : letters100.toList.foldl (scanStep G) (o,0) = (o,194119)) :
    Witness G o := by
  constructor
  · intro s hs v
    obtain ⟨d,a,b,e⟩ := loops s hs v
    exact ⟨d,a,b,by rw [run_fifth,e]⟩
  · unfold integral
    rw [run_parse,target]

theorem width132_mod {o : V} (h : Witness G o) (l : List F)
    (hl : ∀ g ∈ l, factor roots g)
    (he : ∃ k : ℤ, integral G o l.prod = integral G o oneTarget + k * 390625) :
    132 ≤ l.length := by
  rw [← parse_target,h.target] at he
  exact width_mod (N := 131) (M := 390625) (t := 194119) o h.loops
    (by decide) (by decide) (by decide) l hl he

theorem width132 {o : V} (h : Witness G o) (l : List F)
    (hl : ∀ g ∈ l, factor roots g) (he : l.prod = oneTarget) :
    132 ≤ l.length := by
  apply width132_mod h l hl
  exact ⟨0,by rw [he,zero_mul,add_zero]⟩

end Burnside.WidthBound

#print axioms Burnside.WidthBound.width132_mod
#print axioms Burnside.WidthBound.width132

#print axioms Burnside.WidthBound.witness_of_scan
