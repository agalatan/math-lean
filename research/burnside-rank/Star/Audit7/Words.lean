import StatementAndAdjacency
/-! Reduction of two-colour words in groups of exponent dividing five. -/
namespace Wheel125.Polygon
open BurnsideFrontier

abbrev W := List (Bool × ℕ)
def X : W := [(false,1)]
def Y : W := [(true,1)]

variable {G : Type*} [Group G]
def letter (x y : G) (c : Bool) : G := if c then y else x
def val (x y : G) : W → G
  | [] => 1
  | (c,i)::w => letter x y c ^ i * val x y w

def adjoin (c : Bool) (k : ℕ) : W → W
  | [] => [(c,k)]
  | (b,i)::w => if c=b then
      if (k+i)%5 = 0 then w else (c,(k+i)%5)::w
    else (c,k)::(b,i)::w

def nf : W → W
  | [] => []
  | (c,k)::w => adjoin c k (nf w)

def op : W → W
  | [] => []
  | (c,k)::w => op w ++ [(c,(4*k)%5)]

def rep (w : W) : ℕ → W
  | 0 => []
  | n+1 => w ++ rep w n

theorem mod5 (h : IsExponentFive G) (x : G) (k : ℕ) : x^(k%5) = x^k := by
  calc
    _ = x^(k%5) * (x^5)^(k/5) := by rw [h,one_pow,mul_one]
    _ = x^k := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

theorem val_adjoin (h : IsExponentFive G) (x y : G) (c : Bool) (k : ℕ) (w : W) :
    val x y (adjoin c k w) = letter x y c ^ k * val x y w := by
  match w with
  | [] => rfl
  | (b,i)::v =>
    by_cases q : c=b
    · subst b
      rw [adjoin,ite_eq_left rfl,val,← mul_assoc,← pow_add,← mod5 h _ (k+i)]
      split
      · rename_i e; rw [e,pow_zero,one_mul]
      · rfl
    · rw [adjoin,ite_eq_right q];rfl

theorem val_nf (h : IsExponentFive G) (x y : G) (w : W) :
    val x y (nf w) = val x y w := by
  induction w with
  | nil => rfl
  | cons a w ih => obtain ⟨c,k⟩ := a; rw [nf,val_adjoin h,ih,val]

theorem sound (h : IsExponentFive G) (x y : G) {u v : W}
    (e : nf u = nf v) : val x y u = val x y v := by
  rw [← val_nf h x y u,e,val_nf h]

@[simp] theorem app (x y : G) (u v : W) :
    val x y (u ++ v) = val x y u * val x y v := by
  induction u with
  | nil => simp [val]
  | cons a u ih =>
    obtain ⟨c,k⟩ := a
    simp only [List.cons_append,val,ih,mul_assoc]

theorem opp (h : IsExponentFive G) (x y : G) (w : W) :
    val x y (op w) = (val x y w)⁻¹ := by
  induction w with
  | nil => simp [op,val]
  | cons a w ih =>
    obtain ⟨c,k⟩ := a
    rw [op,app,ih,val,val,val,mul_one,mul_inv_rev,mod5 h]
    congr 1
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add,show 4*k+k=5*k by omega,pow_mul,h,one_pow]

@[simp] theorem repeatWord (x y : G) (w : W) (n : ℕ) :
    val x y (rep w n) = val x y w ^ n := by
  induction n with
  | zero => rw [rep,val,pow_zero]
  | succ n ih => rw [rep,app,ih,pow_succ']

def C : W := op X ++ Y ++ X
def L : W := X ++ Y ++ op X
def mark (i : ℕ) : W :=
  op (rep C i) ++ op (rep Y i) ++ L ++ (rep Y i ++ op Y) ++ rep C (i+1)

def V (x y : G) (i : ℕ) := val x y (mark i)

theorem literal (h : IsExponentFive G) (x y : G) (i : ℕ) :
    V x y i = ((x⁻¹*y*x)^i)⁻¹ * (y^i)⁻¹ * (x*y*x⁻¹) * (y^i*y⁻¹) * (x⁻¹*y*x)^(i+1) := by
  simp only [V,mark,C,L,app,opp h,repeatWord]
  simp [X,Y,val,letter]

def block (g q : W) := g ++ rep q 5 ++ op g
theorem val_block (h : IsExponentFive G) (x y : G) (g q : W) :
    val x y (block g q) = 1 := by
  rw [block,app,app,repeatWord,h,opp h,mul_one,mul_inv_cancel]

def proofWord : List (W × W) → W
  | [] => []
  | (g,q)::t => block g q ++ proofWord t

theorem val_proof (h : IsExponentFive G) (x y : G) (t : List (W × W)) :
    val x y (proofWord t) = 1 := by
  induction t with
  | nil => rfl
  | cons a t ih => obtain ⟨g,q⟩ := a;rw [proofWord,app,val_block h,ih,one_mul]

#print axioms literal
#print axioms sound
#print axioms val_proof
end Wheel125.Polygon
