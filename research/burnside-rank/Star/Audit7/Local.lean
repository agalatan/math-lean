import Audit7.Words
/-! Fifth-power identities on two order-five generators. There is no global exponent assumption. -/
namespace Wheel125.Local
open Wheel125.Polygon

variable {G : Type*} [Group G]
def Five (x y : G) := ∀ c, letter x y c ^ 5 = 1

theorem rm5 (x : G) (h : x^5 = 1) (k : ℕ) : x^(k%5) = x^k := by
  calc
    _ = x^(k%5) * (x^5)^(k/5) := by rw [h,one_pow,mul_one]
    _ = x^k := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

theorem adjoin_ok (x y : G) (h : Five x y) (c : Bool) (k : ℕ) (w : W) :
    val x y (adjoin c k w) = letter x y c ^ k * val x y w := by
  match w with
  | [] => rfl
  | (b,i)::v =>
    by_cases q : c=b
    · subst b
      rw [adjoin,ite_eq_left rfl,val,← mul_assoc,← pow_add,← rm5 _ (h c) (k+i)]
      split
      · rename_i e; rw [e,pow_zero,one_mul]
      · rfl
    · rw [adjoin,ite_eq_right q];rfl

theorem nf_ok (x y : G) (h : Five x y) (w : W) :
    val x y (nf w) = val x y w := by
  induction w with
  | nil => rfl
  | cons a w ih => obtain ⟨c,k⟩ := a; rw [nf,adjoin_ok x y h,ih,val]

theorem local_sound (x y : G) (h : Five x y) {u v : W}
    (e : nf u = nf v) : val x y u = val x y v := by
  rw [← nf_ok x y h u,e,nf_ok x y h]

theorem op_ok (x y : G) (h : Five x y) (w : W) :
    val x y (op w) = (val x y w)⁻¹ := by
  induction w with
  | nil => simp [op,val]
  | cons a w ih =>
    obtain ⟨c,k⟩ := a
    rw [op,app,ih,val,val,val,mul_one,mul_inv_rev,rm5 _ (h c)]
    congr 1
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add,show 4*k+k=5*k by omega,pow_mul,h c,one_pow]


def table : List W :=
  [[(false,1),(true,1)],
   [(false,1),(true,4)],
   [(false,1),(false,1),(true,1)],
   [(false,1),(false,1),(true,4)],
   [(false,1),(true,1),(true,1)],
   [(false,1),(true,4),(true,4)],
   [(false,1),(false,1),(true,1),(true,1)],
   [(false,1),(false,1),(true,4),(true,4)],
   [(false,1),(true,1),(false,1),(true,4)],
   [(false,1),(true,1),(false,4),(true,1)],
   [(false,1),(true,1),(false,4),(true,4)],
   [(false,1),(false,1),(true,1),(false,1),(true,1)],
   [(false,1),(false,1),(true,1),(false,1),(true,4)],
   [(false,1),(false,1),(true,1),(false,4),(true,1)],
   [(false,1),(false,1),(true,1),(false,4),(true,4)],
   [(false,1),(false,1),(true,4),(false,1),(true,1)],
   [(false,1),(false,1),(true,4),(false,1),(true,4)],
   [(false,1),(true,1),(false,1),(true,4),(true,4)],
   [(false,1),(true,1),(true,1),(false,4),(true,1)],
   [(false,1),(true,1),(true,1),(false,4),(true,4)],
   [(false,1),(true,1),(false,4),(true,1),(true,1)],
   [(false,1),(false,1),(true,1),(false,1),(true,1),(true,1)],
   [(false,1),(false,1),(true,1),(false,1),(true,4),(true,4)],
   [(false,1),(false,1),(true,1),(true,1),(false,1),(true,4)],
   [(false,1),(false,1),(true,1),(true,1),(false,4),(true,1)],
   [(false,1),(false,1),(true,1),(true,1),(false,4),(true,4)],
   [(false,1),(false,1),(true,1),(false,4),(false,4),(true,4)],
   [(false,1),(false,1),(true,1),(false,4),(true,4),(true,4)],
   [(false,1),(false,1),(true,4),(false,1),(true,4),(true,4)],
   [(false,1),(true,1),(false,1),(true,1),(false,4),(true,4)],
   [(false,1),(false,1),(true,1),(false,1),(true,1),(false,4),(true,1)]]
def listed (i : ℕ) := table[i]?.getD []
def Laws (x y : G) := ∀ i, val x y (listed i) ^ 5 = 1

abbrev Factor := W × Bool × ℕ
def rel (s : Bool) (i : ℕ) : W := if s then op (listed i) else listed i
def certificate : List Factor → W
  | [] => []
  | (g,s,i)::t => block g (rel s i) ++ certificate t

theorem kills (x y : G) (h : Five x y) (l : Laws x y) (t : List Factor) :
    val x y (certificate t) = 1 := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨g,s,i⟩ := a
    have e : val x y (rel s i) ^ 5 = 1 := by
      cases s
      · exact l i
      · change val x y (op (listed i)) ^ 5 = 1
        rw [op_ok x y h,inv_pow,l i,inv_one]
    rw [certificate,app,ih,block,app,app,repeatWord,e,op_ok x y h,mul_one,mul_one,mul_inv_cancel]

theorem verify {x y : G} (hx : x^5 = 1) (hy : y^5 = 1) (l : Laws x y)
    (w : W) (t : List Factor) (e : nf (rep w 5) = nf (certificate t)) :
    val x y w ^ 5 = 1 := by
  have h : Five x y := by
    intro c
    cases c
    · exact hx
    · exact hy
  have p := local_sound x y h e
  rwa [repeatWord,kills x y h l] at p

#print axioms verify
end Wheel125.Local
