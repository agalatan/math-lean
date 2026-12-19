-- codex-2f29, paired plane norms. All results in this file are ring identities.
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing

namespace Paired
variable {R : Type*} [Ring R] [StarRing R]

def Left (a : R) : Prop := ∃ b, b*a = 1

def short (S : Set R) (b : R) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, b = u - v

def pairs (S : Set R) (Y : R) : Set R :=
  {z | ∃ u ∈ S, ∃ v ∈ S, z = u*Y*star v}

def blocks (S : Set R) (Y : R) : Set R :=
  {z | ∃ b, short S b ∧ z = b*Y*star b}

variable {X Y Z D : R} {S : Set R}

omit [StarRing R] in
/-- Transfer of a one-sided inverse. -/
theorem swap (a b : R) (h : Left (1-a*b)) : Left (1-b*a) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨1+b*c*a, ?_⟩
  calc
    _ = 1-b*a+b*(c*(1-a*b))*a := by noncomm_ring
    _ = 1 := by rw [hc,mul_one,sub_add_cancel]

theorem symm_bad (bad : ¬ Left (1-Z*X)) :
    ¬ Left (1-(Z + star Z - star Z * X * Z)*X) := by
  rintro ⟨v,hv⟩
  exact bad ⟨v*(1-star Z*X), by
    rw [mul_assoc, show (1-star Z*X)*(1-Z*X) = 1-(Z+star Z-star Z*X*Z)*X by
      noncomm_ring, hv]⟩

private theorem fixedBlock (hy : star Y = Y) {b : R} (h : b ∈ blocks S Y) :
    star b = b := by
  obtain ⟨q,_,rfl⟩ := h
  rw [star_mul,star_mul,star_star,hy,mul_assoc]

private theorem fixedList (hy : star Y = Y) {l : List R} (h : ∀ b ∈ l, b ∈ blocks S Y) :
    star l.sum = l.sum := by
  induction l with
  | nil => simp
  | cons a r ih =>
    rw [List.sum_cons,star_add,fixedBlock hy (h a (by simp)),
      ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))]

/-- A symmetric pivot admits a two-sided inverse even though failure is one-sided. -/
theorem pivot (hx : star X = X) (hd : star D = D) (ok : Left (1-D*X)) :
    ∃ V, V*(1-X*D) = 1 ∧ (1-X*D)*V = 1 ∧ star (V*X) = V*X := by
  obtain ⟨V,hv⟩ := swap _ _ ok
  obtain ⟨W,hw⟩ := ok
  have right : (1-X*D)*star W = 1 := by
    simpa only [star_mul,star_sub,star_one,hx,hd] using congrArg star hw
  have eq : V = star W := by
    calc
      V = V*((1-X*D)*star W) := by rw [right,mul_one]
      _ = star W := by rw [← mul_assoc,hv,one_mul]
  have rv : (1-X*D)*V = 1 := by rw [eq,right]
  have rev : (1-D*X)*star V = 1 := by
    simpa only [star_mul,star_sub,star_one,hx,hd] using congrArg star hv
  refine ⟨V,hv,rv,?_⟩
  rw [star_mul,hx]
  calc
    _ = V*(1-X*D)*X*star V := by rw [hv,one_mul]
    _ = V*X*((1-D*X)*star V) := by noncomm_ring
    _ = V*X := by rw [rev,mul_one]

/-- The last summand of a minimal obstruction can be read in the other corner. -/
theorem lastStep (b V : R) (hv : V*(1-X*D) = 1) (ok : Left (1-D*X))
    (bad : ¬ Left (1-(b*Y*star b + D)*X)) :
    ¬ Left (1-(star b*(V*X)*b)*Y) := by
  have vx : V*X*(1-D*X) = X := by
    calc
      _ = V*(1-X*D)*X := by noncomm_ring
      _ = X := by rw [hv,one_mul]
  intro good
  have aux := swap (star b*(V*X)) (b*Y) (by rwa [← mul_assoc])
  obtain ⟨p,hp⟩ := ok
  obtain ⟨q,hq⟩ := aux
  have fac : 1-(b*Y*star b + D)*X = (1-b*Y*(star b*(V*X)))*(1-D*X) := by
    rw [sub_mul,one_mul, mul_assoc (b*Y), mul_assoc (star b),vx]
    noncomm_ring
  exact bad ⟨p*q, by rw [fac,mul_assoc,← mul_assoc q,hq,one_mul,hp]⟩

/-- The selected norm may change by a unit conjugation, but keeps its star symmetry. -/
theorem compressList (hx : star X = X) (hy : star Y = Y) (sq : X*X = 0)
    (l : List R) (terms : ∀ a ∈ l, a ∈ blocks S Y) (bad : ¬ Left (1-l.sum*X)) :
    ∃ (r : List R) (b V : R), (∀ a ∈ r, a ∈ blocks S Y) ∧ short S b ∧
      star r.sum = r.sum ∧ V*(1-X*r.sum) = 1 ∧ (1-X*r.sum)*V = 1 ∧
      star (V*X) = V*X ∧ V*X*(1-X*r.sum) = V*X ∧
      ¬ Left (1-star b*(V*X)*b*Y) := by
  induction l with
  | nil => exact False.elim (bad ⟨1,by simp⟩)
  | cons a r ih =>
    have hr : ∀ q ∈ r, q ∈ blocks S Y := fun q h ↦ terms q (List.mem_cons_of_mem _ h)
    by_cases ok : Left (1-r.sum*X)
    · obtain ⟨b,hb,rfl⟩ := terms a (by simp)
      have hd := fixedList hy hr
      obtain ⟨V,hv,rv,sym⟩ := pivot hx hd ok
      refine ⟨r,b,V,hr,hb,hd,hv,rv,sym,?_,lastStep b V hv ok bad⟩
      rw [mul_assoc,mul_sub,mul_one,← mul_assoc X,sq,zero_mul,sub_zero]
    · exact ih hr ok

omit [StarRing R] in
private theorem toList {s : Set R} {z : R} (h : z ∈ AddSubmonoid.closure s) :
    ∃ l : List R, l.sum = z ∧ ∀ a ∈ l, a ∈ s := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx => exact ⟨[x],by simp,by simpa⟩
  | zero => exact ⟨[],by simp,by simp⟩
  | add x y _ _ ih ik =>
    obtain ⟨l,rfl,hl⟩ := ih
    obtain ⟨r,rfl,hr⟩ := ik
    exact ⟨l++r,List.sum_append,fun a ha ↦ (List.mem_append.mp ha).elim (hl a) (hr a)⟩

variable [CharP R 5]

omit [StarRing R] in
private theorem fiveAdd (a : R) : a+a+a+a+a = 0 := by
  have eq := congrArg (fun z : R ↦ z*a) (CharP.cast_eq_zero R 5)
  simp only [Nat.cast_ofNat,zero_mul] at eq
  calc
    _ = (5:R)*a := by noncomm_ring
    _ = 0 := eq

omit [StarRing R] in
private theorem minusMem (M : AddSubmonoid R) {a : R} (h : a ∈ M) : -a ∈ M := by
  rw [← eq_neg_of_add_eq_zero_left (fiveAdd a)]
  exact M.add_mem (M.add_mem (M.add_mem h h) h) h

/-- Polarize after sandwiching. Terms ending in Y or starting with Y disappear. -/
theorem polarize (hy : star Y = Y) (xy : X*Y = 0) (yx : Y*X = 0)
    (one : (1:R) ∈ S) (hz : star Z = Z) (p : Z ∈ AddSubmonoid.closure (pairs S Y)) :
    ∃ B ∈ AddSubmonoid.closure (blocks S Y), X*B*X = X*Z*X := by
  let M := AddSubmonoid.closure (blocks S Y)
  have both : ∃ W ∈ M, X*W*X = X*(Z+star Z)*X := by
    clear hz
    induction p using AddSubmonoid.closure_induction with
    | zero => exact ⟨0,M.zero_mem,by simp⟩
    | add x y _ _ ih ik =>
      obtain ⟨a,ma,ea⟩ := ih
      obtain ⟨b,mb,eb⟩ := ik
      refine ⟨a+b,M.add_mem ma mb,?_⟩
      rw [star_add,add_add_add_comm x y,mul_add,mul_add,add_mul,add_mul,ea,eb]
    | mem x hx =>
      obtain ⟨a,ha,b,hb,rfl⟩ := hx
      have bc (c d : R) (hc : c ∈ S) (hd : d ∈ S) : (c-d)*Y*star (c-d) ∈ M :=
        AddSubmonoid.subset_closure ⟨c-d,⟨c,hc,d,hd,rfl⟩,rfl⟩
      refine ⟨_,M.add_mem (M.add_mem (bc a 1 ha one) (bc b 1 hb one))
        (minusMem M (bc a b ha hb)),?_⟩
      simp only [star_mul,star_sub,star_star,star_one,hy,mul_add,add_mul,mul_neg,neg_mul,
        mul_sub,sub_mul,mul_one,one_mul,mul_assoc,yx,mul_zero]
      simp only [← mul_assoc,xy,zero_mul]
      noncomm_ring
  obtain ⟨W,hw,eq⟩ := both
  rw [hz,mul_add,add_mul] at eq
  refine ⟨_,M.add_mem (M.add_mem hw hw) hw,?_⟩
  simp only [mul_add,add_mul,eq]
  calc
    _ = X*Z*X+X*Z*X+X*Z*X+X*Z*X+X*Z*X+X*Z*X := by ac_rfl
    _ = X*Z*X := by rw [fiveAdd,zero_add]

omit [StarRing R] [CharP R 5] in
theorem sandwich {B : R} (eq : X*B*X = X*Z*X) (bad : ¬ Left (1-Z*X)) :
    ¬ Left (1-B*X) := by
  rintro ⟨q,hq⟩
  have e : X*(B-Z)*X = 0 := by rw [mul_sub,sub_mul,eq,sub_self]
  have t := swap B X ⟨q,hq⟩
  obtain ⟨p,hp⟩ := t
  apply bad
  apply swap X Z
  refine ⟨p*(1-X*(B-Z)), ?_⟩
  have fac' : (1-X*(B-Z))*(1-X*Z) = 1-X*B := by
    rw [sub_mul,one_mul,mul_sub,mul_one, ← mul_assoc, e, zero_mul]
    noncomm_ring
  rw [mul_assoc,fac',hp]

/-- In a star ring of characteristic five, compress a failure to one difference.
The span hypothesis says that the symmetric defect lies in the span of the
specified pairs. For group elements representing plane cosets this is R Y R. -/
theorem compress (hx : star X = X) (hy : star Y = Y) (sq : X*X = 0)
    (xy : X*Y = 0) (yx : Y*X = 0) (one : (1:R) ∈ S)
    (p : Z + star Z - star Z * X * Z ∈ AddSubmonoid.closure (pairs S Y))
    (bad : ¬ Left (1-Z*X)) :
    ∃ (r : List R) (b V : R), (∀ a ∈ r, a ∈ blocks S Y) ∧ short S b ∧
      star r.sum = r.sum ∧ V*(1-X*r.sum) = 1 ∧ (1-X*r.sum)*V = 1 ∧
      star (V*X) = V*X ∧ V*X*(1-X*r.sum) = V*X ∧
      ¬ Left (1-star b*(V*X)*b*Y) := by
  have fixed : star (Z + star Z - star Z * X * Z) = Z + star Z - star Z * X * Z := by
    simp only [star_sub,star_add,star_mul,star_star,hx,mul_assoc,add_comm]
  obtain ⟨B,hB,e⟩ := polarize hy xy yx one fixed p
  obtain ⟨l,rfl,hl⟩ := toList hB
  exact compressList hx hy sq l hl (sandwich e (symm_bad bad))

omit [StarRing R] [CharP R 5] in
/-- If the plane sandwich defines a trace t, this transfers a left inverse
of its defect to the larger ring. No direct finiteness of the ring is used. -/
theorem plane {A t : R} (e : Y*A*Y = t*Y) (bad : ¬ Left (1-A*Y)) :
    ¬ Left (1-t) := by
  rintro ⟨q,hq⟩
  apply bad
  refine ⟨1 + A*q*Y, ?_⟩
  have aux : Y*(1-A*Y) = (1-t)*Y := by
    rw [mul_sub,mul_one,← mul_assoc,e,sub_mul,one_mul]
  rw [add_mul,one_mul,mul_assoc,aux,← mul_assoc, mul_assoc A q,hq,mul_one,sub_add_cancel]

/-- If a single g works after arbitrary left multiplication, the
multiplier can be symmetrized without a variable conjugating unit. -/
theorem linear_test (hx : star X = X) (hy : star Y = Y) (a g : R)
    (bad : ¬ Left (1-a*X*g*Y)) :
    ∃ c : R, star (c*X*g + star g*X*star c) = c*X*g + star g*X*star c ∧
      ¬ Left (1-(c*X*g + star g*X*star c)*Y) := by
  let z := a*X*g
  let b := star z*Y*a
  let c := a-(b+b+b)
  have e : b*X*g = star z*Y*z := by unfold b z; simp only [mul_assoc]
  have h : star g*X*star b = star z*Y*z := by
    simpa only [star_mul,star_star,hx,hy,mul_assoc] using congrArg star e
  have eq : c*X*g + star g*X*star c = z + star z - star z*Y*z := by
    have d : star g*X*star a = star z := by simp only [z,star_mul,hx,mul_assoc]
    simp only [c,star_sub,star_add,sub_mul,add_mul,mul_sub,mul_add,e,h,d]
    calc
      _ = z+star z-star z*Y*z - (star z*Y*z+star z*Y*z+star z*Y*z+
            star z*Y*z+star z*Y*z) := by unfold z; noncomm_ring
      _ = _ := by rw [fiveAdd,sub_zero]
  refine ⟨c,?_,?_⟩
  · simp only [star_add,star_mul,hx,star_star,mul_assoc,add_comm]
  · rw [eq]
    exact symm_bad bad

omit [CharP R 5] in
/-- A fixed second difference of a commuting group element with a cyclic norm. -/
theorem second_difference (N w : R) (hn : star N = N) (nsq : N*N = 0)
    (hw : Commute w N) (ly : N*Y = 0) (ry : Y*N = 0) :
    let A := N*(w+star w-1-1)
    star A = A ∧ A*A = 0 ∧ A*Y = 0 ∧ Y*A = 0 := by
  have rev : Commute (star w) N := by
    have e := congrArg star hw.eq
    rw [star_mul,star_mul,hn] at e
    exact e.symm
  have comm : (w+star w-1-1)*N = N*(w+star w-1-1) := by
    simp only [sub_mul,one_mul,mul_sub,mul_one,add_mul,mul_add,hw.eq,rev.eq]
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [star_mul,hn,star_sub,star_sub,star_add,star_star,star_one,add_comm (star w),comm]
  · rw [mul_assoc, ← mul_assoc (w+star w-1-1),comm,← mul_assoc,← mul_assoc,nsq,
      zero_mul,zero_mul]
  · rw [← comm,mul_assoc,ly,mul_zero]
  · rw [← mul_assoc,ry,zero_mul]

#print axioms compress
#print axioms plane
#print axioms linear_test
#print axioms second_difference
end Paired
