-- Burnside5/Directions/BoundaryReduction.lean
import Std

/-! Conditional reduction of the length-24 problem.  The finite elimination
tables, three translated exclusion tests, degree-five tensor equations
and width-independent plane restrictions enter as explicit hypotheses.
Lean proves line-mass extraction, support, padding, the two-anchor
contradiction for inserted pairs, and the final combinatorial assembly. -/
namespace Burnside.BoundaryReduction
abbrev K := Fin 5

structure Site where
  slope : K
  a : K
  b : K
  c : K
  deriving DecidableEq

abbrev Profile := List Site
def onLine (r : Profile) (p : K) := r.filter (fun t => t.slope == p)
def size (r : Profile) (p : K) := (onLine r p).length
def Full (r : Profile) := ∀ p : K, 0 < size r p
def Missing (r : Profile) (m : K) :=
  size r m = 0 ∧ ∀ p : K, p ≠ m → 0 < size r p
def Split (r : Profile) :=
  ∃ x ∈ r, ∃ y ∈ r, x.slope = y.slope ∧ x ≠ y
def large (r : Profile) (p : K) : Profile :=
  if 4 ≤ size r p then onLine r p else []

theorem onLine_pos {r : Profile} {p : K} :
    0 < size r p ↔ ∃ x ∈ r, x.slope = p := by
  simp [size, onLine, List.length_pos_iff_exists_mem]

theorem size_add (t : Site) (r : Profile) (p : K) :
    size (t :: r) p = size r p + if t.slope = p then 1 else 0 := by
  by_cases h : t.slope = p <;> simp [size, onLine, h]

theorem count_all (r : Profile) :
    size r 0 + size r 1 + size r 2 + size r 3 + size r 4 = r.length := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    have cases5 : ∀ p : K, p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 := by decide
    simp only [size_add, List.length_cons]
    rcases cases5 t.slope with h|h|h|h|h <;> simp [h] <;> omega

/-- Among four occupied directions with at most twelve roots, two must
    have multiplicity at most three. -/
theorem anchors {r : Profile} {m : K} (hm : Missing r m) (bound : r.length ≤ 12) :
    ∃ p q : K, p ≠ q ∧ (0 < size r p ∧ size r p ≤ 3) ∧
                        (0 < size r q ∧ size r q ≤ 3) := by
  have sums := count_all r
  have two (i j k l : K)
     (d1 : i ≠ j) (d2 : i ≠ k) (d3 : i ≠ l)
     (d4 : j ≠ k) (d5 : j ≠ l) (d6 : k ≠ l)
     (a : 0 < size r i) (b : 0 < size r j)
     (c : 0 < size r k) (d : 0 < size r l)
     (s : size r i + size r j + size r k + size r l ≤ 12) :
    ∃ p q : K, p ≠ q ∧ (0 < size r p ∧ size r p ≤ 3) ∧
                        (0 < size r q ∧ size r q ≤ 3) := by
    by_cases h : size r i ≤ 3
    · by_cases t : size r j ≤ 3
      · exact ⟨i,j,d1,⟨a,h⟩,b,t⟩
      by_cases u : size r k ≤ 3
      · exact ⟨i,k,d2,⟨a,h⟩,c,u⟩
      exact ⟨i,l,d3,⟨a,h⟩,d,by omega⟩
    by_cases t : size r j ≤ 3
    · by_cases u : size r k ≤ 3
      · exact ⟨j,k,d4,⟨b,t⟩,c,u⟩
      exact ⟨j,l,d5,⟨b,t⟩,d,by omega⟩
    exact ⟨k,l,d6,⟨c,by omega⟩,d,by omega⟩
  have cases5 : ∀ p : K, p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 := by decide
  rcases cases5 m with h|h|h|h|h <;> subst m
  · apply two 1 2 3 4 <;> first | decide | exact hm.2 _ (by decide) | omega
  · apply two 0 2 3 4 <;> first | decide | exact hm.2 _ (by decide) | omega
  · apply two 0 1 3 4 <;> first | decide | exact hm.2 _ (by decide) | omega
  · apply two 0 1 2 4 <;> first | decide | exact hm.2 _ (by decide) | omega
  · apply two 0 1 2 3 <;> first | decide | exact hm.2 _ (by decide) | omega

/-- Only associativity and the cancellation law are used for products.
    The site map omits the zero vector and the horizontal line.
    Its invariance under inversion and squaring models normalization
    through weight three. -/
structure Data (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  cancel : ∀ x y, mul x (mul (inv x) y) = y
  x : G → K
  y : G → K
  site : G → Option Site
  none_iff : ∀ t, site t = none ↔ y t = 0
  slope_eq : ∀ t s, site t = some s → x t = s.slope * y t
  inv_site : ∀ t, site (inv t) = site t
  sq_site : ∀ t, site (mul t t) = site t
  probe : ∀ p a, ∃ v, site v = some ⟨p,a,0,0⟩

namespace Data
variable {G : Type} (D : Data G)
def fifth (g : G) := D.mul g (D.mul g (D.mul g (D.mul g g)))
def value : List G → G
  | [] => D.one
  | g :: gs => D.mul (D.fifth g) (value gs)
def profile (xs : List G) := xs.filterMap D.site

theorem cancel_fifth (g h : G) :
    D.mul (D.fifth g) (D.mul (D.fifth (D.inv g)) h) = h := by
  simp only [fifth, D.assoc, D.cancel]

theorem double_step (g : G) (l : List G) :
    D.value (D.mul g g :: D.inv g :: l) = D.value (g :: l) := by
  simp only [value, fifth, D.assoc, D.cancel]

theorem grow (l : List G) (pos : 0 < (D.profile l).length) :
    ∃ t : List G, D.value t = D.value l ∧
      (D.profile t).length = (D.profile l).length + 1 ∧
      ∀ s, s ∈ D.profile t ↔ s ∈ D.profile l := by
  induction l with
  | nil => simp [profile] at pos
  | cons g l ih =>
    cases hg : D.site g with
    | none =>
      simp only [profile, List.filterMap_cons, hg] at pos
      obtain ⟨t, ht, hlen, hmem⟩ := ih pos
      refine ⟨g :: t, ?_, ?_, ?_⟩
      · simp [value, ht]
      · simpa [profile,hg] using hlen
      · simpa [profile,hg] using hmem
    | some a =>
      refine ⟨D.mul g g :: D.inv g :: l,D.double_step g l,?_,?_⟩
      · simp [profile,D.sq_site,D.inv_site,hg]
      · simp [profile,D.sq_site,D.inv_site,hg]

theorem pad (l : List G) (pos : 0 < (D.profile l).length) (k : Nat) :
    ∃ t : List G, D.value t = D.value l ∧
      (D.profile t).length = (D.profile l).length + k ∧
      ∀ s, s ∈ D.profile t ↔ s ∈ D.profile l := by
  induction k with
  | zero => exact ⟨l,rfl,rfl,fun _ => Iff.rfl⟩
  | succ k ih =>
    obtain ⟨t,ht,hl,hm⟩ := ih
    obtain ⟨u,hu,hlen,hmem⟩ := D.grow t (by omega)
    exact ⟨u,hu.trans ht,by omega,fun s => (hmem s).trans (hm s)⟩


theorem insertPair (t : List G) (p a : K) :
    ∃ ys, D.value ys = D.value t ∧
      D.profile ys = ⟨p,a,0,0⟩ :: ⟨p,a,0,0⟩ :: D.profile t := by
  obtain ⟨v,hv⟩ := D.probe p a
  exact ⟨v :: D.inv v :: t, by simp only [value, D.cancel_fifth],
    by simp [profile, D.inv_site, hv]⟩
end Data

/-- A shear is selected using only the blocks of size at least four.
    At fixed shear and slope the transformed quadratic digit, divided
    by the new second coordinate, is a unit multiple plus an offset. -/
structure Frame where
  select : (K → Profile) → K
  unit : K → K → K
  offset : K → K → K
  nonzero : ∀ j p, unit j p ≠ 0

def Frame.digit (F : Frame) (j : K) (s : Site) :=
  F.unit j s.slope * s.a + F.offset j s.slope

/-- For a fixed shear, the span of the two conjugation parameters
    consists of affine functions of the original slope. -/
def Plane (F : Frame) (r : Profile) :=
  ∃ u v : K, ∀ t ∈ r, size r t.slope ≤ 3 →
    F.digit (F.select (large r)) t = t.slope * v - u

private theorem diff : ∀ x y u w : K, x-u=y-w → x-y=u-w := by decide
private theorem contrast : ∀ p q v z : K, p ≠ q → p*v-p*z=q*v-q*z → v=z := by decide
private theorem shiftCancel : ∀ x u w : K, x-u=x-w → u=w := by decide
private theorem unitCancel : ∀ x d a b : K, x ≠ 0 → x*a+d=x*b+d → a=b := by decide

private theorem unique (p q v z u w : K) (hp : p ≠ q)
    (e : p*v-u=p*z-w) (f : q*v-u=q*z-w) : u=w ∧ v=z := by
  have t := contrast p q v z hp ((diff _ _ _ _ e).trans (diff _ _ _ _ f).symm)
  subst z
  exact ⟨shiftCancel _ _ _ e,rfl⟩

def addPair (r : Profile) (m a : K) : Profile :=
  ⟨m,a,0,0⟩ :: ⟨m,a,0,0⟩ :: r

theorem pair_size (r : Profile) (m a p : K) :
    size (addPair r m a) p = size r p + if m=p then 2 else 0 := by
  by_cases h : m = p <;> simp [addPair,size_add,h]

theorem same_frame {r : Profile} {m : K} (hm : Missing r m) (a : K) :
    large (addPair r m a) = large r := by
  funext p
  by_cases h : m = p
  · subst p
    simp [large,pair_size,hm.1]
  · simp [large,size_add,h,addPair,onLine]

theorem new_full {r : Profile} {m : K} (hm : Missing r m) (a : K) :
    Full (addPair r m a) := by
  intro p
  rw [pair_size]
  by_cases h : p = m
  · subst p; simp
  · have := hm.2 p h
    omega

/-- Two original small blocks pin down the digit on the inserted line. -/
theorem forcing (F : Frame) {r : Profile} {m a b : K}
    (hm : Missing r m) (bound : r.length ≤ 12)
    (h : Plane F (addPair r m a)) (k : Plane F (addPair r m b)) : a = b := by
  obtain ⟨p,q,hpq,⟨hp,sp⟩,hq,sq⟩ := anchors hm bound
  obtain ⟨x,hx,rfl⟩ := onLine_pos.mp hp
  obtain ⟨y,hy,rfl⟩ := onLine_pos.mp hq
  obtain ⟨u,v,hu⟩ := h
  obtain ⟨w,z,hw⟩ := k
  rw [same_frame hm] at hu hw
  have agree (t : Site) (ht : t ∈ r) (htp : 0 < size r t.slope)
       (hts : size r t.slope ≤ 3) : t.slope * v - u = t.slope * z - w := by
    have ne : m ≠ t.slope := by intro he; rw [← he,hm.1] at htp; omega
    exact (hu t (by simp [addPair,ht]) (by simp [pair_size,ne,hts])).symm.trans
      (hw t (by simp [addPair,ht]) (by simp [pair_size,ne,hts]))
  obtain ⟨rfl,rfl⟩ := unique _ _ _ _ _ _ hpq (agree x hx hp sp) (agree y hy hq sq)
  have ex := hu ⟨m,a,0,0⟩ (by simp [addPair]) (by simp [pair_size,hm.1])
  have ey := hw ⟨m,b,0,0⟩ (by simp [addPair]) (by simp [pair_size,hm.1])
  exact unitCancel _ _ a b (F.nonzero _ m) (ex.trans ey.symm)

variable {G : Type} (D : Data G) (Z : G) (F : Frame)
/-- Width-independent input from the plane calculations. -/
def PlaneRestrictions :=
  ∀ l, D.value l = Z → Full (D.profile l) → (D.profile l).length = 14 →
    Split (D.profile l) → Plane F (D.profile l)

theorem no_short_split (plane : PlaneRestrictions D Z F) (l : List G)
    (hz : D.value l = Z) (m : K) (hm : Missing (D.profile l) m)
    (bound : (D.profile l).length ≤ 12) : ¬ Split (D.profile l) := by
  rintro ⟨x,hx,y,hy,hs,ne⟩
  have pos := List.length_pos_iff_exists_mem.mpr (Exists.intro x hx)
  obtain ⟨t,ht,hl,mem⟩ := D.pad l pos (12 - (D.profile l).length)
  have h12 : (D.profile t).length = 12 := by omega
  have pres (p : K) : 0 < size (D.profile t) p ↔ 0 < size (D.profile l) p := by
    simp only [onLine_pos,mem]
  have miss : Missing (D.profile t) m := by
    refine ⟨?_,fun p hp => (pres p).mpr (hm.2 p hp)⟩
    have := pres m
    have := hm.1
    omega
  have allPairs (a : K) : Plane F (addPair (D.profile t) m a) := by
    obtain ⟨u,hu,hp⟩ := D.insertPair t m a
    change D.profile u = addPair (D.profile t) m a at hp
    have full := new_full miss a
    rw [← hp] at full ⊢
    apply plane u ((hu.trans ht).trans hz) full
    · simp [hp,addPair,h12]
    · rw [hp]
      exact ⟨x,by simp [addPair,mem,hx],y,by simp [addPair,mem,hy],hs,ne⟩
  have absurd := forcing F miss (by omega) (allPairs 0) (allPairs 1)
  exact (by decide : (0 : K) ≠ 1) absurd


namespace Data
def isH (g : G) : Bool := decide (D.y g = 0 ∧ D.x g ≠ 0)
def isZero (g : G) : Bool := decide (D.y g = 0 ∧ D.x g = 0)
def nH (l : List G) := l.countP D.isH
def n0 (l : List G) := l.countP D.isZero

theorem partition (l : List G) : (D.profile l).length + D.nH l + D.n0 l = l.length := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [profile,nH,n0] at ih
    simp only [profile,nH,n0,List.filterMap_cons,List.countP_cons,List.length_cons]
    cases hg : D.site g with
    | none =>
      have hy := (D.none_iff g).mp hg
      by_cases hx : D.x g = 0 <;> simp [isH,isZero,hy,hx] <;> omega
    | some a =>
      have hy : D.y g ≠ 0 := by
        intro h
        have h' := (D.none_iff g).mpr h
        simp [hg] at h'
      simp [isH,isZero,hy]
      omega

def total (f : G → K) : List G → K
  | [] => 0
  | x :: xs => f x + total f xs

private theorem distributive : ∀ a b c d : K,
    (a+b)-(c+d)=(a-c)+(b-d) := by decide
private theorem delta : ∀ x y : K, x^5 - x*y^4 =
    if y=0 ∧ x≠0 then x else 0 := by decide
private theorem zero_diff : ∀ x : K, x-x=0 := by decide
private theorem add_zero : ∀ x : K, x+0=x := by decide

/-- Subtracting the coefficient of XYYYY from that of XXXXX extracts the
    horizontal mass because the only nonzero fourth power is one. -/
theorem h_mass (l : List G) :
    total (fun g => (D.x g)^5) l - total (fun g => D.x g * (D.y g)^4) l =
    total (fun g => if D.isH g then D.x g else 0) l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [total,distributive,delta,ih]
    simp [isH]

theorem h_at_most_one (l : List G) (few : D.nH l ≤ 1) :
    total (fun g => if D.isH g then D.x g else 0) l = 0 ↔ D.nH l = 0 := by
  induction l with
  | nil => simp [total,nH]
  | cons g l ih =>
    rw [show D.nH (g :: l) = D.nH l + if D.isH g then 1 else 0 from
         List.countP_cons] at few ⊢
    rw [total]
    have hi := ih (by omega)
    by_cases h : D.isH g = true
    · have h' := h
      simp only [isH,decide_eq_true_eq] at h'
      simp only [h,↓reduceIte] at few ⊢
      rw [hi.mpr (by omega), add_zero]
      simp [h'.2]
    · simp [h,hi]

theorem two_horizontal (l : List G)
    (tensor : total (fun g => (D.x g)^5) l = total (fun g => D.x g * (D.y g)^4) l)
    (pos : 0 < D.nH l) : 2 ≤ D.nH l := by
  have hm := D.h_mass l
  rw [tensor,zero_diff] at hm
  by_cases small : D.nH l ≤ 1
  · have := (D.h_at_most_one l small).mp hm.symm
    omega
  · omega
end Data

namespace Data

def coeff (j : Nat) (x y : K) := x^j * y^(5-j)
def Tensor (l : List G) :=
  ∀ j : Nat, j ≤ 5 → total (fun g => coeff j (D.x g) (D.y g)) l = 0

theorem h_tensor (l : List G) (ht : D.Tensor l) :
    total (fun g => (D.x g)^5) l = total (fun g => D.x g * (D.y g)^4) l := by
  have powerOne : ∀ a : K, a^1=a := by decide
  simpa [coeff,Fin.mul_one,powerOne] using (ht 5 (by decide)).trans (ht 1 (by decide)).symm

def contribution (p : K) (g : G) := if D.x g = p * D.y g then D.y g else 0

/-- The indicator of x=py times y is y⁵−y(x−py)⁴. -/
private theorem unpack : ∀ p x y : K, (if x=p*y then y else 0) =
    coeff 0 x y - (coeff 4 x y + p*(coeff 3 x y + p*(coeff 2 x y +
                  p*(coeff 1 x y + p*coeff 0 x y)))) := by decide

private theorem scale : ∀ p a b : K, p * (a+b)=p*a+p*b := by decide
private theorem interleave : ∀ a b c d : K, a+b+(c+d)=a+c+(b+d) := by decide

theorem sub_total (f h : G → K) (l : List G) :
    total (fun g => f g - h g) l = total f l - total h l := by
  induction l with
  | nil => rfl
  | cons g l ih => simp only [total,ih,distributive]

theorem lin_total (f h : G → K) (p : K) (l : List G) :
    total (fun g => f g + p*h g) l = total f l + p*total h l := by
  induction l with
  | nil => simp [total,Fin.mul_zero]
  | cons g l ih =>
    simp only [total,ih]
    rw [scale]
    exact interleave _ _ _ _

theorem line_mass (l : List G) (ht : D.Tensor l) (p : K) :
    total (D.contribution p) l = 0 := by
  have he : D.contribution p = fun g =>
      coeff 0 (D.x g) (D.y g) - (coeff 4 (D.x g) (D.y g) + p*(
      coeff 3 (D.x g) (D.y g) + p*(coeff 2 (D.x g) (D.y g) +
      p*(coeff 1 (D.x g) (D.y g) + p*coeff 0 (D.x g) (D.y g))))) :=
    funext fun _ => unpack _ _ _
  rw [he,sub_total,lin_total,lin_total,lin_total,lin_total]
  rw [ht 0 (by decide), ht 1 (by decide), ht 2 (by decide),
      ht 3 (by decide), ht 4 (by decide)]
  simp [Fin.mul_zero]

theorem at_most_one (l : List G) (p : K) (few : size (D.profile l) p ≤ 1) :
    total (D.contribution p) l = 0 ↔ size (D.profile l) p = 0 := by
  induction l with
  | nil => simp [total,size,profile,onLine]
  | cons g l ih =>
    rw [total]
    cases hg : D.site g with
    | none =>
      have hy := (D.none_iff g).mp hg
      rw [show D.profile (g::l) = D.profile l by simp [profile,hg]] at few ⊢
      simp [contribution,hy,ih few]
    | some s =>
      rw [show D.profile (g::l) = s :: D.profile l by simp [profile,hg],size_add] at few ⊢
      have hy : D.y g ≠ 0 := by
        intro h
        have h' := (D.none_iff g).mpr h
        simp [hg] at h'
      have line : ∀ b c e : K, e ≠ 0 → (b*e = c*e ↔ b=c) := by decide
      have key : D.contribution p g = if s.slope=p then D.y g else 0 := by
        simp [contribution,D.slope_eq g s hg,line _ _ _ hy]
      rw [key]
      have hi := ih (by omega)
      by_cases h : s.slope = p
      · simp only [h,↓reduceIte] at few ⊢
        rw [hi.mpr (by omega),Fin.add_zero]
        simp [hy]
      · simp [h,hi]

theorem two_at (l : List G) (ht : D.Tensor l) (p : K)
     (pos : 0 < size (D.profile l) p) : 2 ≤ size (D.profile l) p := by
  by_cases small : size (D.profile l) p ≤ 1
  · have := (D.at_most_one l p small).mp (D.line_mass l ht p)
    omega
  · omega

end Data


/-- The three allowed sets are the translated supports tested by the
    three degree-twelve certificates. The conditions say precisely that
    none of those tests permits the target. -/
structure DegreeTwelve : Prop where
  left : ∀ l, D.value l = Z → ∀ j : K,
    ¬ ∀ s ∈ D.profile l, s.slope+j=1 ∨ s.slope+j=4 ∨ s.slope+j=0
  right : ∀ l, D.value l = Z → ∀ j : K,
    ¬ ∀ s ∈ D.profile l, s.slope+j=1 ∨ s.slope+j=4 ∨ s.slope+j=3
  withoutH : ∀ l, D.value l = Z → D.nH l = 0 → ∀ j : K,
    ¬ ∀ s ∈ D.profile l, s.slope+j ≠ 0
  tensor : ∀ l, D.value l = Z → D.Tensor l

private theorem translate : ∀ m p : K, m ≠ p → ∃ j : K,
    (∀ z : K, z ≠ m → z ≠ p → z+j=1 ∨ z+j=4 ∨ z+j=0) ∨
    (∀ z : K, z ≠ m → z ≠ p → z+j=1 ∨ z+j=4 ∨ z+j=3) := by decide

private theorem toZero : ∀ m : K, ∃ j : K, ∀ z : K, z ≠ m → z+j ≠ 0 := by decide

/-- The support and two-horizontal conclusions have no width hypothesis. -/
theorem support (low : DegreeTwelve D Z) (l : List G) (hz : D.value l = Z) :
    Full (D.profile l) ∨ (∃ m, Missing (D.profile l) m ∧ 2 ≤ D.nH l) := by
  by_cases h : ∃ m, size (D.profile l) m = 0
  · obtain ⟨m,hm⟩ := h
    have exc (p : K) (hp : size (D.profile l) p = 0) (t : Site) (ht : t ∈ D.profile l) :
        t.slope ≠ p := by
      intro he
      have hh := onLine_pos.mpr (show ∃ x ∈ D.profile l, x.slope = p from ⟨t,ht,he⟩)
      omega
    refine Or.inr ⟨m,⟨hm,?_⟩,D.two_horizontal l (D.h_tensor l (low.tensor l hz)) ?_⟩
    · intro p hp
      by_cases hx : size (D.profile l) p = 0
      · obtain ⟨j,hj|hj⟩ := translate m p (Ne.symm hp)
        · exact False.elim (low.left l hz j (fun s hs =>
            hj s.slope (exc m hm s hs) (exc p hx s hs)))
        · exact False.elim (low.right l hz j (fun s hs =>
            hj s.slope (exc m hm s hs) (exc p hx s hs)))
      · omega
    · obtain ⟨j,hj⟩ := toZero m
      have hn : D.nH l ≠ 0 := fun hzero =>
        low.withoutH l hz hzero j (fun s hs => hj s.slope (exc m hm s hs))
      omega
  · left
    intro m
    have hn : size (D.profile l) m ≠ 0 := fun hx => h ⟨m,hx⟩
    omega



/-- Multiplicity partition with a zero for any absent slope. -/
def counts (r : Profile) := [size r 0,size r 1,size r 2,size r 3,size r 4]
def Shape (r : Profile) (ns : List Nat) := (counts r).Perm ns
def CommonShapes (r : Profile) :=
  Shape r [3,3,3,2,0] ∨ Shape r [4,3,3,2,0] ∨ Shape r [3,3,3,3,0]

private theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

theorem shape_length {r : Profile} {ns : List Nat} (h : Shape r ns) :
    r.length = ns.sum := by
  have e := count_all r
  have s := perm_sum h
  simp only [counts,List.sum_cons,List.sum_nil] at s
  omega

theorem member_bound (l : List G) (ht : D.Tensor l) {m : Nat}
    (mem : m ∈ counts (D.profile l)) (pos : 0 < m) : 2 ≤ m := by
  simp only [counts,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl <;> exact D.two_at l ht _ pos

def ThreeLarge (r : Profile) :=
  ∃ a b c d : Nat, Shape r [a,b,c,d,0] ∧ b ≤ a ∧ c ≤ b ∧ d ≤ c ∧ 3 ≤ c ∧ 0 < d

theorem common_shapes (l : List G) (ht : D.Tensor l) (large3 : ThreeLarge (D.profile l))
    (cap : (D.profile l).length ≤ 12) : CommonShapes (D.profile l) := by
  obtain ⟨a,b,c,d,hs,hb,hc,hd,h3,hpos⟩ := large3
  have h2 := member_bound D l ht (List.Perm.mem_iff hs |>.mpr
       (by simp : d ∈ [a,b,c,d,0])) hpos
  have hl := shape_length hs
  simp only [List.sum_cons,List.sum_nil] at hl
  have hb' : b = 3 := by omega
  have hc' : c = 3 := by omega
  subst b c
  have : (a = 3 ∧ d = 2) ∨ (a = 4 ∧ d = 2) ∨ (a = 3 ∧ d = 3) := by omega
  rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl hs
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr hs)


/-- The remaining inputs to Theorem 2. They are hypotheses, not
    assertions that the corresponding finite eliminations are formalized.
    The letter U denotes the earlier width-41 paper. -/
structure Eliminations : Prop where
  fullU : ∀ l, D.value l = Z → l.length ≤ 24 → Full (D.profile l) →
    Split (D.profile l) ∧ 14 ≤ (D.profile l).length ∧
    ((D.profile l).length = 14 →
      Shape (D.profile l) [6,2,2,2,2] ∨ Shape (D.profile l) [4,4,2,2,2])
  sextuple : ∀ l, D.value l = Z → l.length ≤ 24 → Full (D.profile l) →
    Split (D.profile l) → Shape (D.profile l) [6,2,2,2,2] → 11 ≤ D.nH l + D.n0 l
  quartets : ∀ l, D.value l = Z → l.length ≤ 24 → Full (D.profile l) →
    Split (D.profile l) → Shape (D.profile l) [4,4,2,2,2] → 11 ≤ D.nH l + D.n0 l
  commonU : ∀ l, D.value l = Z → l.length ≤ 24 → ∀ m, Missing (D.profile l) m →
    ¬ Split (D.profile l) → 12 ≤ D.nH l + D.n0 l ∧ ThreeLarge (D.profile l)
  horizontal : ∀ l, D.value l = Z → l.length ≤ 24 → ∀ m, Missing (D.profile l) m →
    ¬ Split (D.profile l) → CommonShapes (D.profile l) →
      10 ≤ D.nH l ∧ 13 ≤ D.nH l + D.n0 l
  specialized : ∀ l, D.value l = Z → l.length ≤ 24 → ∀ m, Missing (D.profile l) m →
    ¬ Split (D.profile l) → Shape (D.profile l) [3,3,3,2,0] →
      10 ≤ D.nH l → 13 ≤ D.nH l + D.n0 l → D.nH l ≤ 10
  final_test : ∀ l, D.value l = Z → l.length ≤ 24 → ∀ m, Missing (D.profile l) m →
    ¬ Split (D.profile l) → Shape (D.profile l) [3,3,3,2,0] →
      D.nH l = 10 → D.n0 l = 3 → False

theorem full_bound (E : Eliminations D Z) (l : List G) (hz : D.value l = Z)
    (w : l.length ≤ 24) (hf : Full (D.profile l)) :
    Split (D.profile l) ∧ 15 ≤ (D.profile l).length ∧ D.nH l + D.n0 l ≤ 9 := by
  obtain ⟨spl,h14,sh⟩ := E.fullU l hz w hf
  have partition := D.partition l
  have ne : (D.profile l).length ≠ 14 := by
    intro ht
    rcases sh ht with hs | hq
    · have := E.sextuple l hz w hf spl hs
      omega
    · have := E.quartets l hz w hf spl hq
      omega
  exact ⟨spl,by omega,by omega⟩

theorem missing_split (E : Eliminations D Z) (low : DegreeTwelve D Z)
    (l : List G) (hz : D.value l = Z) (w : l.length ≤ 24)
    (m : K) (hm : Missing (D.profile l) m) : Split (D.profile l) := by
  by_cases spl : Split (D.profile l)
  · exact spl
  obtain ⟨budget,three⟩ := E.commonU l hz w m hm spl
  have partition := D.partition l
  have options := common_shapes D l (low.tensor l hz) three (by omega)
  obtain ⟨h10,h13⟩ := E.horizontal l hz w m hm spl options
  have forced : Shape (D.profile l) [3,3,3,2,0] := by
    rcases options with h|h|h
    · exact h
    · have : (D.profile l).length = 12 := shape_length h
      omega
    · have : (D.profile l).length = 12 := shape_length h
      omega
  have n11 : (D.profile l).length = 11 := shape_length forced
  have h := E.specialized l hz w m hm spl forced h10 h13
  exact False.elim (E.final_test l hz w m hm spl forced (by omega) (by omega))

structure Conclusions (l : List G) : Prop where
  full : Full (D.profile l) → 15 ≤ (D.profile l).length ∧ D.nH l + D.n0 l ≤ 9
  missing : ∀ m, Missing (D.profile l) m → 13 ≤ (D.profile l).length ∧ 2 ≤ D.nH l
  nonhorizontal : 13 ≤ (D.profile l).length
  nonzero : 15 ≤ (D.profile l).length + D.nH l
  split : Split (D.profile l)

theorem theorem_two (low : DegreeTwelve D Z) (plane : PlaneRestrictions D Z F)
    (E : Eliminations D Z) (l : List G) (hz : D.value l = Z) (w : l.length ≤ 24) :
    Conclusions D l := by
  rcases support D Z low l hz with hf | ⟨m,hm,h2⟩
  · obtain ⟨spl,h15,h9⟩ := full_bound D Z E l hz w hf
    refine ⟨fun _ => ⟨h15,h9⟩,?_,by omega,by omega,spl⟩
    intro p hp
    have := hf p
    have := hp.1
    omega
  · have spl := missing_split D Z E low l hz w m hm
    have h13 : 13 ≤ (D.profile l).length := by
      by_cases small : (D.profile l).length ≤ 12
      · exact False.elim (no_short_split D Z F plane l hz m hm small spl)
      · omega
    refine ⟨?_,fun _ _ => ⟨h13,h2⟩,h13,by omega,spl⟩
    intro hf
    have := hf m
    have := hm.1
    omega

#print axioms Burnside.BoundaryReduction.Data.line_mass
#print axioms Burnside.BoundaryReduction.Data.two_at
#print axioms Burnside.BoundaryReduction.support
#print axioms Burnside.BoundaryReduction.no_short_split
#print axioms Burnside.BoundaryReduction.theorem_two
end Burnside.BoundaryReduction
