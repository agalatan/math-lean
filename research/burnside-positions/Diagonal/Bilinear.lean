-- codex-2f29. An invariant bilinear form controls the entire fifth-power test.
import FlipResidual
import Mathlib.Tactic.Abel

namespace Burnside5.Burnside.Cycles
open Subgroup Free
noncomputable section
variable {G V : Type} [Group G] [AddCommGroup V] [DistribMulAction G V]

structure Pairing (G V : Type) [Group G] [AddCommGroup V] [DistribMulAction G V] where
  two : ∀ v : V, v + v = 0
  c : V → V → Bit
  left : ∀ u v w, c (u + v) w = c u w + c v w
  right : ∀ u v w, c u (v + w) = c u v + c u w
  inv : ∀ (g : G) u v, c (g • u) (g • v) = c u v

private theorem bit2 (b : Bit) : b + b = 0 := by revert b; decide

variable (q : Pairing G V)

@[simp]
theorem pairL0 (w : V) : q.c 0 w = 0 := by
  simpa only [zero_add, bit2] using q.left 0 0 w

@[simp]
theorem pairR0 (w : V) : q.c w 0 = 0 := by
  simpa only [zero_add, bit2] using q.right w 0 0

@[ext] structure Cover (q : Pairing G V) where
  g : G
  v : V
  e : Bit

instance : One (Cover q) := ⟨⟨1,0,0⟩⟩
instance : Mul (Cover q) :=
  ⟨fun x y => ⟨x.g*y.g, x.v + x.g • y.v, x.e + y.e + q.c x.v (x.g • y.v)⟩⟩
instance : Inv (Cover q) := ⟨fun x => ⟨x.g⁻¹, x.g⁻¹ • x.v, x.e + q.c x.v x.v⟩⟩
private theorem prodE (x y : Cover q) : x*y =
    ⟨x.g*y.g, x.v + x.g • y.v, x.e + y.e + q.c x.v (x.g • y.v)⟩ := rfl
private theorem oneE : (1 : Cover q) = ⟨1,0,0⟩ := rfl
private theorem invE (x : Cover q) : x⁻¹ =
    ⟨x.g⁻¹, x.g⁻¹ • x.v, x.e + q.c x.v x.v⟩ := rfl

instance : Group (Cover q) where
  one_mul := by intro x; simp [prodE,oneE]
  mul_one := by intro x; simp [prodE,oneE]
  mul_assoc := by
    intro x y z
    simp only [prodE,mul_assoc, mul_smul, smul_add, q.left, q.right, q.inv, add_assoc]
    congr 1
    abel
  inv_mul_cancel := by
    intro x
    simp only [invE, oneE,prodE,inv_mul_cancel, q.two, q.inv, Cover.mk.injEq, true_and]
    rw [add_right_comm x.e, bit2, zero_add, bit2]

def norm5 (g : G) (v : V) : V :=
  v + g • v + g^2 • v + g^3 • v + g^4 • v

def charge (g : G) (v : V) : Bit := q.c v (g^2 • v) + q.c v (g^4 • v)

private theorem pairs (s a b c d : Bit) :
    (((s+s+a)+s+(b+a))+s+(c+b+a))+s+(d+c+b+a) = s+(b+d) := by
  revert s a b c d
  decide

theorem coverFifth (law : Five G) (x : Cover q) :
    x^5 = ⟨1,norm5 x.g x.v,x.e + charge q x.g x.v⟩ := by
  have prod (u v : Cover q) : u*v =
      ⟨u.g*v.g,u.v+u.g • v.v,u.e+v.e+q.c u.v (u.g • v.v)⟩ := rfl
  rw [show (5:ℕ) = 4+1 from rfl, pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
  simp only [prod, norm5, charge, pow_succ, pow_zero, one_mul, q.left,
    mul_smul, q.inv, Cover.mk.injEq]
  exact ⟨by simpa only [pow_succ,pow_zero,one_mul] using law x.g, trivial, pairs _ _ _ _ _⟩


def mask (x : Cover q) : V := norm5 x.g x.v

theorem coverTen (law : Five G) (x : Cover q) :
    (x^5)^2 = 1 ↔ q.c (mask q x) (mask q x) = 0 := by
  rw [coverFifth q law, sq, prodE, oneE]
  simp only [one_smul, one_mul, q.two, bit2, zero_add, Cover.mk.injEq, true_and, mask]

theorem coverComm (law : Five G) (x y : Cover q) :
    Commute (x^5) (y^5) ↔ q.c (mask q x) (mask q y) = q.c (mask q y) (mask q x) := by
  rw [commute_iff_eq, coverFifth q law, coverFifth q law, prodE, prodE]
  simp only [one_smul, Cover.mk.injEq, true_and, mask]
  rw [add_comm (norm5 x.g x.v), add_comm (x.e + _), add_right_inj]
  simp

def sign : Cover q := ⟨1,0,1⟩

theorem signCentral (x : Cover q) : Commute (sign q) x := by
  simp [commute_iff_eq, sign, prodE, add_comm]

theorem signNontrivial : sign q ≠ 1 := by
  simp [sign, oneE]

theorem signTwo : (sign q)^2 = 1 := by
  simp only [sq,sign,prodE,oneE,one_mul,one_smul,zero_add,pairL0,bit2]

theorem alwaysTwenty (law : Five G) (x : Cover q) : x^20 = 1 := by
  rw [show (20:ℕ) = 5*2*2 from rfl, pow_mul,pow_mul,coverFifth q law,sq,sq]
  simp only [prodE,oneE,one_mul,one_smul,q.two,pairL0,bit2,zero_add]


def liftA (a : G) : Cover q := ⟨a,0,0⟩
def liftB (b : G) (v : V) : Cover q := ⟨b,v,charge q b v⟩

theorem liftAFive (law : Five G) (a : G) : (liftA q a)^5 = 1 := by
  simp [coverFifth q law,liftA,norm5,charge,oneE]

theorem liftBFive (law : Five G) (b : G) (v : V) (hb : norm5 b v = 0) :
    (liftB q b v)^5 = 1 := by
  simp only [coverFifth q law,liftB,oneE,hb,bit2]

theorem liftProduct (law : Five G) (a b : G) (v : V)
    (hz : norm5 (a*b) (a • v) = 0)
    (hd : charge q b v + charge q (a*b) (a • v) = 1) :
    (liftA q a * liftB q b v)^5 = sign q := by
  rw [coverFifth q law]
  simp only [liftA,liftB,prodE,pairL0,zero_add,add_zero,hz,hd,sign]

/-- Symmetry on all reachable masks suffices. Transfer to an abelian
    subgroup does not require the squares of fifth powers to vanish. -/
theorem symmetryForces (law : Five G) (a b : G) (v : V)
    (hb : norm5 b v = 0) (hz : norm5 (a*b) (a • v) = 0)
    (hd : charge q b v + charge q (a*b) (a • v) = 1)
    (sym : ∀ x ∈ closure ({liftA q a,liftB q b v} : Set (Cover q)),
           ∀ y ∈ closure ({liftA q a,liftB q b v} : Set (Cover q)),
             q.c (mask q x) (mask q y) = q.c (mask q y) (mask q x)) : ¬ Finite B := by
  intro fin
  let L := closure ({liftA q a,liftB q b v} : Set (Cover q))
  let x : L := ⟨liftA q a,subset_closure (Set.mem_insert _ _)⟩
  let y : L := ⟨liftB q b v,subset_closure (Set.mem_insert_of_mem _ rfl)⟩
  have gen : closure ({x,y} : Set L) = ⊤ := by
    apply map_subtype_inj.mp
    rw [MonoidHom.map_closure,Set.image_pair,Subgroup.map_top,range_subtype]
    rfl
  have eq : ((x*y)^5 : L).val = sign q := liftProduct q law a b v hz hd
  have h : (x*y)^5 = (1:L) := by
    refine transferKills ?_ x y (Subtype.ext (liftAFive q law a))
      (Subtype.ext (liftBFive q law b v hb)) ?_ ?_ ?_
    · intro N _ fiveQ
      let π := QuotientGroup.mk' N
      have g := Residual.generated_of_surjective gen π (QuotientGroup.mk'_surjective N)
      have onto := MonoidHom.range_eq_top.mp ((range_lift fiveQ _ _).trans g)
      exact Finite.of_surjective _ onto
    · intro r s
      exact Subtype.ext ((coverComm q law r.val s.val).mpr (sym _ r.property _ s.property)).eq
    · intro z
      apply Subtype.ext
      change ((x*y)^5 : L).val * z.val = z.val * ((x*y)^5 : L).val
      rw [eq]
      exact (signCentral q z.val).eq
    · apply Subtype.ext
      change ((x*y)^5 : L).val^2 = 1
      rw [eq,signTwo]
  exact signNontrivial q (eq.symm.trans (congrArg Subtype.val h))

end
#print axioms pairL0
#print axioms pairR0
#print axioms coverFifth
#print axioms coverTen
#print axioms coverComm
#print axioms signCentral
#print axioms signNontrivial
#print axioms signTwo
#print axioms alwaysTwenty
#print axioms liftAFive
#print axioms liftBFive
#print axioms liftProduct
#print axioms symmetryForces
end Burnside5.Burnside.Cycles
