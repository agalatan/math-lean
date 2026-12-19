-- burnside-5/Burnside5/Pentagon/FinitePeriod.lean
import Burnside5.Core.PCStep
import Burnside5.Pentagon.Cycles
import Burnside5.Pentagon.ZLiteral

namespace Burnside5

/-! The finite case of the period dichotomy. Collect the 84-letter word
before the change of marking. The change of marking acts on the source
of a homomorphism, so no change of coordinates on the target is needed. -/

namespace Pentagon.Period
open Realization Primitive Commuting.Letters Function

namespace FiniteCheck
variable {G : Type} [Group G]

def encode : Letter → Burnside.PC.W
  | .a => [1]
  | .b => [2]
  | .Aa => [1,1,1,1]
  | .B => [2,2,2,2]

def read (w : Word) : Burnside.PC.W :=
  w.foldl (fun u l => Burnside.PC.pcMul u (encode l)) []

theorem read_ok {g : ℕ → G} (h : Realization.Five G)
    (m : Burnside.PC.Matches g Burnside.PC.entry) (w : Word) :
    Burnside.PC.value g (read w) = eval (g 1) (g 2) w := by
  have inv4 (i : ℕ) : Burnside.PC.value g [i,i,i,i] = (g i)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa only [Burnside.PC.value, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, pow_succ, pow_zero, one_mul, mul_assoc] using h (g i)
  have he (l : Letter) : Burnside.PC.value g (encode l) = val (g 1) (g 2) l := by
    cases l with
    | a => simp [encode, val, Burnside.PC.value]
    | b => simp [encode, val, Burnside.PC.value]
    | Aa => exact inv4 1
    | B => exact inv4 2
  suffices ∀ u : Burnside.PC.W, Burnside.PC.value g
        (w.foldl (fun v l => Burnside.PC.pcMul v (encode l)) u) =
        Burnside.PC.value g u * eval (g 1) (g 2) w by
    simpa only [read, show Burnside.PC.value g [] = 1 by rfl, one_mul] using this []
  induction w with
  | nil => intro u; rw [List.foldl_nil, eval_nil, mul_one]
  | cons l w ih =>
    intro u
    rw [List.foldl_cons, ih, Burnside.PC.pcMul_ok h m, he, eval_cons, mul_assoc]

theorem collected : read Literal.W84 = [] := by native_decide

theorem finite_word [Finite G] (h : Realization.Five G) (a b : G) :
    eval a b Literal.W84 = 1 := by
  obtain ⟨g,rfl,rfl,_,_,m⟩ := Burnside.PC.Good.of_finite Burnside.PC.step G h a b
  rw [← read_ok h m, collected]
  rfl

theorem map_word (f : B →* G) (w : Word) :
    f (Literal.value w) = eval (f x) (f y) w := by
  induction w with
  | nil => exact map_one f
  | cons l w ih =>
    unfold Literal.value at *
    rw [eval_cons, eval_cons, map_mul, ih]
    cases l <;> simp only [val, map_inv]

theorem kills_W [Finite G] (h : Realization.Five G) (f : B →* G) : f W = 1 := by
  rw [← Literal.W_eq, map_word, finite_word h]

theorem kills_z [Finite G] (h : Realization.Five G) (f : B →* G) : f z = 1 :=
  kills_W h (f.comp transport.toMonoidHom)

theorem z_mem : z ∈ Burnside.Residual.K B := by
  apply Burnside.Residual.mem_K_iff_normal.mpr
  intro N _ _
  let f := QuotientGroup.mk' N
  have h : Realization.Five (B ⧸ N) := by
    intro v
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective N v
    rw [← map_pow, Realization.five, map_one]
  exact (QuotientGroup.eq_one_iff _).mp (kills_z h f)

end FiniteCheck

variable {G : Type} [Group G]

theorem finite_lift [Finite G] (h : Realization.Five G) (p : G × G) (t : G) :
    (liftF h)^[5] (p,t) = (p,t) :=
  (exact_at h p t).mpr (FiniteCheck.kills_z h _)

theorem finite_twentieth [Finite G] (h : Realization.Five G) (p : G × G) :
    T^[20] p = p := by
  rw [twentieth h, FiniteCheck.kills_z h, one_pow, byConj_one]

theorem pair_twentieth (h : Realization.Five G) (p : G × G)
    (hp : Finite (Subgroup.closure ({p.1,p.2} : Set G))) : T^[20] p = p := by
  let A := Subgroup.closure ({p.1,p.2} : Set G)
  let q : A × A := (⟨p.1,Subgroup.subset_closure (by simp)⟩,
    ⟨p.2,Subgroup.subset_closure (by simp)⟩)
  let f : A × A → G × G := fun v => (v.1.val,v.2.val)
  have hf : Semiconj f T T := fun _ => rfl
  have ha : Realization.Five A := fun u => Subtype.ext (h u.val)
  have e := hf.iterate_right 20 q
  rw [finite_twentieth ha] at e
  exact e.symm

theorem period_of_finite_pair (h : Realization.Five G) (p : G × G) (ne : p.2 ≠ 1)
    (hp : Finite (Subgroup.closure ({p.1,p.2} : Set G))) :
    minimalPeriod T p = 20 := by
  have d := (show IsPeriodicPt T 20 p from pair_twentieth h p hp).minimalPeriod_dvd
  rcases cycles h p ne with ok | bad
  · exact ok
  · rw [bad] at d
    exact absurd d (by decide)

theorem infinite_of_hundred (h : Realization.Five G) (p : G × G)
    (e : minimalPeriod T p = 100) : ¬ Finite B := by
  intro hf
  have hz : z = 1 := FiniteCheck.kills_z Realization.five (MonoidHom.id B)
  have eq : T^[20] p = p := by rw [twentieth h, hz, map_one, one_pow, byConj_one]
  have d := (show IsPeriodicPt T 20 p from eq).minimalPeriod_dvd
  rw [e] at d
  exact absurd d (by decide)

end Pentagon.Period

end Burnside5
