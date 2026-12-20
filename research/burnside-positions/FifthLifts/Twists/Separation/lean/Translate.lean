-- codex-2f29, #167. Uniformly translated commutation tests.
import Marks

namespace Fifth.Marks
open Subgroup Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients
open Syllable Residual
open Table (starts)
open Kernel (conjugate route testElement words)

private def expand : List Char → List Bool
  | [] => []
  | c::cs =>
    expand cs ++
    (if c = 'x' then [true] else if c = 'y' then [false] else
      if c = 'X' then [true,true,true,true] else [false,false,false,false])

private theorem expansion {G : Type} [Group G] (h : Five G) (x y : G) (cs : List Char) :
    Gauge.eval x y (expand cs) = (cs.map (Short.letter x y)).prod := by
  have ap (l r : List Bool) :
      Gauge.eval x y (l ++ r) = Gauge.eval x y r * Gauge.eval x y l := by
    induction l with
    | nil => simp [Gauge.eval]
    | cons a l ih => simp only [List.cons_append,Gauge.eval,ih,mul_assoc]
  have four (z : G) : z * z * z * z = z⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa only [show (5:ℕ) = 4+1 by rfl,pow_succ,pow_zero,one_mul,mul_assoc] using h z
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [expand,ap,ih,List.map_cons,List.prod_cons]
    unfold Short.letter
    split_ifs <;> simp [Gauge.eval,four]

private def collected : List Bool → List Bool
  | [] => []
  | a::w => Gauge.step a (collected w)

private theorem collect {G : Type} [Group G] (h : Five G) (x y : G) (l : List Bool) :
    Gauge.eval x y (collected l) = Gauge.eval x y l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [collected,Gauge.eval_step h,ih]; rfl

private theorem strings (pos : Bool) :
    (starts pos).map (fun i => Gauge.routes pos true (Encode.decode i)) =
      (words pos).map (fun s => collected (expand s.toList)) := by
  cases pos <;> native_decide

variable (pos : Bool)
local notation "j" => exponent pos
local notation "T" => TwistGroup j
local notation "x" => twistU j
local notation "y" => twistA j
local notation "w" => FortyTwo.word x y

-- Recheck the literal spelling independently of the earlier list containing W.
theorem matching :
    (starts pos).map (conjugate pos x y) = (words pos).map (testElement pos) := by
  let f := fun l => Gauge.eval x y l * cm y (cj y x) * (Gauge.eval x y l)⁻¹
  have e := congrArg (List.map f) (strings pos)
  simp only [List.map_map,Function.comp_def,f,collect (twistGroup_five j),
    expansion (twistGroup_five j)] at e
  exact e

theorem alone : closure {g | g ∈ (words pos).map (testElement pos)} = K T := by
  rw [← matching]
  exact ordinary pos

theorem centralizer_iff {H : Type} [Group H] (f : T →* H) (a : H) :
    (∀ s ∈ words pos, Commute a (f (testElement pos s))) ↔
      ∀ z ∈ K T, Commute a (f z) := by
  have eq := alone pos
  constructor
  · intro test
    have le : K T ≤ (centralizer ({a} : Set H)).comap f := by
      rw [← eq]
      apply (closure_le _).mpr
      intro z hz
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
      exact mem_centralizer_iff.mpr (by rintro _ rfl; exact (test s hs).eq)
    exact fun z hz ↦ mem_centralizer_iff.mp (le hz) a (Set.mem_singleton _)
  · intro h s hs
    apply h
    rw [← eq]
    exact subset_closure (List.mem_map.mpr ⟨s,hs,rfl⟩)

theorem translated {H : Type} [Group H] (f : T →* H) (g : T) :
    (∀ s ∈ words pos, Commute (f w) (f (g * testElement pos s * g⁻¹))) ↔
      K T ≤ f.ker := by
  let c := (MulAut.conj g).toMonoidHom
  constructor
  · intro h
    have hc := (centralizer_iff pos (f.comp c) (f w)).mp h
    apply Kernel.kills pos
    apply (centralizer_iff pos f (f w)).mpr
    intro z hz
    have he := hc _ ((inferInstance : (K T).Normal).conj_mem' z hz g)
    change Commute (f w) (f (g * (g⁻¹ * z * g) * g⁻¹)) at he
    simpa only [show g * (g⁻¹ * z * g) * g⁻¹ = z by group] using he
  · intro le s _
    have mem : w ∈ K T := by
      rw [← Kernel.short_basis pos]
      exact subset_closure (List.mem_cons_self ..)
    rw [MonoidHom.mem_ker.mp (le mem)]
    exact Commute.one_left _

theorem bounded_gaps (hi : ¬Finite T) (g : T) :
    ∃ s ∈ words pos, ¬Commute w (g * testElement pos s * g⁻¹) := by
  by_contra! comm
  have le := (translated pos (MonoidHom.id T) g).mp comm
  apply hi
  apply (twistGroup_finiteness_equiv j).1.mpr
  exact (eq_bot_iff_forall _).mpr (fun z hz ↦ MonoidHom.mem_ker.mp (le hz))

#print axioms matching
#print axioms alone
#print axioms centralizer_iff
#print axioms translated
#print axioms bounded_gaps

end Fifth.Marks
