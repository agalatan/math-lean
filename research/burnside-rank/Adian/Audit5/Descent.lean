import Audit5.Trace
namespace Wheel125.Cubic.Scan
open BurnsideFrontier Wheel125.Polynomial

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

abbrev Core := J b25A b25B
def Descends : Prop := ∀ s : Word, run s = 1 → fee 0 s = 0

private theorem names (x : Core) : ∃ s, run s = x.val :=
  spell (memJ_iff.mp x.property).1
noncomputable def name (x : Core) : Word := Classical.choose (names x)
theorem correct (x : Core) : run (name x) = x.val := Classical.choose_spec (names x)

theorem wellDefined (h : Descends) (x : Core) (s : Word) (e : run s = x.val) :
    fee 0 s = fee 0 (name x) := by
  have t (r : Word) (a : run r = x.val) : fee 0 r + fee 0 (name x⁻¹) = 0 := by
    have d := h (r++name x⁻¹) (by rw [joinRun,a,correct,Subgroup.coe_inv,mul_inv_cancel])
    rw [joinFee,closed r (by rw [a]; exact x.property),add_zero] at d
    exact d
  exact add_right_cancel ((t s e).trans (t (name x) (correct x)).symm)

noncomputable def character (h : Descends) : Core →* Wheel125.C :=
  { toFun := fun x => Multiplicative.ofAdd (fee 0 (name x))
    map_one' := by
      have e := h (name 1) (correct 1)
      rw [e]; rfl
    map_mul' := by
      intro x y
      have e := wellDefined h (x*y) (name x++name y) (by rw [joinRun,correct,correct]; rfl)
      rw [← e,joinFee,closed _ (by rw [correct x]; exact x.property),add_zero]
      rfl }

def rep (i : I) := eval b25A b25B u ^ i.val
theorem opp (i : I) : rep (-i) = (rep i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [rep,rep,← pow_add]
  have e : ∀ j : I, (-j).val+j.val = 0 ∨ (-j).val+j.val = 5 := by decide +kernel
  rcases e i with h|h
  · rw [h,pow_zero]
  rw [h,burnside25_exponent_five]

def turn (i : I) (a : Fin 3) : Core :=
  ⟨rep i * eval b25A b25B (mark a.val) * (rep (i+bump a))⁻¹,by
    by_cases h : a = 0
    · subst a
      change rep i * eval b25A b25B u * (rep (i+1))⁻¹ ∈ Core
      have e : rep i * eval b25A b25B u = rep (i+1) := by
        unfold rep
        rw [← pow_succ]
        have b : ∀ j : I, (j+1).val = j.val+1 ∨ (j.val+1 = 5 ∧ (j+1).val = 0) := by
          decide +kernel
        rcases b i with l|⟨l,r⟩
        · rw [l]
        rw [l,r,pow_zero,burnside25_exponent_five]
      rw [e,mul_inv_cancel]
      exact Core.one_mem
    have hm : mark a.val = v ∨ mark a.val = w := by
      have h' : a.val ≠ 0 := by omega
      simp only [mark,h',ite_false]
      split <;> simp
    rw [bump,ite_eq_right h,add_zero]
    exact Subgroup.subset_closure ⟨i,mark a.val,hm,rfl⟩⟩

private theorem repeatRun (n : ℕ) :
    run (List.replicate n 0) = eval b25A b25B u ^ n := by
  induction n with
  | zero => rw [List.replicate_zero,run,pow_zero]
  | succ n ih => rw [List.replicate_succ,run,ih,pow_succ']; rfl

private theorem repeatFee (i : I) (n : ℕ) :
    fee i (List.replicate n 0) = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,fee,ih,add_zero]
    rfl

def Profile (χ : Core →* Wheel125.C) : Prop :=
  ∀ (i : I) (a : Fin 3), (χ (turn i a)).toAdd = weight i a

theorem profile (h : Descends) : Profile (character h) := by
  intro i a
  let s : Word := List.replicate i.val 0 ++ [a] ++ List.replicate (-(i+bump a)).val 0
  have e : run s = (turn i a).val := by
    unfold s
    rw [joinRun,joinRun,repeatRun,repeatRun,run,run,mul_one]
    change rep i * _ * rep (-(i+bump a)) = _
    rw [opp]; rfl
  change fee 0 (name (turn i a)) = _
  rw [← wellDefined h _ s e]
  unfold s
  rw [joinFee,repeatFee,add_zero,joinFee,repeatFee,zero_add,zero_add]
  have t : ∀ j : I, offset (List.replicate j.val 0) = j := by decide +kernel
  rw [t,fee,fee,add_zero]

theorem telescoping (χ : Core →* Wheel125.C) (h : Profile χ) (s : Word) (i : I) :
    ∃ x : Core, x.val = rep i * run s * (rep (i+offset s))⁻¹ ∧
      (χ x).toAdd = fee i s := by
  induction s generalizing i with
  | nil =>
    refine ⟨1,by rw [run,offset,add_zero,mul_one,mul_inv_cancel]; rfl,?_⟩
    rw [map_one]; rfl
  | cons a s ih =>
    obtain ⟨y,e,f⟩ := ih (i+bump a)
    refine ⟨turn i a * y,?_,?_⟩
    · rw [Subgroup.coe_mul,e,run,offset,← add_assoc]
      simp only [turn,mul_assoc,inv_mul_cancel_left]
    rw [map_mul,toAdd_mul,h i a,f,fee]

theorem criterion : Descends ↔ ∃ χ : Core →* Wheel125.C, Profile χ := by
  refine ⟨fun h => ⟨_,profile h⟩,?_⟩
  rintro ⟨χ,h⟩ s e
  obtain ⟨x,xe,xf⟩ := telescoping χ h s 0
  rw [closed s (by rw [e]; exact Core.one_mem),e,add_zero,mul_one,mul_inv_cancel] at xe
  rw [← xf,show x = 1 from Subtype.ext xe,map_one]
  rfl

theorem infinity (h : Descends) :
    ¬ (D b25A b25B).FiniteIndex ∧ Burnside25Infinite := by
  apply binomialProfile (character h)
  intro i
  have e : turn (-i) 1 = arm i := by
    apply Subtype.ext
    change rep (-i) * eval b25A b25B v * (rep (-i+0))⁻¹ = _
    rw [add_zero,opp,inv_inv]
    rfl
  rw [← e,profile h]
  change ((- -i).val.choose 2 : ZMod 5) = _
  rw [neg_neg]

#print axioms character
#print axioms criterion
#print axioms infinity
end Wheel125.Cubic.Scan
