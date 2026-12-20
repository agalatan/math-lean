-- codex-2f29. A family of individual prefixes tests the nilpotent and infinite cases.
import MorseBits
import MorseGrowth
namespace Burnside5.Burnside.Morse
open Free Subgroup Residual
variable {G : Type*} [Group G]

def probe (n : ℕ) := grow [false,true,true,false,true] n

theorem length_grow (u : List Bool) (n : ℕ) : (grow u n).length = 2^n*u.length := by
  have twice (v : List Bool) : (expand v).length = 2*v.length := by
    induction v with
    | nil => rfl
    | cons c v ih =>
      change ([c,!c] ++ expand v).length = _
      rw [List.length_append,ih,List.length_cons]
      simp only [List.length_cons,List.length_nil]
      omega
  induction n with
  | zero => simp [grow]
  | succ n ih => rw [grow,twice,ih,← Nat.mul_assoc,← Nat.pow_succ']

theorem probe_length (n : ℕ) : (probe n).length = 5 * 2^n := by
  rw [probe,length_grow,Nat.mul_comm]
  rfl

theorem part (n : ℕ) : List.IsPrefix (probe n) (word (3+n)) := by
  induction n with
  | zero => exact ⟨[false,false,true],rfl⟩
  | succ n ih =>
    obtain ⟨v,e⟩ := ih
    refine ⟨expand v,?_⟩
    change expand (probe n) ++ expand v = expand (word (3+n))
    rw [← e]
    exact (List.flatMap_append ..).symm

theorem probe_read (a b : G) (n : ℕ) :
    ev a b (probe n) = test (stage a b n).1 (stage a b n).2 := by
  rw [probe,read]
  simp [ev,test,mul_assoc]

theorem equal_test (h : Five G) (a b : G) (n : ℕ) :
    ev a b (probe n) = 1 ↔ (stage a b n).1 = (stage a b n).2 := by
  rw [probe_read]
  refine ⟨five_tiles h,fun e => ?_⟩
  rw [e]
  simpa only [test,pow_succ,pow_zero,one_mul] using h (stage a b n).2

theorem kills (h : Five G) {a b : G} {n : ℕ} (e : ev a b (probe n) = 1) : Small a b :=
  finite_at h n ((probe_read ..).symm.trans e)

theorem low (a b : G) (n : ℕ) :
    (stage a b n).1 * (stage a b n).2⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries n := by
  induction n with
  | zero => rw [lowerCentralSeries_zero]; exact mem_top _
  | succ n ih =>
    rw [lowerCentralSeries_succ]
    have w := commutator_mem_commutator ih (mem_top (stage a b n).2)
    rw [commutatorElement_def] at w
    rw [stage]
    simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] at w ⊢
    exact w

theorem eventual (h : Five G) [Finite G] (a b : G) :
    ∃ n, ev a b (probe n) = 1 := by
  have pg : IsPGroup 5 G := fun g => ⟨1,by rw [pow_one]; exact h g⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨n,e⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp pg.isNilpotent
  refine ⟨n,(equal_test h a b n).mpr ?_⟩
  have w := low a b n
  rwa [e,mem_bot,mul_inv_eq_one] at w

/-- This existential criterion needs no native checks. -/
theorem some_probe : Finite B ↔ ∃ n, ev x y (probe n) = 1 :=
  ⟨fun _ => eventual five x y, fun ⟨_,e⟩ => at_free (kills five e)⟩

theorem quotient_test {a b : G} (h : Five G) (gen : closure ({a,b} : Set G) = ⊤)
    (n : ℕ) : Finite (G ⧸ normalClosure ({ev a b (probe n)} : Set G)) := by
  let L := normalClosure ({ev a b (probe n)} : Set G)
  let q := QuotientGroup.mk' L
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective L
  have map (w : List Bool) : q (ev a b w) = ev (q a) (q b) w := by
    induction w with
    | nil => exact map_one q
    | cons i w ih =>
      change q ((if i then b else a) * ev a b w) = _ * ev _ _ _
      rw [map_mul,ih]
      cases i <;> rfl
  have hz : ev (q a) (q b) (probe n) = 1 := by
    rw [← map]
    exact (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
  have fin := kills (five_of_surjective h q sur) hz
  unfold Small at fin
  rw [generated_of_surjective gen q sur] at fin
  exact Finite.of_surjective (⊤ : Subgroup (G ⧸ L)).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

#print axioms length_grow
#print axioms probe_length
#print axioms part
#print axioms probe_read
#print axioms equal_test
#print axioms kills
#print axioms low
#print axioms eventual
#print axioms some_probe
#print axioms quotient_test
end Burnside5.Burnside.Morse
