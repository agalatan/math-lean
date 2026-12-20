-- codex-2f29, #164. The same words work in every marked pair satisfying the twist.
import TargetWords

namespace Fifth.Kernel
open Subgroup Burnside5.Burnside Burnside5.Burnside.TwistTwoResidualAndQuotients
open Syllable Residual
open scoped commutatorElement

variable (pos : Bool) {H : Type} [Group H]
local notation "j" => exponent pos
local notation "T" => TwistGroup j
local notation "u" => twistU j
local notation "a" => twistA j
local notation "W" => FortyTwo.word u a

/-- Kill the entire perfect residual by checking what centralizes the image of W. -/
theorem kills (f : T →* H) (h : ∀ s ∈ words pos, Commute (f W) (f (testElement pos s))) :
    K T ≤ f.ker := by
  have hc : K T ≤ (centralizer ({f W} : Set H)).comap f := by
    rw [← short_basis pos]
    apply (closure_le _).mpr
    intro g hg
    apply mem_centralizer_iff.mpr
    intro v hv
    rw [Set.mem_singleton_iff.mp hv]
    change g ∈ W :: (words pos).map (testElement pos) at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · rfl
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hg
    exact (h s hs).eq
  have central (g : T) (hg : g ∈ K T) : Commute (f W) (f g) :=
    mem_centralizer_iff.mp (hc hg) _ (Set.mem_singleton _)
  have gen : closure ({u,a} : Set T) = ⊤ := by rw [Set.pair_comm,twistGroup_generated]
  have p : K T ≤ normalClosure ({W} : Set T) := by
    have := finiteIndex_iff_finite_quotient.mpr (FortyTwo.quotient (twistGroup_five j) gen)
    exact K_le _
  have cmem (g : T) (hg : g ∈ K T) :
      K T ≤ (centralizer ({f g} : Set H)).comap f := by
    apply le_trans p
    rw [normalClosure]
    apply (closure_le _).mpr
    intro z hz
    obtain ⟨v,hv,hz'⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    obtain ⟨b,rfl⟩ := isConj_iff.mp hz'
    rw [Set.mem_singleton_iff.mp hv]
    apply mem_centralizer_iff.mpr
    intro t ht
    rw [Set.mem_singleton_iff.mp ht]
    have eq := Triangle.cj_comm
      (central (cj g b) ((inferInstance : (K T).Normal).conj_mem' _ hg b)) (f b)⁻¹
    rw [show cj (f (cj g b)) (f b)⁻¹ = f g by
          simp only [cj,map_mul,map_inv]
          group] at eq
    change f g * f (b * W * b⁻¹) = _
    rw [map_mul,map_mul,map_inv]
    simpa only [cj,inv_inv] using eq.symm.eq
  have eq := Subgroup.isPerfect_iff.mp (twistGroup_K_fg_and_perfect j).2
  rw [← eq]
  apply Subgroup.commutator_le.mpr
  intro g hg z hz
  have c : Commute (f g) (f z) :=
    mem_centralizer_iff.mp (cmem g hg hz) _ (Set.mem_singleton _)
  rw [MonoidHom.mem_ker,commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv,
    c.eq,mul_inv_cancel_right,mul_inv_cancel]

def checkedWord (x y : H) (s : String) : H :=
  let g := (s.toList.map (Short.letter x y)).prod
  g * cm y (cj y x) * g⁻¹

private theorem target_map (f : T →* H) (s : String) :
    f (testElement pos s) = checkedWord (f u) (f a) s := by
  have t : f ∘ Short.letter u a = Short.letter (f u) (f a) := by
    funext c
    simp only [Function.comp_apply]
    unfold Short.letter
    split_ifs <;> simp
  simp only [testElement,checkedWord,cm,cj,map_mul,map_inv,map_list_prod,List.map_map,t]

theorem test_pair (h : Five H) (x y : H) (ht : TwistTest y x j) :
    Finite (closure ({x,y} : Set H)) ↔
      ∀ s ∈ words pos, Commute (FortyTwo.word x y) (checkedWord x y s) := by
  constructor
  · intro fin s _
    rw [(FortyTwo.pair_iff h x y).mp fin]
    exact Commute.one_left _
  · intro t
    let f := twistGroupLift j h y x ht
    have my : f a = y := (twistGroup_lift_spec j h y x ht).1
    have mx : f u = x := (twistGroup_lift_spec j h y x ht).2.1
    have le : K T ≤ f.ker := by
      apply kills pos
      intro s hs
      rw [target_map,FortyTwo.naturality,mx,my]
      exact t s hs
    have hw : W ∈ K T := by
      rw [← short_basis pos]
      exact subset_closure (List.mem_cons_self ..)
    have e := MonoidHom.mem_ker.mp (le hw)
    rw [FortyTwo.naturality,mx,my] at e
    exact FortyTwo.finite_of_zero h e

/-- The tested commutators themselves normally generate the whole residual in T. -/
theorem normal_tests :
    normalClosure {g | ∃ s ∈ words pos, g = cm W (testElement pos s)} = K T := by
  let L := normalClosure {g | ∃ s ∈ words pos, g = cm W (testElement pos s)}
  have hw : W ∈ K T := by
    rw [← short_basis pos]
    exact subset_closure (List.mem_cons_self ..)
  apply le_antisymm
  · apply normalClosure_le_normal
    rintro g ⟨s,_,rfl⟩
    exact (K T).mul_mem ((K T).inv_mem hw) ((inferInstance : (K T).Normal).conj_mem' _ hw _)
  · let f := QuotientGroup.mk' L
    have le : K T ≤ f.ker := by
      apply kills pos
      intro s hs
      have m : cm W (testElement pos s) ∈ L := subset_normalClosure ⟨s,hs,rfl⟩
      have e : f (cm W (testElement pos s)) = 1 := (QuotientGroup.eq_one_iff _).mpr m
      apply Triangle.cm_one_iff.mp
      simpa only [cm,cj,map_mul,map_inv] using e
    intro g hg
    exact (QuotientGroup.eq_one_iff g).mp (MonoidHom.mem_ker.mp (le hg))

#print axioms kills
#print axioms test_pair
#print axioms normal_tests
end Fifth.Kernel
