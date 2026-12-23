import Audit3.Vertical
import Audit3.Targets

namespace Wheel125.Polynomial.Area
open BurnsideFrontier

def missingAt (A : Exhaustion) (n : ℕ) (t : Z) :=
  (1,(⟨0,t⟩ : N)) ∉ graph (A.E n)

def targets : Set Z := {tU,tV,tW,tZ}
def gap (A : Exhaustion) : Prop :=
  ∀ n : ℕ, ∃ m ≥ n, ∃ t ∈ targets, missingAt A m t

theorem persists (A : Exhaustion) :
    gap A ↔ ¬ (targets ⊆ (defects : Set Z)) := by
  constructor
  · intro h inc
    have meet (t : Z) (ht : t ∈ targets) := (inLimit A t).mpr (inc ht)
    obtain ⟨i,hi⟩ := meet tU (by simp [targets])
    obtain ⟨j,hj⟩ := meet tV (by simp [targets])
    obtain ⟨k,hk⟩ := meet tW (by simp [targets])
    obtain ⟨l,hl⟩ := meet tZ (by simp [targets])
    obtain ⟨m,hm,t,ht,hn⟩ := h (i+j+k+l)
    simp only [targets,Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact hn (growsGraph A (by omega : i ≤ m) hi)
    · exact hn (growsGraph A (by omega : j ≤ m) hj)
    · exact hn (growsGraph A (by omega : k ≤ m) hk)
    · exact hn (growsGraph A (by omega : l ≤ m) hl)
  intro h n
  by_contra hn
  apply h
  intro t ht
  apply (inLimit A t).mp
  refine ⟨n,?_⟩
  by_contra hm
  exact hn ⟨n,le_rfl,t,ht,hm⟩

theorem forced (h : Included) : targets ⊆ (defects : Set Z) := by
  intro t ht
  simp only [targets,Set.mem_insert_iff,Set.mem_singleton_iff] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact forceU h
  · exact forceV h
  · exact forceW h
  · exact forceZ h

theorem obstruction (h : ¬ (targets ⊆ (defects : Set Z))) :
    ¬ level2SubgroupB25.FiniteIndex ∧ Burnside25Infinite := by
  have bad : ¬ level2SubgroupB25.FiniteIndex :=
    fun hf => h (forced (includedOfIndex hf))
  refine ⟨bad,?_⟩
  rw [burnside25Infinite_iff_not_finite]
  intro fin
  exact bad inferInstance

theorem ordinaryGap (A : Exhaustion) (h : gap A) :
    ¬ level2SubgroupB25.FiniteIndex ∧ Burnside25Infinite :=
  obstruction ((persists A).mp h)

theorem literalSurvives {w : F} (h : (tag w).z ∉ defects) :
    embLevel2B25 w ≠ 1 :=
  fun eq => h ⟨w,eq,rfl⟩

theorem stronger (h : embLevel2B25.ker ≤ s123Chi.ker) :
    ∀ t ∈ targets, t ∉ defects := by
  intro t ht
  have nz : t 0 ≠ 0 := by
    simp only [targets,Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> decide +kernel
  rintro ⟨w,hw,rfl⟩
  have e : s123Chi w = 1 := h hw
  exact nz ((tagChi w).trans (congrArg Multiplicative.toAdd e))

#print axioms forced
#print axioms persists
#print axioms ordinaryGap
#print axioms literalSurvives
#print axioms stronger
end Wheel125.Polynomial.Area

namespace Wheel125.Polynomial.Area
open BurnsideFrontier

/-- An explicitly defined subgroup of the ordinary group. -/
def blind : Subgroup Burnside25 := tag.ker.map embLevel2B25

theorem member {w : F} (h : (tag w).x = 0) :
    embLevel2B25 w ∈ blind ↔ (tag w).z ∈ defects := by
  constructor
  · rintro ⟨v,hv,he⟩
    have eq : tag v = 1 := hv
    have t := compare he.symm
    rw [eq,oneZ,sub_zero] at t
    exact t
  rintro ⟨v,hv,e⟩
  have eq : tag v = tag w := N.ext ((central hv).trans h.symm) e
  exact ⟨v⁻¹*w,show tag (v⁻¹*w) = 1 by simp [eq],by simp [hv]⟩

def comm {G : Type*} [Group G] (u v : G) := u⁻¹*v⁻¹*u*v

theorem commX (u v : N) : (comm u v).x = 0 := by
  simp only [comm,mulX,invX]
  funext i
  simp only [Pi.neg_apply,Pi.add_apply,Pi.zero_apply]
  ring

theorem centre (u : N) (hx : u.x = 0) (v : N) : comm u v = 1 := by
  have e : u*v = v*u := by
    apply N.ext <;> simp [hx,add_comm]
  unfold comm
  rw [mul_assoc _ u, e, ← mul_assoc, mul_assoc u⁻¹, inv_mul_cancel, mul_one, inv_mul_cancel]

theorem triples {u v w : Burnside25} (hu : u ∈ level2SubgroupB25)
    (hv : v ∈ level2SubgroupB25) (hw : w ∈ level2SubgroupB25) :
    comm (comm u v) w ∈ blind := by
  obtain ⟨p,_,rfl⟩ := hu
  obtain ⟨q,_,rfl⟩ := hv
  obtain ⟨r,_,rfl⟩ := hw
  refine ⟨comm (comm p q) r,?_,by simp [comm]⟩
  change tag (comm (comm p q) r) = 1
  simpa only [comm,map_mul,map_inv] using centre _ (commX (tag p) (tag q)) (tag r)

theorem normalized {u v : Burnside25} (hu : u ∈ level2SubgroupB25) (hv : v ∈ blind) :
    u⁻¹*v*u ∈ blind := by
  obtain ⟨p,_,rfl⟩ := hu
  obtain ⟨q,hq,rfl⟩ := hv
  have eq : tag q = 1 := hq
  exact ⟨p⁻¹*q*p,show tag (p⁻¹*q*p) = 1 by simp [eq],by simp⟩

def four : Set Burnside25 :=
  {embLevel2B25 (literal wordU), embLevel2B25 (literal wordV),
   embLevel2B25 (literal wordW), embLevel2B25 (literal wordZ)}

theorem exactFour : four ⊆ (blind : Set Burnside25) ↔ targets ⊆ (defects : Set Z) := by
  simp only [four,targets,Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
  rw [member (by rw [tagU]),member (by rw [tagV]),member (by rw [tagW]),member (by rw [tagZ])]
  rw [tagU,tagV,tagW,tagZ]

theorem ordinaryFour (h : ¬ four ⊆ (blind : Set Burnside25)) :
    ¬ level2SubgroupB25.FiniteIndex ∧ Burnside25Infinite :=
  obstruction (fun he => h (exactFour.mpr he))

theorem allStages (A : Exhaustion) :
    gap A ↔ ¬ four ⊆ (blind : Set Burnside25) := by
  rw [persists,exactFour]

#print axioms member
#print axioms triples
#print axioms normalized
#print axioms ordinaryFour
#print axioms allStages
end Wheel125.Polynomial.Area
