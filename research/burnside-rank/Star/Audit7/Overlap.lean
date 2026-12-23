import Audit7.Ordinary
/-! Normality inside the marked subgroup and a pair inside the intersection. -/
namespace Wheel125.Ordinary
open BurnsideFrontier Subgroup Wheel125.One Wheel125.Polygon

def H : Subgroup B := closure ({v 0,v 1,v 2,v 3,v 4} : Set B)
def m := v 1 * v 0
def U := comm (comm a m) m

theorem marksH : v 0 ∈ H ∧ v 1 ∈ H ∧ v 2 ∈ H ∧ v 3 ∈ H ∧ v 4 ∈ H :=
  ⟨subset_closure (by simp),subset_closure (by simp),subset_closure (by simp),
    subset_closure (by simp),subset_closure (by simp)⟩

theorem generated {K : Subgroup B} :
    H ≤ K ↔ a ∈ K ∧ b ∈ K ∧ f ∈ K ∧ g ∈ K := by
  constructor
  · intro l
    obtain ⟨i,j,k,w,_⟩ := marksH
    have e : a ∈ K := K.mul_mem (l i) (l j)
    exact ⟨e,l w,K.mul_mem (K.pow_mem e 2) (l i),
      K.mul_mem (K.mul_mem (K.inv_mem (K.pow_mem e 2)) (l k)) (K.pow_mem (l w) 3)⟩
  rintro ⟨e,j,i,k⟩
  have hn : Kn ≤ K := eqKn ▸ leTriple e j i
  have hc : Kc ≤ K := eqKc ▸ leTriple e j k
  obtain ⟨z,_,p⟩ := marks (v 0) (v 3) (v 1)
  obtain ⟨q,_,s⟩ := marks (v 2) (v 3) (v 4)
  unfold H
  rw [closure_le]
  intro y u
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at u
  rcases u with rfl|rfl|rfl|rfl|rfl
  · exact hn z
  · exact hn p
  · exact hc q
  · exact j
  · exact hc s

theorem normal : (t ∈ Kc ↔ H ≤ normalizer Kc) ∧ (t ∈ Kn ↔ H ≤ normalizer Kn) := by
  obtain ⟨i,j,k⟩ := marks a b g
  obtain ⟨l,r,s⟩ := marks a b f
  rw [sameTest.1,sameTest.2,generated,generated,eqKc,eqKn]
  exact ⟨⟨fun u => ⟨le_normalizer i,le_normalizer j,u,le_normalizer k⟩,fun e => e.2.2.1⟩,
    ⟨fun u => ⟨le_normalizer l,le_normalizer r,le_normalizer s,u⟩,fun e => e.2.2.2⟩⟩

theorem overlap : a ∈ Kc ⊓ Kn ∧ m ∈ Kc ⊓ Kn := by
  rw [eqKc,eqKn]
  obtain ⟨i,_,_⟩ := marks a b g
  obtain ⟨j,_,k⟩ := marks a b f
  have e : byx f a = m := arm1
  rw [← e]
  exact ⟨⟨i,j⟩,actual.mIn,xa k j⟩

variable {G : Type*} [Group G]
theorem commIn {K : Subgroup G} {u w : G} (p : u ∈ K) (q : w ∈ K) :
    comm u w ∈ K := K.mul_mem (K.mul_mem (K.mul_mem (K.inv_mem p) (K.inv_mem q)) p) q

theorem deep : U ∈ Kc ⊓ Kn := commIn (commIn overlap.1 overlap.2) overlap.2

def pair (u w : G) := closure ({u,w} : Set G)

theorem genpair (u w : G) : u ∈ pair u w ∧ w ∈ pair u w :=
  ⟨subset_closure (by simp),subset_closure (by simp)⟩

theorem pair_le {u w : G} {K : Subgroup G} (p : u ∈ K) (q : w ∈ K) :
    pair u w ≤ K := by
  unfold pair
  rw [closure_le]
  intro y h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl
  · exact p
  · exact q

theorem flipPair (u w : G) : pair u w = pair w u :=
  le_antisymm (pair_le (genpair w u).2 (genpair w u).1)
    (pair_le (genpair u w).2 (genpair u w).1)

theorem reducePair (h : IsExponentFive G) (u w : G) :
    Finite (pair (comm u w) w) ↔ Finite (pair u w) := by
  have q : pair (comm u w) w = pair w (u⁻¹*w*u) := by
    obtain ⟨i,j⟩ := genpair w (u⁻¹*w*u)
    obtain ⟨k,l⟩ := genpair (comm u w) w
    have e : comm u w = (u⁻¹*w*u)⁻¹*w := by unfold One.comm;group
    apply le_antisymm
    · apply pair_le _ i
      rw [e]
      exact (pair w _).mul_mem ((pair w _).inv_mem j) i
    · apply pair_le l
      rw [show u⁻¹*w*u = w*(comm u w)⁻¹ by unfold One.comm;group]
      exact (pair _ w).mul_mem l ((pair _ w).inv_mem k)
  rw [q,flipPair u w]
  exact exponent_five_adjacent_finite_iff h w u

theorem adjacentStar : Finite (pair U m) ↔ Finite (pair (v 0) (v 1)) := by
  have E : pair a (v 0) = pair (v 0) (v 1) := by
    obtain ⟨i,j⟩ := genpair (v 0) (v 1)
    obtain ⟨k,l⟩ := genpair a (v 0)
    apply le_antisymm (pair_le ((pair _ _).mul_mem i j) i)
    apply pair_le l
    have e := (pair a (v 0)).mul_mem ((pair a (v 0)).inv_mem l) k
    simpa only [a,inv_mul_cancel_left] using e
  have em : m = (v 0)⁻¹ * a * (v 0) := by unfold a m;group
  rw [U,reducePair burnside25_exponent_five,reducePair burnside25_exponent_five,em,← E]
  exact exponent_five_adjacent_finite_iff burnside25_exponent_five a (v 0)

theorem firstPair_of_word (hu : U = 1) : Finite (pair (v 0) (v 1)) := by
  let c := comm a m
  have eq : c⁻¹*m*c = m := by
    calc
      _ = m * U⁻¹ := by change c⁻¹*m*c = m * (c⁻¹*m⁻¹*c*m)⁻¹;group
      _ = m := by rw [hu,inv_one,mul_one]
  have z : Finite (pair m c) :=
    exponent_five_commute_adjacent_finite burnside25_exponent_five (by rw [eq])
  rw [← adjacentStar,U,reducePair burnside25_exponent_five,flipPair]
  exact z

#print axioms firstPair_of_word
#print axioms normal
#print axioms deep
#print axioms adjacentStar
end Wheel125.Ordinary
