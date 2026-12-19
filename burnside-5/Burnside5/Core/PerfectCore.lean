-- Burnside5/Core/PerfectCore.lean
import Burnside5.Core.Base
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.IsSubnormal

namespace Burnside5

/-!
Perfect subnormal subgroups are normal in exponent five. For the two-step
argument enlarge a normal subgroup K avoiding D by adjoining translates
of D whenever possible. Perfection makes the condition D ≤ K ⊔ U stable
under finite intersections of normal U. The norm relation then contradicts
avoidance unless the first translate already contains D.
-/
namespace Burnside.PerfectCore
open Subgroup
variable {G : Type*} [Group G]

private theorem intersect {D K U V : Subgroup G} [Group.IsPerfect D]
    [K.Normal] [U.Normal] [V.Normal]
    (a : D ≤ K ⊔ U) (b : D ≤ K ⊔ V) : D ≤ K ⊔ (U ⊓ V) := by
  have t := commutator_mono a b
  rw [commutator_eq_self,commutator_sup_right,commutator_sup_left U] at t
  exact t.trans (sup_le ((commutator_le_left K _).trans le_sup_left)
    (sup_le ((commutator_le_right U K).trans le_sup_left)
      ((commutator_le_inf U V).trans le_sup_right)))

private theorem enlarge {D K : Subgroup G} (A : ℕ → Subgroup G)
    (norm : ∀ i, (A i).Normal) (s : List ℕ)
    (hk : K.Normal) (fail : ¬ D ≤ K) :
    ∃ B : Subgroup G, B.Normal ∧ K ≤ B ∧ ¬ D ≤ B ∧
      ∀ i ∈ s, A i ≤ B ∨ D ≤ B ⊔ A i := by
  induction s with
  | nil => exact ⟨K,hk,le_rfl,fail,by simp⟩
  | cons i s ih =>
    obtain ⟨B,hb,le,bad,mx⟩ := ih
    by_cases h : D ≤ B ⊔ A i
    · refine ⟨B,hb,le,bad,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact Or.inr h
      · exact mx j hj
    have := norm i
    refine ⟨B ⊔ A i,inferInstance,le.trans le_sup_left,h,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact Or.inl le_sup_right
    rcases mx j hj with h₁|h₂
    · exact Or.inl (h₁.trans le_sup_left)
    · exact Or.inr (h₂.trans (sup_le_sup le_sup_left le_rfl))

theorem rotate_le (D : Subgroup G) [Group.IsPerfect D] [D.Normal]
    (f : ℕ → G →* G)
    (zero : ∀ x, f 0 x = x) (add : ∀ i j x, f (i+j) x = f i (f j x))
    (period : ∀ i x, f (i%5) x = f i x)
    (norm : ∀ x, x * f 1 x * f 2 x * f 3 x * f 4 x = 1) :
    D ≤ D.comap (f 1) := by
  let A (i : ℕ) := D.comap (f i)
  by_contra fail
  obtain ⟨K,hk,h₁,bad,mx⟩ := enlarge (D:=D) (K:=A 1) A
    (fun i => normal_comap (f i)) (List.range 5) (normal_comap _) fail
  have full (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 4) : D ≤ K ⊔ K.comap (f i) := by
    by_contra hn
    have step (j : ℕ) (hj : A j ≤ K) : A (j+i) ≤ K := by
      have sub : A (j+i) ≤ K.comap (f i) := by
        intro u hu
        change f (j+i) u ∈ D at hu
        rw [add] at hu
        exact hj hu
      have e : A ((j+i)%5) = A (j+i) := by
        ext u
        change f ((j+i)%5) u ∈ D ↔ f (j+i) u ∈ D
        rw [period]
      have m := mx ((j+i)%5) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
      rw [e] at m
      exact m.resolve_right (fun hs => hn (hs.trans (sup_le_sup le_rfl sub)))
    have all (n : ℕ) : A (1+n*i) ≤ K := by
      induction n with
      | zero => simpa
      | succ n ih =>
        rw [Nat.succ_mul,← Nat.add_assoc]
        exact step _ ih
    obtain ⟨n,eq⟩ : ∃ n : ℕ, (1+n*i)%5 = 0 := by
      rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl
      · exact ⟨4,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨1,rfl⟩
    apply bad
    intro u hu
    apply all n
    change f (1+n*i) u ∈ D
    rwa [← period,eq,zero]
  have cover := intersect
    (intersect (full 1 (by decide) (by decide)) (full 2 (by decide) (by decide)))
    (intersect (full 3 (by decide) (by decide)) (full 4 (by decide) (by decide)))
  apply bad
  refine cover.trans (sup_le le_rfl ?_)
  intro x hx
  have hm : f 1 x * f 2 x * f 3 x * f 4 x ∈ K :=
    K.mul_mem (K.mul_mem (K.mul_mem hx.1.1 hx.1.2) hx.2.1) hx.2.2
  have eq : x = (f 1 x * f 2 x * f 3 x * f 4 x)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simpa only [mul_assoc] using norm x)
  exact eq.symm ▸ K.inv_mem hm

variable {D H : Subgroup G} [Group.IsPerfect D]

private theorem stable (five : Five G) (d : D ≤ H) (nh : H ≤ normalizer (D : Set G))
    {g : G} (hg : g ∈ normalizer (H : Set G)) {x : G} (hx : x ∈ D) :
    g*x*g⁻¹ ∈ D := by
  let f (i : ℕ) : H →* H :=
    MonoidHom.mk' (fun u => ⟨g^i * u.val * (g^i)⁻¹,
      (mem_normalizer_iff.mp ((normalizer (H : Set G)).pow_mem hg i) _).mp u.property⟩)
      (by intro a b; apply Subtype.ext; simp [mul_assoc])
  have zero (u : H) : f 0 u = u := by
    apply Subtype.ext
    change g^0 * u.val * (g^0)⁻¹ = u.val
    simp
  have add (i j : ℕ) (u : H) : f (i+j) u = f i (f j u) := by
    apply Subtype.ext
    change g^(i+j) * u.val * (g^(i+j))⁻¹ =
      g^i * (g^j * u.val * (g^j)⁻¹) * (g^i)⁻¹
    rw [pow_add]
    group
  have period (i : ℕ) (u : H) : f (i%5) u = f i u := by
    have e : g^(i%5) = g^i := by
      conv_rhs => rw [← Nat.mod_add_div i 5,pow_add,pow_mul,five,one_pow,mul_one]
    apply Subtype.ext
    change g^(i%5) * u.val * (g^(i%5))⁻¹ = g^i * u.val * (g^i)⁻¹
    rw [e]
  have norm (u : H) : u * f 1 u * f 2 u * f 3 u * f 4 u = 1 := by
    apply Subtype.ext
    change u.val * (g^1 * u.val * (g^1)⁻¹) * (g^2 * u.val * (g^2)⁻¹) *
      (g^3 * u.val * (g^3)⁻¹) * (g^4 * u.val * (g^4)⁻¹) = 1
    calc
      _ = (u.val*g)^5 * (g^5)⁻¹ := by simp only [pow_succ,pow_zero,one_mul]; group
      _ = 1 := by rw [five,five,inv_one,one_mul]
  have : (D.subgroupOf H).Normal := (normal_subgroupOf_iff_le_normalizer d).mpr nh
  have : Group.IsPerfect (D.subgroupOf H) :=
    Group.IsPerfect.ofSurjective (f:=(subgroupOfEquivOfLe d).symm.toMonoidHom)
      (subgroupOfEquivOfLe d).symm.surjective
  have m : (⟨x,d hx⟩ : H) ∈ D.subgroupOf H := hx
  have z := rotate_le (D.subgroupOf H) f zero add period norm m
  change g^1 * x * (g^1)⁻¹ ∈ D at z
  simpa only [pow_one] using z

theorem normalizer_le (five : Five G) (d : D ≤ H) (nh : H ≤ normalizer (D : Set G)) :
    normalizer (H : Set G) ≤ normalizer (D : Set G) := by
  intro g hg
  apply mem_normalizer_iff.mpr
  intro u
  refine ⟨fun hu => stable five d nh hg hu,?_⟩
  intro hu
  have hh := stable five d nh ((normalizer (H : Set G)).inv_mem hg) hu
  simpa [mul_assoc] using hh

theorem normal_of_subnormal (five : Five G) (sub : H.IsSubnormal)
    (d : D ≤ H) (nh : H ≤ normalizer (D : Set G)) : D.Normal := by
  induction sub with
  | top => exact normalizer_eq_top_iff.mp (top_unique nh)
  | step H K hk _ n ih =>
    have le := (normal_subgroupOf_iff_le_normalizer hk).mp n
    exact ih (d.trans hk) (le.trans (normalizer_le five d nh))

/-- Every perfect subnormal subgroup in exponent five is normal. -/
theorem normal (five : Five G) (sub : D.IsSubnormal) : D.Normal :=
  normal_of_subnormal five sub le_rfl le_normalizer

end Burnside.PerfectCore

end Burnside5
