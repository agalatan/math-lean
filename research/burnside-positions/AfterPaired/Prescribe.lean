-- codex-2f29. Affine constraints on the multiplier in the common-module test.
import ModuleTest
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms

namespace Paired.Affine

variable {k R M V : Type*} [Field k] [Ring R] [StarRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  [AddCommGroup V] [Module k V]

/-- A family supplies vectors whose annihilators miss any finite list of
nonzero vectors of the regular module. -/
def Avoids (R : Type*) [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι : Type*} (w : ι → M) : Prop :=
  ∀ (I : Type) [Finite I] (f : I → R), (∀ i, f i ≠ 0) →
    ∃ j, w j ≠ 0 ∧ ∀ i, ∃ b : R, b • w j = 0 ∧ b * f i ≠ 0

omit [StarRing R] in
/-- If a nonzero test element survives every relation on one nonzero
vector, that vector can be sent to the test element by a module map. -/
theorem lift_vector [IsSimpleModule R M] {v : M} {f : R}
    (hv : v ≠ 0) (h : ∀ r : R, r • v = 0 → r * f = 0) :
    ∃ a : M →ₗ[R] R, a v = f := by
  let p := LinearMap.toSpanSingleton R M v
  let q := LinearMap.toSpanSingleton R R f
  have hp : Function.Surjective p := IsSimpleModule.toSpanSingleton_surjective R hv
  have le : LinearMap.ker p ≤ LinearMap.ker q := fun r hr => h r hr
  refine ⟨p.liftOfSurjective hp ⟨q,le⟩,?_⟩
  have eq := LinearMap.equivOfSurjective_apply (f := p) hp (g := q) le (m := (1:R))
  simpa [p,q] using eq

omit [StarRing R] in
/-- Only the case of an embedding into the regular module needs a
hypothesis on how many different annihilators the family realizes. -/
theorem avoids_of_embedding [IsSimpleModule R M] {ι : Type*}
    (w : ι → M) (ne : ∃ j, w j ≠ 0)
    (many : ∀ a : M →ₗ[R] R, Function.Injective a →
      (Set.range (fun j => {r : R | r • w j = 0})).Infinite) : Avoids R w := by
  intro I _ f hf
  by_contra fail
  have witness (j : ι) (hj : w j ≠ 0) :
      ∃ i, ∃ a : M →ₗ[R] R, a (w j) = f i ∧ Function.Injective a := by
    have ex : ∃ i, ∀ b : R, b • w j = 0 → b * f i = 0 := by
      by_contra! h
      exact fail ⟨j,hj,h⟩
    obtain ⟨i,hi⟩ := ex
    obtain ⟨a,ha⟩ := lift_vector hj hi
    refine ⟨i,a,ha,?_⟩
    intro x y he
    by_contra hxy
    obtain ⟨r,hr⟩ := IsSimpleModule.toSpanSingleton_surjective R (sub_ne_zero.mpr hxy) (w j)
    change r • (x-y) = w j at hr
    exact hf i (by rw [← ha,← hr,map_smul,map_sub,he,sub_self,smul_zero])
  obtain ⟨j,hj⟩ := ne
  obtain ⟨_,a,_,inj⟩ := witness j hj
  apply many a inj
  apply ((Set.finite_range (fun i => {r : R | r * f i = 0})).insert Set.univ).subset
  rintro _ ⟨j,rfl⟩
  by_cases hj : w j = 0
  · left
    simp [hj]
  right
  obtain ⟨i,b,hb,inj'⟩ := witness j hj
  refine ⟨i,?_⟩
  ext r
  change r * f i = 0 ↔ r • w j = 0
  rw [← hb,← smul_eq_mul,← map_smul,← map_zero b,inj'.eq_iff]

/-- A trace pairing for finitely many observations. -/
def Represented {I : Type} (L : R →ₗ[k] V) (f : I → R) : Prop :=
  ∀ φ : V →ₗ[k] k, φ ≠ 0 → ∃ i : I, ∀ r b : R,
    (∀ t : R, φ (L (star b * t * r)) = 0) → r * f i * star b = 0

variable [Star k] [TrivialStar k] [StarModule k R]

private def invisible (k : Type*) [Field k] [Star k] [TrivialStar k] [Algebra k R]
    [StarModule k R] [Module k M] [IsScalarTower k R M] (v z : M) : Submodule k R where
  carrier := {d | d • z = 0 ∧ star d • v = 0}
  add_mem' := by
    rintro a b ⟨ha,h'a⟩ ⟨hb,h'b⟩
    simp [add_smul,ha,h'a,hb,h'b]
  zero_mem' := by simp
  smul_mem' := by
    rintro x a ⟨h,h'⟩
    simp [smul_assoc,h,h']

/-- The subspace of changes that affect neither summand in the symmetric
test maps onto the whole observation space. -/
theorem onto {I : Type} {v z : M} {f : I → R} (L : R →ₗ[k] V) (rep : Represented L f)
    (sep : ∀ i, ∃ r b : R, r • z = 0 ∧ b • v = 0 ∧ r * f i * star b ≠ 0)
    (tgt : V) :
    ∃ d : R, d • z = 0 ∧ star d • v = 0 ∧ L d = tgt := by
  let W := (invisible (R := R) k v z).map L
  have mem : tgt ∈ W := by
    by_contra hn
    obtain ⟨φ,hφ,hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    obtain ⟨i,hpair⟩ := rep φ (fun h => hφ (by rw [h]; rfl))
    obtain ⟨r,b,hr,hb,ne⟩ := sep i
    apply ne
    apply hpair r b
    intro t
    have hh : L (star b * t * r) ∈ W := by
      exact ⟨_, show (star b * t * r) • z = 0 ∧ star (star b * t * r) • v = 0 by
        simp [star_mul,mul_smul,hr,hb],rfl⟩
    exact Submodule.mem_bot k |>.mp (hW ▸ Submodule.mem_map_of_mem hh : φ (L (star b * t * r)) ∈ (⊥ : Submodule k k))
  obtain ⟨d,hd,he⟩ := mem
  exact ⟨d,hd.1,hd.2,he⟩


variable {X Y : R} {I : Type} [Finite I] {ι : Type*}

theorem choose_pair (g : ι → R) (ay : Avoids R (fun u : M => Y • u))
    (ax : ∀ u : M, Y • u ≠ 0 → Avoids R (fun j => X • g j • Y • u))
    (f : I → R) (hf : ∀ i, f i ≠ 0) :
    ∃ (u : M) (j : ι), Y • u ≠ 0 ∧ X • g j • Y • u ≠ 0 ∧
      ∀ i, ∃ r b : R, r • X • g j • Y • u = 0 ∧ b • Y • u = 0 ∧ r * f i * star b ≠ 0 := by
  obtain ⟨u,hu,hb⟩ := ay I (fun i => star (f i)) (by simp [hf])
  choose b hb₁ hb₂ using hb
  have hn : ∀ i, f i * star (b i) ≠ 0 := by
    intro i he
    apply hb₂ i
    simpa [star_mul] using congrArg star he
  obtain ⟨j,hj,hr⟩ := ax _ hu I (fun i => f i * star (b i)) hn
  refine ⟨u,j,hu,hj,fun i => ?_⟩
  obtain ⟨r,h₁,h₂⟩ := hr i
  exact ⟨r,b i,h₁,hb₁ i,by rwa [mul_assoc]⟩

theorem fix_symmetric [CharP R 5] (hx : star X = X) (hy : star Y = Y)
    {q g : R} {u : M} (hq : q • X • g • Y • u = u) :
    ∃ c : R, (c*X*g + star g*X*star c) • Y • u = u := by
  let z := q*X*g
  let b := star z*Y*q
  have e : b*X*g = star z*Y*z := by unfold b z; simp only [mul_assoc]
  have h : star g*X*star b = star z*Y*z := by
    simpa only [star_mul,star_star,hx,hy,mul_assoc] using congrArg star e
  have d : star g*X*star q = star z := by simp only [z,star_mul,hx,mul_assoc]
  have zh : z • Y • u = u := by simpa [z,mul_smul] using hq
  have five (t : M) : t+t+t+t+t = 0 := by
    calc
      _ = (5 : ℕ) • t := by abel
      _ = ((5 : ℕ) : R) • t := (Nat.cast_smul_eq_nsmul R 5 t).symm
      _ = 0 := by rw [CharP.cast_eq_zero R 5,zero_smul]
  refine ⟨q-(b+b+b),?_⟩
  simp only [star_sub,star_add,sub_mul,add_mul,mul_sub,mul_add,e,h,d]
  change (z - _ + (star z - _)) • Y • u = u
  rw [add_smul,sub_smul,sub_smul,zh]
  simp only [add_smul,mul_smul,zh]
  have hz := five (star z • Y • u)
  generalize star z • Y • u = t at *
  rw [show u - (t+t+t) + (t - (t+t+t)) = u - (t+t+t+t+t) by abel,hz,sub_zero]


/-- One common group element and one vector work for every assignment
to the observed coordinates. Only the multiplier depends on the assignment. -/
theorem prescribe [CharP R 5] [IsSimpleModule R M]
    (g : ι → R) (ay : Avoids R (fun u : M => Y • u))
    (ax : ∀ u : M, Y • u ≠ 0 → Avoids R (fun j => X • g j • Y • u))
    (f : I → R) (hf : ∀ i, f i ≠ 0) (L : R →ₗ[k] V) (rep : Represented L f)
    (trace : R → R) (sand : ∀ a : R, Y*a*Y = trace a*Y)
    (hx : star X = X) (hy : star Y = Y) :
    ∃ (u : M) (j : ι), Y • u ≠ 0 ∧ X • g j • Y • u ≠ 0 ∧
      ∀ tgt : V, ∃ c : R, L c = tgt ∧
        (c*X*g j + star (g j)*X*star c) • Y • u = u ∧
        ¬ Left (1-trace (c*X*g j + star (g j)*X*star c)) := by
  obtain ⟨u,j,ny,nx,sep⟩ := choose_pair g ay ax f hf
  obtain ⟨q,hq⟩ := IsSimpleModule.toSpanSingleton_surjective R nx u
  obtain ⟨a,ha⟩ := fix_symmetric hx hy (q := q) (g := g j) (u := u) hq
  refine ⟨u,j,ny,nx,fun tgt => ?_⟩
  obtain ⟨d,hd,hd',he⟩ := onto L rep sep (tgt - L a)
  refine ⟨a+d,by rw [map_add,he,add_sub_cancel],?_⟩
  have hh : ((a+d)*X*g j + star (g j)*X*star (a+d)) • Y • u = u := by
    simpa only [star_add,mul_add,add_mul,add_smul,mul_smul,hd,hd',smul_zero,add_zero] using ha
  exact ⟨hh,plane (sand _) (fixed_bad (u := u) (fun h => ny (by rw [h,smul_zero]))
    (by rw [mul_smul]; exact hh))⟩

#print axioms lift_vector
#print axioms avoids_of_embedding
#print axioms choose_pair
#print axioms onto
#print axioms fix_symmetric
#print axioms prescribe

end Paired.Affine
