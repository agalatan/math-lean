-- codex-2f29, ordinary Burnside project
import Forward

/-!
# Simultaneous recurrence in all quotients

A finite set of inequalities holding at one position in one simple quotient
recurs simultaneously, with bounded gaps, in every nonzero quotient.
-/

namespace Burnside5.Burnside.Backwards
open Subgroup
variable {G S : Type} [Group G] [Group S]

private theorem prescribe (f : G →* S) (onto : Function.Surjective f)
    [IsSimpleGroup S] (x : G) (hx : f x ≠ 1) (v : S) :
    ∃ z ∈ normalClosure ({x} : Set G), f z = v := by
  let L := normalClosure ({x} : Set G)
  have nL : (L.map f).Normal := Subgroup.Normal.map inferInstance f onto
  have he : L.map f = ⊤ := by
    rcases ((isSimpleGroup_iff S).mp inferInstance).2 (L.map f) with bot | top
    · have hfx : f x ∈ L.map f := ⟨x, subset_normalClosure (Set.mem_singleton x), rfl⟩
      rw [bot, mem_bot] at hfx
      exact (hx hfx).elim
    exact top
  exact mem_map.mp (show v ∈ L.map f by rw [he]; exact mem_top _)

/-- Protect finitely many inequalities with one word. If a normal subgroup kills any
listed element it kills the protecting word, which has nontrivial simple image. -/
theorem protect (f : G →* S) (onto : Function.Surjective f) [IsSimpleGroup S]
    (v w : S) (nc : cm v w ≠ 1) (X : Set G) (hf : X.Finite) (nz : ∀ x ∈ X, f x ≠ 1) :
    ∃ g : G, f g ≠ 1 ∧ ∀ N : Subgroup G, N.Normal → ∀ x ∈ X, x ∈ N → g ∈ N := by
  induction X, hf using Set.Finite.induction_on with
  | empty =>
    obtain ⟨g, hg⟩ := onto (cm v w)
    exact ⟨g, hg ▸ nc, fun _ _ _ hx ↦ hx.elim⟩
  | @insert x X _ _ ih =>
    obtain ⟨g, ng, hg⟩ := ih (fun y hy ↦ nz y (Set.mem_insert_of_mem _ hy))
    obtain ⟨u, hu, fu⟩ := prescribe f onto x (nz x (Set.mem_insert _ _)) v
    obtain ⟨t, ht, ft⟩ := prescribe f onto g ng w
    refine ⟨cm u t, ?_, ?_⟩
    · simpa only [cm, cj, map_inv, map_mul, fu, ft] using nc
    · intro N nN y hy yn
      rcases hy with rfl | hy
      · have un : u ∈ N := normalClosure_le_normal (Set.singleton_subset_iff.mpr yn) hu
        exact N.mul_mem (N.inv_mem un) (nN.conj_mem' u un t)
      · have gn := hg N nN y hy yn
        have tn : t ∈ N := normalClosure_le_normal (Set.singleton_subset_iff.mpr gn) ht
        rw [cm, cj, ← mul_assoc _ _ t, ← mul_assoc]
        exact N.mul_mem (nN.conj_mem' t⁻¹ (N.inv_mem tn) u) tn

/-- All the listed inequalities recur together with a common bounded gap. -/
theorem simultaneous (h : Five G) (a : ℕ → G) (r : Chain a)
    (gen : closure (Set.range a) = ⊤) (T : G →* G) (s : ForwardSimple T)
    (sur : Function.Surjective T) (f : G →* S) (onto : Function.Surjective f)
    [IsSimpleGroup S] (X : Set G) (hf : X.Finite) (nz : ∀ x ∈ X, f x ≠ 1) :
    ∃ d : ℕ, ∀ k : ℕ, ∀ N : Subgroup G, N.Normal → N ≠ ⊤ →
      ∃ i < d, ∀ x ∈ X, T^[k+i] x ∉ N := by
  have nc : cm (f (a 1)) (f (a 2)) ≠ 1 := by
    intro he
    have hz : f (a 0) = 1 := ((image a r f) 0).trans he
    have ht := normal_generator h a r gen f.ker 0 (MonoidHom.mem_ker.mpr hz)
    obtain ⟨z,nz'⟩ := exists_ne (1 : S)
    obtain ⟨g, rfl⟩ := onto z
    exact nz' (MonoidHom.mem_ker.mp (show g ∈ f.ker by rw [ht]; exact mem_top _))
  obtain ⟨g, ng, hg⟩ := protect f onto _ _ nc X hf nz
  have ne : g ≠ 1 := fun e ↦ ng ((congrArg f e).trans (map_one f))
  have lift (j : ℕ) (N : Subgroup G) (nN : N.Normal) (x : G) (hx : x ∈ X)
      (hm : T^[j] x ∈ N) : T^[j] g ∈ N := by
    induction j generalizing N with
    | zero => exact hg N nN x hx hm
    | succ j ih =>
      rw [Function.iterate_succ_apply'] at hm ⊢
      exact ih (N.comap T) (normal_comap T) hm
  obtain ⟨d,hd⟩ := syndetic h a r gen T s sur g ne
  refine ⟨d, ?_⟩
  intro k N nN hn
  obtain ⟨i,hi,hu⟩ := hd k N nN hn
  exact ⟨i, hi, fun x hx hm ↦ hu (lift _ N nN x hx hm)⟩

end Burnside5.Burnside.Backwards
open Burnside5.Burnside.Backwards
#print axioms protect
#print axioms simultaneous
