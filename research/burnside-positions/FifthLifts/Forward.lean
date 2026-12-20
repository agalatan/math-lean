-- codex-2f29, ordinary Burnside project
import Burnside5.Core.Backwards

/-!
# A uniform normal generation test on reverse commutator chains

Use a one-sided sequence space to construct a surjective shift. On a
maximal quotient that retains the shift, a bounded window of translates of
each nonidentity element normally generates. The window works in every
nontrivial image, even if the shift does not descend to that image.
-/

namespace Burnside5.Burnside.Backwards
open Subgroup
variable {G : Type} [Group G]

/-- Every nontrivial normal subgroup closed under forward shift is the whole group. -/
def ForwardSimple (T : G →* G) : Prop :=
  ∀ N : Subgroup G, N.Normal → N ≤ N.comap T → N = ⊥ ∨ N = ⊤

/-- Form the group of all forward translates, with shift an epimorphism. -/
theorem translating (h : Five G) (a : ℕ → G) (r : Chain a) (ne : a 0 ≠ 1) :
    ∃ (L : Type) (_ : Group L), Five L ∧ ∃ (b : ℕ → L) (T : L →* L), Chain b ∧
      b 0 ≠ 1 ∧ closure (Set.range b) = ⊤ ∧ (∀ i, T (b i) = b (i+1)) ∧
      Function.Surjective T := by
  let c : ℕ → ℕ → G := fun i j ↦ a (i+j)
  let H := closure (Set.range c)
  let b : ℕ → H := fun i ↦ ⟨c i, subset_closure ⟨i, rfl⟩⟩
  have gen : closure (Set.range b) = ⊤ := by
    apply map_subtype_inj.mp
    rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top, range_subtype]
    rfl
  let s : (ℕ → G) →* (ℕ → G) :=
    { toFun := fun f n ↦ f (n+1)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have sc (i : ℕ) : s (c i) = c (i+1) := by
    funext j
    change a (i+(j+1)) = a (i+1+j)
    rw [show i+(j+1)=i+1+j by omega]
  have sub : H ≤ H.comap s := by
    apply (closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact subset_closure ⟨i+1, (sc i).symm⟩
  let T := (s.comp H.subtype).codRestrict H (fun x ↦ sub x.property)
  have st (i : ℕ) : T (b i) = b (i+1) := Subtype.ext (sc i)
  have rb : Chain b := by
    intro i
    apply Subtype.ext
    funext j
    change a (i+j) = cm (a (i+1+j)) (a (i+2+j))
    rw [show i+1+j=i+j+1 by omega, show i+2+j=i+j+2 by omega, ← r (i+j)]
  have he : Five H := fun x ↦ Subtype.ext (funext fun j ↦ h (x.val j))
  refine ⟨H, inferInstance, he, b, T, rb, ?_, gen, st, ?_⟩
  · intro z
    exact ne (congrFun (congrArg H.subtype z) 0)
  · apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← gen]
    apply (closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    cases i with
    | zero =>
      refine ⟨cm (b 0) (b 1), ?_⟩
      refine Eq.trans ?_ (rb 0).symm
      simp only [cm, cj, map_inv, map_mul, st]
    | succ i => exact ⟨b i, st i⟩

/-- Choose a maximal proper normal subgroup closed under forward shift. -/
theorem maximal_forward (h : Five G) (a : ℕ → G) (r : Chain a) (ne : a 0 ≠ 1)
    (gen : closure (Set.range a) = ⊤) (T : G →* G) :
    ∃ M : Subgroup G, M.Normal ∧ M ≤ M.comap T ∧ a 0 ∉ M ∧
      ∀ N : Subgroup G, N.Normal → N ≤ N.comap T → M ≤ N → N = M ∨ N = ⊤ := by
  let S : Set (Subgroup G) := {M | M.Normal ∧ M ≤ M.comap T ∧ a 0 ∉ M}
  have bound (c : Set (Subgroup G)) (sub : c ⊆ S) (hc : IsChain (· ≤ ·) c)
      (U : Subgroup G) (hu : U ∈ c) : ∃ V ∈ S, ∀ W ∈ c, W ≤ V := by
    have mem := fun x : G ↦
      (mem_sSup_of_directedOn (x := x) ⟨U,hu⟩ hc.directedOn).mp
    refine ⟨sSup c, ⟨sSup_normal c (fun _ q ↦ (sub q).1), ?_, ?_⟩, fun _ q ↦ le_sSup q⟩
    · intro x hx
      obtain ⟨V,hv,xv⟩ := mem x hx
      exact le_sSup hv ((sub hv).2.1 xv)
    · intro ht
      obtain ⟨V,hv,sv⟩ := mem _ ht
      exact (sub hv).2.2 sv
  obtain ⟨M, _, hm, hmax⟩ :=
    zorn_le_nonempty₀ S bound ⊥ ⟨inferInstance, bot_le, by simpa using ne⟩
  refine ⟨M, hm.1, hm.2.1, hm.2.2, ?_⟩
  intro N nN stable sub
  by_cases hn : a 0 ∈ N
  · exact Or.inr (normal_generator h a r gen N 0 hn)
  · exact Or.inl (le_antisymm (hmax ⟨nN, stable, hn⟩ sub) sub)

/-- Infinitude can be witnessed by a chain whose shift is forward simple. -/
theorem forward_criterion :
    ¬Finite Free.B ↔ ∃ (H : Type) (_ : Group H), Five H ∧
      ∃ (b : ℕ → H) (T : H →* H), Chain b ∧ b 0 ≠ 1 ∧ closure (Set.range b) = ⊤ ∧
        (∀ i, T (b i) = b (i+1)) ∧ ForwardSimple T ∧ Function.Bijective T := by
  constructor
  · intro hi
    obtain ⟨G, _, h, a, r, ne⟩ := reverse_criterion.mp hi
    obtain ⟨L, _, H, b, T, rb, nb, gen, st, sur⟩ := translating h a r ne
    obtain ⟨M, nM, inv, keep, max⟩ := maximal_forward H b rb nb gen T
    let q := QuotientGroup.mk' M
    have onto : Function.Surjective q := QuotientGroup.mk'_surjective M
    let U := QuotientGroup.map M M T inv
    have step (x : L) : U (q x) = q (T x) := rfl
    have us : Function.Surjective U := by
      intro z
      obtain ⟨x, rfl⟩ := onto z
      obtain ⟨y, rfl⟩ := sur x
      exact ⟨q y, step y⟩
    have q0 : q (b 0) ≠ 1 := fun e ↦ keep ((QuotientGroup.eq_one_iff _).mp e)
    have simple : ForwardSimple U := by
      intro N nN stable
      have sub : M ≤ N.comap q := by
        have e : q.ker = M := QuotientGroup.ker_mk' _
        exact e.symm.le.trans (q.ker_le_comap _)
      have sta : N.comap q ≤ (N.comap q).comap T := by
        intro x hx
        exact stable hx
      rcases max _ (normal_comap q) sta sub with he | he
      · exact Or.inl (comap_injective onto (he.trans (QuotientGroup.ker_mk' _).symm))
      · exact Or.inr (comap_injective onto (he.trans (comap_top q).symm))
    refine ⟨L ⧸ M, inferInstance, Residual.five_of_surjective H q onto, q ∘ b, U,
      image b rb q, q0, ?_, ?_, simple, ?_, us⟩
    · rw [Set.range_comp, ← MonoidHom.map_closure, gen, Subgroup.map_top]
      exact MonoidHom.range_eq_top.mpr onto
    · exact fun i ↦ (step (b i)).trans (congrArg q (st i))
    · apply (MonoidHom.ker_eq_bot_iff _).mp
      have invK : U.ker ≤ U.ker.comap U := by
        intro z hz
        change U z ∈ U.ker
        rw [MonoidHom.mem_ker.mp hz]
        exact one_mem _
      rcases simple U.ker inferInstance invK with he | he
      · exact he
      obtain ⟨z,hz⟩ := us (q (b 0))
      exact (q0 (hz.symm.trans (MonoidHom.mem_ker.mp (show z ∈ U.ker by rw [he]; trivial)))).elim
  · rintro ⟨H, _, h, b, T, r, ne, _⟩
    exact consequence h b r ne

/-- A window of forward shifts of each nonidentity element normally generates. -/
theorem window (h : Five G) (a : ℕ → G) (r : Chain a)
    (gen : closure (Set.range a) = ⊤) (T : G →* G) (s : ForwardSimple T)
    (x : G) (nx : x ≠ 1) :
    ∃ d : ℕ, normalClosure {g | ∃ i < d, T^[i] x = g} = ⊤ := by
  let V : ℕ → Subgroup G := fun d ↦ normalClosure {g | ∃ i < d, T^[i] x = g}
  have vm : Monotone V := by
    intro m n hm
    apply normalClosure_mono
    rintro g ⟨i, hi, rfl⟩
    exact ⟨i, hi.trans_le hm, rfl⟩
  let L := ⨆ d, V d
  have nL : L.Normal := iSup_normal V
  have xm (i : ℕ) : T^[i] x ∈ L := by
    exact (le_iSup V (i+1)) (subset_normalClosure ⟨i, Nat.lt_succ_self i, rfl⟩)
  have st : L ≤ L.comap T := by
    apply iSup_le
    intro d
    apply normalClosure_le_normal
    rintro g ⟨i, _, rfl⟩
    change T (T^[i] x) ∈ L
    rw [← Function.iterate_succ_apply' T i x]
    exact xm _
  have top : L = ⊤ := by
    rcases s L nL st with he | he
    · have h0 : x ∈ L := xm 0
      rw [he, mem_bot] at h0
      exact (nx h0).elim
    exact he
  have mem : a 0 ∈ L := top.symm ▸ mem_top _
  obtain ⟨d,hd⟩ := (mem_iSup_of_directed vm.directed_le).mp mem
  exact ⟨d, normal_generator h a r gen (V d) 0 hd⟩

/-- One bound handles every starting index and every proper normal quotient. -/
theorem syndetic (h : Five G) (a : ℕ → G) (r : Chain a)
    (gen : closure (Set.range a) = ⊤) (T : G →* G) (s : ForwardSimple T)
    (sur : Function.Surjective T) (x : G) (nx : x ≠ 1) :
    ∃ d : ℕ, ∀ k : ℕ, ∀ N : Subgroup G, N.Normal → N ≠ ⊤ →
      ∃ i < d, T^[k+i] x ∉ N := by
  obtain ⟨d,hd⟩ := window h a r gen T s x nx
  refine ⟨d, ?_⟩
  intro k
  induction k with
  | zero =>
    intro N nN np
    by_contra! no
    apply np
    apply top_unique
    rw [← hd]
    apply normalClosure_le_normal
    rintro g ⟨i,hi,rfl⟩
    change T^[i] x ∈ N
    simpa only [zero_add] using no i hi
  | succ k ih =>
    intro N nN np
    have nc : N.comap T ≠ ⊤ :=
      fun e ↦ np (comap_injective sur (e.trans (comap_top T).symm))
    obtain ⟨i,hi,hu⟩ := ih _ (normal_comap T) nc
    refine ⟨i,hi,?_⟩
    rw [Nat.succ_add, Function.iterate_succ_apply']
    exact hu

end Burnside5.Burnside.Backwards

open Burnside5.Burnside.Backwards
#print axioms translating
#print axioms maximal_forward
#print axioms forward_criterion
#print axioms window
#print axioms syndetic
