-- codex-2f29, ordinary Burnside problem
import LocalActions

/-!
# Derived length detected by local power tests

A fixed word in the preimage of the finite residual is indistinguishable
on a ball from a word in the j-th derived subgroup of that preimage.
Each extra derived step costs a constant amount of the radius.
-/

namespace Burnside5.Burnside.LocalActions.Depth
open Subgroup Residual TwoPositions
open scoped commutatorElement

def pre : Subgroup F := (K Free.B).comap Free.π

def layer {G : Type} [Group G] (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | j + 1 => ⁅layer H j, layer H j⁆

private theorem mono {m n : ℕ} (h : m ≤ n) : ball m ⊆ ball n := by
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨l, hl.trans h, rfl⟩

private theorem plus {m n : ℕ} {u v : F} (hu : u ∈ ball m) (hv : v ∈ ball n) :
    u * v ∈ ball (m + n) := by
  obtain ⟨l, hl, rfl⟩ := hu
  obtain ⟨k, hk, rfl⟩ := hv
  exact ⟨l ++ k, by rw [List.length_append]; omega, rfl⟩

private theorem neg {m : ℕ} {u : F} (hu : u ∈ ball m) : u⁻¹ ∈ ball m := by
  obtain ⟨l, hl, rfl⟩ := hu
  exact ⟨FreeGroup.invRev l, by rw [FreeGroup.invRev_length]; exact hl, rfl⟩

private theorem size (u : F) : ∃ m, u ∈ ball m := by
  refine Quot.inductionOn u ?_
  intro l
  exact ⟨l.length, l, le_rfl, rfl⟩

variable {Ω : Type} {ρ : F →* Equiv.Perm Ω} {p : Ω} {m n : ℕ} {u v x y : F}

def Agrees (ρ : F →* Equiv.Perm Ω) (p : Ω) (m : ℕ) (u v : F) : Prop :=
  ∀ z ∈ ball m, ρ u (ρ z p) = ρ v (ρ z p)

private theorem shrink (h : Agrees ρ p n u v) (le : m ≤ n) : Agrees ρ p m u v :=
  fun z hz ↦ h z (mono le hz)

private theorem prod_agree {a : ℕ} (hv : v ∈ ball a)
    (hu : Agrees ρ p (a + m) u x) (h : Agrees ρ p m v y) :
    Agrees ρ p m (u * v) (x * y) := by
  intro z hz
  have e := hu _ (plus hv hz)
  rw [map_mul, Equiv.Perm.mul_apply] at e
  rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, e, h z hz]

private theorem inv_agree {a : ℕ} (hu : u ∈ ball a)
    (h : Agrees ρ p (a + m) u x) : Agrees ρ p m u⁻¹ x⁻¹ := by
  intro z hz
  have e := h _ (plus (neg hu) hz)
  rw [map_mul, map_inv, Equiv.Perm.mul_apply] at e
  have t : ρ u ((ρ u)⁻¹ (ρ z p)) = ρ z p := Equiv.apply_symm_apply _ _
  rw [t] at e
  rw [map_inv, map_inv]
  exact (Equiv.Perm.inv_eq_iff_eq.mpr e).symm

private theorem bracket_agree {a b : ℕ} (hu : u ∈ ball a) (hv : v ∈ ball b)
    (hx : Agrees ρ p (a+b+a+b+m) u x) (hy : Agrees ρ p (a+b+a+b+m) v y) :
    Agrees ρ p m ⁅u, v⁆ ⁅x, y⁆ := by
  rw [commutatorElement_def, commutatorElement_def]
  apply prod_agree (neg hv) _ (inv_agree hv (shrink hy (by omega)))
  apply prod_agree (neg hu) _ (inv_agree hu (shrink hx (by omega)))
  exact prod_agree hv (shrink hx (by omega)) (shrink hy (by omega))

def Traces (ρ : F →* Equiv.Perm Ω) (p : Ω) (m : ℕ) (H : Subgroup F) (u : F) : Prop :=
  ∃ x ∈ H, Agrees ρ p m u x

private def Budget (S : Set F) (op : Subgroup F → Subgroup F) (u : F) (c : ℕ) : Prop :=
  ∀ {Ω : Type} {ρ : F →* Equiv.Perm Ω} {p : Ω} {n m : ℕ} {H : Subgroup F},
    Test n ρ p → 3 * (c + m) ≤ n → (∀ s ∈ S, Traces ρ p (c + m) H s) →
    Traces ρ p m (op H) u

private theorem restrictTraces {H : Subgroup F} (h : Traces ρ p n H u) (le : m ≤ n) :
    Traces ρ p m H u := by
  obtain ⟨w, hw, he⟩ := h
  exact ⟨w, hw, shrink he le⟩

private def within (S : Set F) (op : Subgroup F → Subgroup F) : Subgroup F where
  carrier := {g | ∃ d, Budget S op g d}
  one_mem' := ⟨0, fun {_ _ _ _ _ H} _ _ _ ↦ ⟨1, (op H).one_mem, fun _ _ ↦ rfl⟩⟩
  mul_mem' {u v} hu hv := by
    obtain ⟨c, hc⟩ := hu
    obtain ⟨d, hd⟩ := hv
    obtain ⟨a, ha⟩ := size v
    refine ⟨c+d+a, ?_⟩
    intro Ω ρ p n m H ht le h
    obtain ⟨x, hx, ex⟩ := hc (m := a+m) (H := H) ht (by omega)
      (fun s hs ↦ restrictTraces (h s hs) (by omega))
    obtain ⟨y, hy, ey⟩ := hd (m := m) (H := H) ht (by omega)
      (fun s hs ↦ restrictTraces (h s hs) (by omega))
    exact ⟨x*y, (op H).mul_mem hx hy, prod_agree ha ex ey⟩
  inv_mem' {u} hu := by
    obtain ⟨c, hc⟩ := hu
    obtain ⟨a, ha⟩ := size u
    refine ⟨c+a, ?_⟩
    intro Ω ρ p n m H ht le h
    obtain ⟨x, hx, ex⟩ := hc (m := a+m) (H := H) ht (by omega)
      (fun s hs ↦ restrictTraces (h s hs) (by omega))
    exact ⟨x⁻¹, (op H).inv_mem hx, inv_agree ha ex⟩

private theorem include_set (S : Set F) : closure S ≤ within S id := by
  apply (closure_le _).mpr
  intro s hs
  refine ⟨0, ?_⟩
  intro Ω ρ p n m H _ _ h
  simpa only [zero_add, id_eq] using h s hs

private theorem step_set (S : Set F) :
    ⁅within S id, within S id⁆ ≤ within S (fun H ↦ ⁅H, H⁆) := by
  apply commutator_le.mpr
  intro u hu v hv
  obtain ⟨c, hc⟩ := hu
  obtain ⟨d, hd⟩ := hv
  obtain ⟨a, ha⟩ := size u
  obtain ⟨b, hb⟩ := size v
  refine ⟨c+d+(a+b+a+b), ?_⟩
  intro Ω ρ p n m H ht le h
  obtain ⟨x, hx, ex⟩ := hc (m := a+b+a+b+m) (H := H) ht (by omega)
    (fun s hs ↦ restrictTraces (h s hs) (by omega))
  obtain ⟨y, hy, ey⟩ := hd (m := a+b+a+b+m) (H := H) ht (by omega)
    (fun s hs ↦ restrictTraces (h s hs) (by omega))
  exact ⟨⁅x,y⁆, commutator_mem_commutator hx hy, bracket_agree ha hb ex ey⟩

private theorem powers (S : Set F) (op : Subgroup F → Subgroup F) (w : F) :
    w ^ 5 ∈ within S op := by
  obtain ⟨a, ha⟩ := size w
  refine ⟨a, ?_⟩
  intro Ω ρ p n m H ht le _
  refine ⟨1, (op H).one_mem, ?_⟩
  intro z hz
  have ez := ht.loops (z⁻¹ * w * z) (mono (by omega) (plus (plus (neg hz) ha) hz))
  have eq : (z⁻¹ * w * z) ^ 5 = z⁻¹ * w ^ 5 * z := by
    simp only [pow_succ, pow_zero, mul_assoc, mul_inv_cancel_left, one_mul]
  rw [eq, map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    Equiv.Perm.inv_eq_iff_eq] at ez
  rw [map_one, Equiv.Perm.one_apply]
  exact ez

private theorem kernel (S : Set F) (op : Subgroup F → Subgroup F) :
    Free.π.ker ≤ within S op := by
  have eq : Free.π.ker = Free.relations := QuotientGroup.ker_mk' _
  rw [eq, ← PositiveLoops.stages]
  apply iSup_le
  intro n
  apply (closure_le _).mpr
  rintro _ ⟨s, u, _, rfl⟩
  have e : PositiveLoops.loop s u = cj (PositiveLoops.positive u) (PositiveLoops.positive s) ^ 5 := by
    unfold PositiveLoops.loop cj
    simp only [pow_succ, pow_zero, mul_assoc, mul_inv_cancel_left, one_mul]
  rw [e]
  exact powers S op _

private theorem finite_index : (K Free.B).FiniteIndex :=
  (PC.residual_bound_of_step PC.step Free.five Free.generated).1

private theorem step_pre (S : Set F) (gen : closure S = pre) :
    pre ≤ within S (fun H ↦ ⁅H,H⁆) := by
  have := finite_index
  have := Residual.perfect Free.five
  have e : pre.map Free.π = K Free.B :=
    map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective Free.relations) _
  have f : (⁅pre,pre⁆).map Free.π = K Free.B := by
    rw [map_commutator, e, commutator_eq_self]
  have sub : pre ≤ within S id := gen ▸ include_set S
  have g : pre = ⁅pre,pre⁆ ⊔ Free.π.ker := by
    rw [← comap_map_eq, f]; rfl
  rw [g]
  exact sup_le ((commutator_mono sub sub).trans (step_set S)) (kernel _ _)

private theorem generators (w : F) (hw : w ∈ pre) :
    ∃ S : Set F, closure S = pre ∧ S.Finite ∧ w ∈ S := by
  have := finite_index
  have : pre.FiniteIndex := by unfold pre; infer_instance
  have : Group.FG F :=
    Group.fg_iff.mpr ⟨_, FreeGroup.closure_range_of Bool, Set.finite_range _⟩
  obtain ⟨S, hs, fin⟩ := pre.fg_iff.mp ((Group.fg_iff_subgroup_fg pre).mp inferInstance)
  refine ⟨insert w S, le_antisymm ?_ ?_, fin.insert _, Set.mem_insert _ _⟩
  · apply (closure_le _).mpr
    exact Set.insert_subset hw ((closure_le _).mp hs.le)
  · exact hs.ge.trans (closure_mono (Set.subset_insert _ _))

private theorem uniform (S : Set F) (gen : closure S = pre) (fin : S.Finite) :
    ∃ C : ℕ, ∀ s ∈ S, Budget S (fun H ↦ ⁅H,H⁆) s C := by
  classical
  have e (s : S) : ∃ c, Budget S (fun H ↦ ⁅H,H⁆) s.val c :=
    step_pre S gen (gen ▸ subset_closure s.property)
  choose c hc using e
  have : Finite S := fin
  obtain ⟨C, hC⟩ := (Set.finite_range c).exists_le
  refine ⟨C, ?_⟩
  intro s hs Ω ρ p n m H ht le h
  have b := hC _ (Set.mem_range_self (f := c) ⟨s,hs⟩)
  exact hc ⟨s,hs⟩ (H := H) ht (by omega) (fun u hu ↦ restrictTraces (h u hu) (by omega))

/-- The extra radius per derived step is independent of the action and of the depth. -/
theorem approximate (w : F) (hw : w ∈ pre) :
    ∃ C : ℕ, ∀ {Ω : Type} {ρ : F →* Equiv.Perm Ω} {p : Ω} {n m j : ℕ},
      Test n ρ p → 3 * (C * j + m) ≤ n → Traces ρ p m (layer pre j) w := by
  obtain ⟨S, gen, fin, hsw⟩ := generators w hw
  obtain ⟨C, hc⟩ := uniform S gen fin
  refine ⟨C, ?_⟩
  intro Ω ρ p n m j ht le
  suffices all : ∀ s ∈ S, Traces ρ p m (layer pre j) s from all _ hsw
  induction j generalizing m with
  | zero =>
    intro s hs
    exact ⟨s, show s ∈ pre from gen ▸ subset_closure hs, fun _ _ ↦ rfl⟩
  | succ j ih =>
    rw [Nat.mul_succ] at le
    intro s hs
    exact hc s hs ht (by omega) (ih (m := C+m) (by omega))

def displacement : F := target 4 * (testWord a t 4)⁻¹

theorem in_pre : displacement ∈ pre := by
  have := finite_index
  let f := (QuotientGroup.mk' (K Free.B)).comp Free.π
  have five := five_of_surjective Free.five (QuotientGroup.mk' (K Free.B))
    (QuotientGroup.mk'_surjective _)
  have comm := Fourth.commutes_of_finite five (f a) (f t)
  have nat : f (testWord a t 4) = testWord (f a) (f t) 4 := by
    simp only [testWord, Engel.naturality, cj, map_inv, map_mul]
  have eq : f (target 4) = f (testWord a t 4) := by
    rw [target, cj, map_mul, map_mul, map_inv, nat]
    exact Triangle.cj_fix comm
  change Free.π displacement ∈ K Free.B
  apply (QuotientGroup.eq_one_iff _).mp
  change f displacement = 1
  rw [displacement, map_mul, map_inv, eq, mul_inv_cancel]

private theorem moves (ht : Test n ρ p) (mv : ρ (target 4) p ≠ p) :
    ρ displacement p ≠ p := by
  let U : Subgroup F :=
    { carrier := {g | ρ g p = p}
      one_mem' := by simp
      mul_mem' := by
        intro g h hg hh
        change ρ g p = p at hg
        change ρ h p = p at hh
        change ρ (g * h) p = p
        rw [map_mul, Equiv.Perm.mul_apply, hh, hg]
      inv_mem' := by
        intro g hg
        change ρ g p = p at hg
        change ρ g⁻¹ p = p
        rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hg] }
  have le : closure ({b, c} : Set F) ≤ U :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨ht.left, ht.right⟩)
  intro h
  have hm := U.mul_mem (show displacement ∈ U from h) (le (in_edge a t 4))
  rw [displacement, inv_mul_cancel_right] at hm
  exact mv hm

private theorem image (H : Subgroup F) (ρ : F →* Equiv.Perm Ω) (j : ℕ) :
    (layer H j).map ρ = layer (H.map ρ) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [layer, map_commutator, ih, layer]

/-- At each tested depth the residual image still moves the base point,
even after passing to that many derived subgroups. The set can be infinite. -/
theorem derived_moves :
    ∃ C : ℕ, ∀ {Ω : Type} {ρ : F →* Equiv.Perm Ω} {p : Ω} {n j : ℕ},
      Test n ρ p → ρ (target 4) p ≠ p → C * j ≤ n →
      ∃ g ∈ layer (pre.map ρ) j, g p = ρ displacement p ∧ g p ≠ p := by
  obtain ⟨C, hC⟩ := approximate displacement in_pre
  refine ⟨3*C, ?_⟩
  intro Ω ρ p n j ht mv le
  rw [Nat.mul_assoc] at le
  obtain ⟨u, hu, he⟩ := hC (m := 0) (j := j) ht (by omega)
  have eq := he 1 ⟨[], le_rfl, rfl⟩
  rw [map_one, Equiv.Perm.one_apply] at eq
  rw [← image]
  exact ⟨ρ u, ⟨u, hu, rfl⟩, eq.symm, eq ▸ moves ht mv⟩

/-- No sequence of witnesses with a bounded derived length suffices. -/
theorem obstruction :
    ∃ C : ℕ, ∀ {Ω : Type} {ρ : F →* Equiv.Perm Ω} {p : Ω} {n j : ℕ},
      Test n ρ p → ρ (target 4) p ≠ p → layer (pre.map ρ) j = ⊥ → n < C * j := by
  obtain ⟨C, hC⟩ := derived_moves
  refine ⟨C, ?_⟩
  intro Ω ρ p n j ht mv bot
  by_contra! h
  obtain ⟨g, hg, _, bad⟩ := hC ht mv h
  rw [bot, mem_bot] at hg
  exact bad (by rw [hg]; rfl)

end Burnside5.Burnside.LocalActions.Depth
