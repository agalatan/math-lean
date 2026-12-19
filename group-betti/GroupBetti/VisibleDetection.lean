-- group-betti/GroupBetti/VisibleDetection.lean
import GroupBetti.OverlapHeat
import GroupBetti.VisibleCocycle

/-! # Uniform finite separation for the shifted coordinate tests

Positive-probability endpoints form the family of support words.
Their common stabilizer is finite and invariant under conjugation by
every positive-probability step, hence by the generated group.
-/
namespace GroupBetti.MW.Visible
open Finset Filter Real Overlap
open scoped ENNReal Classical
noncomputable section

variable {G Ω : Type*} [Group G] [Fintype Ω]

omit [Group G] in
theorem finite_level {r : ℝ≥0∞} (hr : r ≠ ∞) {b : G → ℝ} (hb : Memℓp b r)
    {c : ℝ} (hc : 0 < c) : {x : G | c ≤ |b x|}.Finite := by
  let p := max 1 r.toReal
  let q := ENNReal.ofReal p
  have hp : 0 < p := zero_lt_one.trans_le (le_max_left _ _)
  have he : q.toReal = p := ENNReal.toReal_ofReal hp.le
  have hq : r ≤ q := (ENNReal.toReal_le_toReal hr ENNReal.ofReal_ne_top).mp
    (by rw [he]; exact le_max_right _ _)
  have hq' : 0 < q.toReal := he.symm ▸ hp
  have hsm : ∀ᶠ x in cofinite, ‖b x‖ ^ q.toReal < c ^ q.toReal :=
    ((hb.of_exponent_ge hq).summable hq').tendsto_cofinite_zero.eventually
      (gt_mem_nhds (rpow_pos_of_pos hc _))
  rw [Filter.Eventually, Filter.mem_cofinite] at hsm
  exact hsm.subset fun x h => not_lt.mpr (rpow_le_rpow hc.le h hq'.le)

variable (μ : Overlap.Law Ω) (step : Ω → G)

def endpoint (i : ℕ) (u : G) : ℝ :=
  (μ.iid (Fin i)).pr (fun ω => walk step ω i = u)

theorem endpoint_prepend {i : ℕ} {u : G} (hu : 0 < endpoint μ step i u)
    {x : Ω} (hx : 0 < μ.w x) : 0 < endpoint μ step (i+1) (step x * u) := by
  unfold endpoint
  rw [endpoint_rec μ step i (fun g => g = step x * u)]
  apply lt_of_lt_of_le _ (single_le_sum (fun a _ => mul_nonneg (μ.pos a)
    ((μ.iid (Fin i)).nonneg _)) (mem_univ x))
  simpa only [mul_right_inj,endpoint] using mul_pos hx hu

theorem endpoint_step {x : Ω} (hx : 0 < μ.w x) : 0 < endpoint μ step 1 (step x) := by
  have h0 : 0 < endpoint μ step 0 1 := by simp [endpoint, Overlap.Law.pr, walk, Overlap.Law.iid]
  simpa only [mul_one] using endpoint_prepend μ step h0 hx

def PositiveStepsGenerate : Prop := Subgroup.closure {g : G | ∃ x, 0 < μ.w x ∧ step x = g} = ⊤

/-- Sufficient for separation to test only the positive words. -/
theorem distinguish (B : G → G → ℝ) (hB : HeatTransfer.RegularCocycle B)
    (hgen : PositiveStepsGenerate μ step)
    (hicc : ∀ h : G, h ≠ 1 → (Set.range fun g => g*h*g⁻¹).Infinite)
    (E : Set G) (hE : E.Finite)
    (hfix : ∀ h : G, (∀ i u, 0 < endpoint μ step i u → ∀ y, B u y = B u (h⁻¹*y)) → h ∈ E)
    {h : G} (hh : h ≠ 1) :
    ∃ i u, 0 < endpoint μ step i u ∧ ∃ y, B u y ≠ B u (h⁻¹*y) := by
  let K := {h : G | ∀ i u, 0 < endpoint μ step i u → ∀ y, B u y = B u (h⁻¹*y)}
  have hK : K.Finite := hE.subset (fun h => hfix h)
  have hm (s : G) (hs : s ∈ Subgroup.closure {g : G | ∃ x, 0 < μ.w x ∧ step x = g}) :
      Set.MapsTo (fun h => s⁻¹*h*s) K K := by
    induction hs using Subgroup.closure_induction with
    | mem s hs =>
      obtain ⟨x,hx,rfl⟩ := hs
      intro g hg i u hu y
      have h1 := hg 1 (step x) (endpoint_step μ step hx) (step x * y)
      have h2 := hg (i+1) (step x * u) (endpoint_prepend μ step hu hx) (step x * y)
      rw [hB, hB, h1, inv_mul_cancel_left] at h2
      simpa only [mul_inv_rev,inv_inv,mul_assoc] using add_left_cancel h2
    | one => intro g hg; simpa using hg
    | mul u v _ _ hu hv =>
      intro g hg
      simpa only [mul_inv_rev,mul_assoc] using hv (hu hg)
    | inv s _ hs =>
      have hinj : Function.Injective (fun g : G => s⁻¹*g*s) :=
        fun _ _ he => mul_left_cancel (mul_right_cancel he)
      have bij := (hK.injOn_iff_bijOn_of_mapsTo hs).mp hinj.injOn
      intro g hg
      obtain ⟨u,hu,rfl⟩ := bij.surjOn hg
      simpa [mul_assoc] using hu
  by_contra! hbad
  have hk : h ∈ K := hbad
  apply hicc _ hh
  refine hK.subset ?_
  rintro _ ⟨s,rfl⟩
  have hs := hm s⁻¹ (by unfold PositiveStepsGenerate at hgen; rw [hgen]; exact Subgroup.mem_top _) hk
  simpa only [inv_inv] using hs

structure Detection (B : G → G → ℝ) (Y : Finset G) (m : ℕ) (a : ℝ) : Prop where
  pos : 0 < a
  every : ∀ h : G, h ≠ 1 → ∃ y ∈ Y, ∃ i ≤ m, ∃ u,
    a ≤ endpoint μ step i u * |B u y - B u (h⁻¹*y)|

theorem detection (B : G → G → ℝ) (hB : HeatTransfer.RegularCocycle B)
    (hgen : PositiveStepsGenerate μ step)
    (hicc : ∀ h : G, h ≠ 1 → (Set.range fun g => g*h*g⁻¹).Infinite)
    {r : ℝ≥0∞} (hr : r ≠ ∞) (hmem : ∀ x, Memℓp (B (step x)) r)
    (hne : ∃ x y, 0 < μ.w x ∧ B (step x) y ≠ 0) :
    ∃ Y m a, Detection μ step B Y m a := by
  obtain ⟨x,y,hx,hy⟩ := hne
  let c := |B (step x) y| / 2
  have hc : 0 < c := half_pos (abs_pos.mpr hy)
  let E := {h : G | c ≤ |B (step x) (h⁻¹*y)|}
  have hE : E.Finite := (finite_level hr (hmem x) hc).preimage
    (show Function.Injective (fun h : G => h⁻¹*y) from
      fun _ _ he => inv_injective (mul_right_cancel he)).injOn
  have hfix (h : G) (hgood : ∀ i u, 0 < endpoint μ step i u → ∀ y, B u y = B u (h⁻¹*y)) :
      h ∈ E := by
    change c ≤ |B (step x) (h⁻¹*y)|
    rw [← hgood 1 (step x) (endpoint_step μ step hx)]
    unfold c
    linarith [abs_nonneg (B (step x) y)]
  have extend (D : Finset G) : ∃ (Y : Finset G) (m : ℕ) (a : ℝ), 0 < a ∧
      ∀ h : G, h ≠ 1 → (h ∉ E ∨ h ∈ D) → ∃ v ∈ Y, ∃ i ≤ m, ∃ u,
        a ≤ endpoint μ step i u * |B u v - B u (h⁻¹*v)| := by
    induction D using Finset.induction_on with
    | empty =>
      have hx' := endpoint_step μ step hx
      refine ⟨{y},1,endpoint μ step 1 (step x) * c,mul_pos hx' hc,?_⟩
      intro h _ hD
      have hne : h ∉ E := hD.resolve_right (notMem_empty _)
      have hm : |B (step x) (h⁻¹*y)| < c := lt_of_not_ge hne
      refine ⟨y,mem_singleton_self _,1,le_rfl,step x,mul_le_mul_of_nonneg_left ?_ hx'.le⟩
      have hl := abs_sub_abs_le_abs_sub (B (step x) y) (B (step x) (h⁻¹*y))
      unfold c at *
      linarith
    | insert g D _ ih =>
      obtain ⟨Y,m,a,ha,hD⟩ := ih
      by_cases hg : g = 1
      · refine ⟨Y,m,a,ha,fun h hh hmem => hD h hh ?_⟩
        simpa [hg,hh] using hmem
      obtain ⟨i,u,hu,v,hv⟩ := distinguish μ step B hB hgen hicc E hE hfix hg
      let b := endpoint μ step i u * |B u v - B u (g⁻¹*v)|
      have hb : 0 < b := mul_pos hu (abs_pos.mpr (sub_ne_zero.mpr hv))
      refine ⟨insert v Y,max i m,min b a,lt_min hb ha,?_⟩
      intro h hh hs
      by_cases he : h = g
      · subst h
        exact ⟨v,mem_insert_self _ _,i,le_max_left _ _,u,min_le_left _ _⟩
      obtain ⟨z,hz,j,hj,w,hw⟩ := hD h hh (by simpa [he] using hs)
      exact ⟨z,mem_insert_of_mem hz,j,hj.trans (le_max_right _ _),w,(min_le_right _ _).trans hw⟩
  obtain ⟨Y,m,a,ha,hs⟩ := extend hE.toFinset
  exact ⟨Y,m,a,ha,fun h hh => hs h hh (by simp [Set.Finite.mem_toFinset, or_iff_not_imp_left])⟩

end
end GroupBetti.MW.Visible
