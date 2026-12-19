-- group-betti/GroupBetti/Shortcut.lean
import GroupBetti.Chain
import GroupBetti.Overlap

/-! # The short subpath argument
All tests refer to the unshifted walk. A closed mixed relation would supply
a smaller and smaller interval of occurrences with a short closing edge.
The two sentinels allow coefficients at the very beginning and end.
-/

noncomputable section
namespace GroupBetti.MW
open Finset
open scoped Classical
variable {G I : Type*} [Group G]

def signal (f : G → ℝ) (g x : G) : ℝ := f (g⁻¹ * x) - f x

def level (f : G → ℝ) (P : I → ℕ → G) (y : G) (n : ℕ) (δ : ℝ)
    (u : I) : Finset ℕ :=
  (range (n+1)).filter fun r => δ < |signal f (P u n) (P u r * y)|

def along (P : I → ℕ → G) (n : ℕ) (E : Finset G) (v : I) : Finset G :=
  (range (n+1)).biUnion fun j => E.image (fun a => P v j * a)

/-- Only finitely many test labels are needed. D detects individual steps
and coefficients. E adds tests for the possible closing edges. -/
structure Tests (P : I → ℕ → G) (A : Finset G) (n M B t : ℕ)
    (len : G → ℕ) (f : G → ℝ) (y : G) (ε : ℝ) (D E J : Finset G) : Prop where
  start : ∀ u, P u 0 = 1
  pos : 0 ≤ ε
  tim : 1 ≤ t
  incl : D ⊆ E
  init : 1 ∈ J
  cut : ∀ a ∈ D, len (y * a⁻¹) ≤ B → y * a⁻¹ ∈ J
  step : ∀ u i, i < n → ∀ x, x ∉ D →
    |signal f ((P u i)⁻¹ * P u (i+1)) x| ≤ ε
  cf : ∀ c ∈ A, ∀ x, x ∉ D → |signal f c x| ≤ ε ∧ |signal f c⁻¹ x| ≤ ε
  endpt : ∀ c ∈ J, ∀ x, x ∉ E → |signal f c x| ≤ ε
  vis : ∀ u, 2 * (2 * (4 * t + 1)) <
    (level f P y n (((M:ℝ)+2)*(2*n+2)*ε) u).card
  fixed : ∀ u, Overlap.GoodFixed (P u) y n t E
  off : ∀ u v, u ≠ v → Overlap.GoodFixed (P u) y n t (along P n E v)
  self : ∀ u, Overlap.GoodSelf (P u) y n t B E len

namespace Chain
variable {P : I → ℕ → G} {A : Finset G} {n d B t M : ℕ}
    {len : G → ℕ} {f : G → ℝ} {y : G} {ε : ℝ} {D E J : Finset G}
    (C : Chain P A n d)

structure Within (len : G → ℕ) (B : ℕ) : Prop where
  dist : ∀ i j r s, i ≤ d+1 → j ≤ d+1 → r ≤ n → s ≤ n →
    len ((C.vertex i r)⁻¹ * C.vertex j s) ≤ B
  rel : ∀ i j, 1 ≤ i → i ≤ d → 1 ≤ j → j ≤ d →
    len ((C.anchor i)⁻¹ * C.anchor j) ≤ B

def chord (J : Finset G) (i j : ℕ) : Prop :=
  i+2 ≤ j ∧ j ≤ d+1 ∧ ∃ r ≤ n, ∃ s ≤ n, (C.vertex i r)⁻¹ * C.vertex j s ∈ J

def hits (D : Finset G) (i : ℕ) (x : G) : Prop :=
  ∃ r ≤ n, ∃ a ∈ D, x = C.vertex i r * a


theorem bad_card (h : Tests P A n M B t len f y ε D E J)
    (hb : C.Within len B) (k i : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d)
    (had : i+1 = k ∨ i = k+1) :
    ((range (n+1)).filter fun r => C.hits E i
      (C.vertex k r * y)).card ≤ 2 * (4 * t + 1) := by
  have vk (r : ℕ) : C.vertex k r = C.anchor k * P (C.who k) r := by
    simp [vertex, show k ≠ 0 by omega, show k ≠ d+1 by omega]
  by_cases hi : i = 0 ∨ i = d + 1
  · have he := Overlap.fixed_hits (P (C.who k)) y n t E h.tim
      (h.fixed _) (C.anchor k)⁻¹
    refine le_trans (card_le_card ?_) (he.trans (by omega))
    intro r hr
    obtain ⟨hr, a, -, b, hb', H⟩ := mem_filter.mp hr
    have vi : C.vertex i a = 1 := ite_eq_left hi
    rw [vk, vi, one_mul, mul_assoc] at H
    exact mem_filter.mpr ⟨hr,b,hb', by rw [← H, inv_mul_cancel_left]⟩
  have vi (a : ℕ) : C.vertex i a = C.anchor i * P (C.who i) a := ite_eq_right hi
  let g := (C.anchor k)⁻¹ * C.anchor i
  have eq (r a : ℕ) (b : G) (H : C.vertex k r * y = C.vertex i a * b) :
      P (C.who k) r * y = g * P (C.who i) a * b := by
    rw [vk, vi, mul_assoc] at H
    apply mul_left_cancel (a := C.anchor k)
    rw [H]
    unfold g
    group
  by_cases hw : C.who k = C.who i
  · have hg : g ≠ 1 := by
      intro hg
      have ha : C.anchor k = C.anchor i := inv_mul_eq_one.mp hg
      rcases had with had|had
      · subst k
        exact C.adj i (by omega) (by omega) hw.symm ha.symm
      · subst i
        exact C.adj k hk (by omega) hw ha
    have he := Overlap.self_hits (P (C.who k)) y n t B E len h.tim
      (h.self _) g hg (hb.rel k i hk hkd (by omega) (by omega))
    refine le_trans (card_le_card ?_) he
    intro r hr
    obtain ⟨hr,a,ha,b,hb',H⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hr,a,ha,b,hb',by rw [eq r a b H, hw]⟩
  · have he := Overlap.fixed_hits (P (C.who k)) y n t (along P n E (C.who i))
      h.tim (h.off _ _ hw) g
    refine le_trans (card_le_card ?_) (he.trans (by omega))
    intro r hr
    obtain ⟨hr,a,ha,b,hb',H⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨hr, P (C.who i) a * b, ?_, by rw [eq r a b H, mul_assoc]⟩
    exact mem_biUnion.mpr ⟨a,mem_range.mpr (by omega),mem_image.mpr ⟨b,hb',rfl⟩⟩


def valAt (f : G → ℝ) (x : G) (i j : ℕ) : ℝ := f ((C.vertex i j)⁻¹ * x)

theorem avoidAt {i : ℕ} {x : G} (h : ¬ C.hits D i x) {r : ℕ} (hr : r ≤ n) :
    (C.vertex i r)⁻¹ * x ∉ D := by
  intro ha
  exact h ⟨r, hr, _, ha, (mul_inv_cancel_left _ _).symm⟩

theorem travel (h : Tests P A n M B t len f y ε D E J)
    {i : ℕ} {x : G} (hi : 1 ≤ i) (hd : i ≤ d) (hu : ¬ C.hits D i x)
    (j : ℕ) (hj : j ≤ n) :
    |C.valAt f x i j - C.valAt f x i 0| ≤ (j:ℝ)*ε := by
  have v (s : ℕ) : C.vertex i s = C.anchor i * P (C.who i) s := by
    unfold vertex
    rw [ite_eq_right (by omega)]
  induction j with
  | zero => simp
  | succ j ih =>
    have diff : |C.valAt f x i (j+1) - C.valAt f x i j| ≤ ε := by
      have hh := h.step (C.who i) j hj _ (C.avoidAt hu (r:=j) (by omega))
      have he : (P (C.who i) j)⁻¹ * P (C.who i) (j+1) =
          (C.vertex i j)⁻¹ * C.vertex i (j+1) := by rw [v, v]; group
      rw [he, signal, mul_inv_rev, mul_assoc, inv_inv, mul_inv_cancel_left] at hh
      exact hh
    exact (abs_sub_le _ (C.valAt f x i j) _).trans (by
      rw [Nat.cast_succ]; linarith [ih (by omega)])

theorem partial_bound (h : Tests P A n M B t len f y ε D E J)
    {i : ℕ} {x : G} (hd : i ≤ d+1) (hu : ¬ C.hits D i x)
    (a b : ℕ) (ha : a ≤ n ∨ a = C.enter i ∨ a = C.leave i)
    (hb : b ≤ n ∨ b = C.enter i ∨ b = C.leave i) :
    |C.valAt f x i a - C.valAt f x i b| ≤ (2*n:ℝ)*ε := by
  by_cases hi : i = 0 ∨ i = d+1
  · have := h.pos
    simp [valAt, vertex, hi]; positivity
  have hor := C.orient i (by omega) (by omega)
  have tr := C.travel h (i:=i) (by omega) (by omega) hu
  have aux (r : ℕ) (hr : r ≤ n) : |C.valAt f x i r - C.valAt f x i 0| ≤ (n:ℝ)*ε :=
    (tr r hr).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) h.pos)
  refine (abs_sub_le _ (C.valAt f x i 0) _).trans ?_
  rw [abs_sub_comm (C.valAt f x i 0)]
  linarith [aux a (by omega), aux b (by omega)]

theorem gap_mem (i : ℕ) (hi : i ≤ d) :
    (C.vertex i (C.leave i))⁻¹ * C.vertex (i+1) (C.enter (i+1)) ∈ A := by
  simpa [vertex, show i ≠ d+1 by omega] using C.gap i hi

theorem gap_bound (h : Tests P A n M B t len f y ε D E J)
    {i : ℕ} {x : G} (hi : i ≤ d)
    (hu : ¬ C.hits D i x ∨ ¬ C.hits D (i+1) x) :
    |C.valAt f x i (C.leave i) - C.valAt f x (i+1) (C.enter (i+1))| ≤ ε := by
  have a := C.gap_mem i hi
  have good (j r : ℕ) (hj : j ≤ d+1)
      (hr : r = C.enter j ∨ r = C.leave j) (hn : ¬ C.hits D j x) :
      (C.vertex j r)⁻¹ * x ∉ D := by
    by_cases hz : j = 0 ∨ j = d+1
    · simpa [vertex, hz] using C.avoidAt hn (r:=0) (by omega)
    have := C.orient j (by omega) (by omega)
    exact C.avoidAt hn (by omega)
  rcases hu with hu|hu
  · have hh := (h.cf _ a _ (good i (C.leave i) (by omega) (.inr rfl) hu)).1
    rw [signal, mul_inv_rev, mul_assoc, inv_inv, mul_inv_cancel_left, abs_sub_comm] at hh
    exact hh
  · have hh := (h.cf _ a _ (good (i+1) (C.enter (i+1)) (by omega) (.inl rfl) hu)).2
    rw [signal, inv_inv, mul_assoc, mul_inv_cancel_left] at hh
    exact hh


/-- From the exit of the mark across any number of quiet occurrences,
including a possible partial last one. -/
theorem tail (h : Tests P A n M B t len f y ε D E J)
    {k j : ℕ} {x : G} (hkj : k < j) (hj : j ≤ d+1)
    (hu : ∀ i, k < i → i ≤ j → ¬ C.hits D i x)
    (s : ℕ) (hs : s ≤ n ∨ s = C.leave j) :
    |C.valAt f x k (C.leave k) - C.valAt f x j s| ≤ (j:ℝ)*(2*n+1)*ε := by
  induction j generalizing s with
  | zero => omega
  | succ j ih =>
    have hq := hu (j+1) hkj le_rfl
    have mid : |C.valAt f x k (C.leave k) - C.valAt f x j (C.leave j)| ≤
        (j:ℝ)*(2*n+1)*ε := by
      rcases (show k = j ∨ k < j by omega) with hh|hh
      · subst j
        have := h.pos
        simp; positivity
      exact ih hh (by omega) (fun i a b => hu i a (by omega)) _ (.inr rfl)
    have g := C.gap_bound h (i:=j) (by omega) (.inr hq)
    have e := C.partial_bound h hj hq (C.enter (j+1)) s (.inr (.inl rfl)) (by tauto)
    have tr := (abs_sub_le (C.valAt f x k (C.leave k)) (C.valAt f x j (C.leave j))
      (C.valAt f x (j+1) s)).trans (add_le_add mid
        ((abs_sub_le _ (C.valAt f x (j+1) (C.enter (j+1))) _).trans (add_le_add g e)))
    rw [Nat.cast_succ]; linarith

theorem signal_eq (h : Tests P A n M B t len f y ε D E J)
    {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) (r : ℕ) :
    let x := C.vertex k r * y
    |signal f (P (C.who k) n) (P (C.who k) r * y)| =
      |C.valAt f x k (C.leave k) - C.valAt f x k (C.enter k)| := by
  have v (s : ℕ) : C.vertex k s = C.anchor k * P (C.who k) s := by
    simp [vertex, show k ≠ 0 by omega, show k ≠ d+1 by omega]
  dsimp only [signal,valAt]
  rcases C.orient k hk hkd with ⟨a,b⟩|⟨a,b⟩
  · simp [v, a, b, h.start, mul_assoc]
  · rw [abs_sub_comm]
    simp [v, a, b, h.start, mul_assoc]

theorem chord_bound (h : Tests P A n M B t len f y ε D E J)
    (hd : d ≤ M) {i j r s : ℕ} {x : G} (hij : i+2 ≤ j) (hj : j ≤ d+1)
    (hr : r ≤ n) (hs : s ≤ n) (hc : (C.vertex i r)⁻¹ * C.vertex j s ∈ J)
    (hi : ¬ C.hits E i x) (hu : ∀ l, i+1 < l → l ≤ j → ¬ C.hits D l x) :
    |C.valAt f x (i+1) (C.leave (i+1)) - C.valAt f x (i+1) (C.enter (i+1))| ≤
      ((M:ℝ)+2)*(2*n+2)*ε := by
  have he := h.endpt _ hc _ (C.avoidAt hi hr)
  rw [signal, mul_inv_rev, mul_assoc, inv_inv, mul_inv_cancel_left] at he
  change |C.valAt f x j s - C.valAt f x i r| ≤ ε at he
  have hh : ¬ C.hits D i x := by
    rintro ⟨a,ha,b,hb,hx⟩
    exact hi ⟨a,ha,b,h.incl hb,hx⟩
  have hr' := C.partial_bound h (i:=i) (by omega) hh r (C.leave i) (.inl hr) (.inr (.inr rfl))
  have hg := C.gap_bound h (i:=i) (by omega) (.inl hh)
  have ht := C.tail h (k:=i+1) (by omega) hj hu s (.inl hs)
  refine (abs_sub_le _ (C.valAt f x j s) _).trans ?_
  refine (add_le_add ht ((abs_sub_le _ (C.valAt f x i r) _).trans
    (add_le_add he ((abs_sub_le _ (C.valAt f x i (C.leave i)) _).trans
      (add_le_add hr' hg))))).trans ?_
  have hreal : (j:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast (show j ≤ M+1 by omega)
  have ha := h.pos
  have hu' := mul_le_mul_of_nonneg_right hreal (show 0 ≤ (2*n+1:ℝ)*ε by positivity)
  have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) ha
  linarith


/-- The deterministic heart of Theorem 2. Choose a bridge of minimal
occurrence span. Mark the first complete occurrence on its right.
An interior test off the two neighboring translates must force a shorter
bridge or contradict the sum of small increments around the circuit. -/
theorem shortcut (h : Tests P A n M B t len f y ε D E J)
    (hb : C.Within len B) (hd : 1 ≤ d) (hd' : d ≤ M) : False := by
  let R (l : ℕ) := ∃ i j, j - i = l ∧ C.chord J i j
  have hex : ∃ l, R l := by
    refine ⟨d+1, 0, d+1, rfl, by omega, le_rfl, 0, by omega, 0, by omega, ?_⟩
    simpa [vertex] using h.init
  obtain ⟨i,j,heq,hij,hj,r,hr,s,hs,hc⟩ := Nat.find_spec hex
  have hk : i+1 ≤ d := by omega
  let bad (l : ℕ) := (range (n+1)).filter fun a => C.hits E l (C.vertex (i+1) a * y)
  have size : (bad i ∪ bad (i+2)).card ≤ 2 * (2 * (4 * t + 1)) := by
    have h₁ := C.bad_card h hb (i+1) i (by omega) hk (.inl rfl)
    have h₂ := C.bad_card h hb (i+1) (i+2) (by omega) hk (.inr rfl)
    exact (card_union_le _ _).trans ((add_le_add h₁ h₂).trans (by omega))
  obtain ⟨a, ha, ho⟩ := not_subset.mp (show ¬level f P y n (((M:ℝ)+2)*(2*n+2)*ε)
      (C.who (i+1)) ⊆ bad i ∪ bad (i+2) from
    fun hsub => (not_lt.mpr ((card_le_card hsub).trans size)) (h.vis _))
  obtain ⟨ha',large⟩ := mem_filter.mp ha
  let x := C.vertex (i+1) a * y
  have left : ¬ C.hits E i x :=
    fun z => ho (mem_union.mpr (.inl (mem_filter.mpr ⟨ha',z⟩)))
  have right : ¬ C.hits E (i+2) x :=
    fun z => ho (mem_union.mpr (.inr (mem_filter.mpr ⟨ha',z⟩)))
  have quiet : ∀ l, i+1 < l → l ≤ j → ¬ C.hits D l x := by
    rintro l hl hlj ⟨b,hb',z,hz,hx⟩
    by_cases hnear : l = i+2
    · subst l
      exact right ⟨b,hb',z,h.incl hz,hx⟩
    have hm : (C.vertex (i+1) a)⁻¹ * C.vertex l b = y * z⁻¹ := by
      unfold x at hx
      rw [eq_mul_inv_of_mul_eq hx.symm]
      group
    have ha'' : a ≤ n := Nat.le_of_lt_succ (mem_range.mp ha')
    have hlen := hb.dist (i+1) l a b (by omega) (by omega) ha'' hb'
    have hnew : R (l - (i+1)) := by
      refine ⟨i+1,l,rfl,by omega,by omega,a,ha'',b,hb',?_⟩
      rw [hm] at hlen ⊢
      exact h.cut z hz hlen
    exact Nat.find_min hex (by omega) hnew
  rw [C.signal_eq h (by omega) hk] at large
  exact (not_lt.mpr (C.chord_bound h hd' hij hj hr hs hc left quiet)) large

end Chain
end GroupBetti.MW
