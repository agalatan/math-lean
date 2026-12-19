-- group-betti/GroupBetti/HaarReturns.lean
import GroupBetti.Fourier
import GroupBetti.ChainWordSequence

/-! # Products of two returning conjugates

Write dᵢ = uᵢ h uᵢ⁻¹. On replacing a letter by dᵢ dⱼ, isolate the dⱼ
terms. For sufficiently large i every coefficient between them survives.
Alternation in j then tests the original word, even if h has finite order.
-/
namespace GroupBetti.MW.Fourier
open Filter Finset
open scoped Classical

variable {G : Type*} [Group G] {u : ℕ → G} {h : G}

private def beforeD (d : G) (a : Letter G Unit) := a.1 * (if a.2.2 then d else 1)
private def afterD (d : G) (a : Letter G Unit) := if a.2.2 then 1 else d⁻¹
private def signD (h : G) (a : Letter G Unit) := if a.2.2 then h else h⁻¹

private theorem factorD (d t h : G) (a : Letter G Unit) :
    part (fun _ => d * conj t h) a =
      beforeD d a * conj t (signD h a) * afterD d a := by
  rcases a with ⟨x, _, b⟩
  cases b <;> simp [part, signed, beforeD, afterD, signD, conj, mul_assoc]

private theorem signD_ne (hh : h ≠ 1) (a : Letter G Unit) : signD h a ≠ 1 := by
  unfold signD
  split
  · exact hh
  · exact inv_ne_one.mpr hh

private theorem gapD (hu : Alternates u) (hh : h ≠ 1) (a b : Letter G Unit)
    (link : Linked a b) :
    ∀ᶠ i in atTop, afterD (conj (u i) h) a * beforeD (conj (u i) h) b ≠ 1 := by
  rcases a with ⟨x, ⟨⟩, r⟩
  rcases b with ⟨y, ⟨⟩, s⟩
  filter_upwards [hu.escape hh y, hu.escape hh y⁻¹] with i hi hi'
  cases r <;> cases s <;> simp [Linked] at link <;>
    simp [beforeD, afterD, Ne.symm hi, mul_eq_one_iff_eq_inv', hi', link]

private def gapsD (d h : G) : Letter G Unit → List (Letter G Unit) → List (G × G)
  | _, [] => []
  | a, b :: w => (afterD d a * beforeD d b, signD h b) :: gapsD d h b w

private def lastD (d : G) : Letter G Unit → List (Letter G Unit) → G
  | a, [] => afterD d a
  | _, b :: w => lastD d b w

private theorem gapsD_ne (hu : Alternates u) (hh : h ≠ 1)
    (a : Letter G Unit) (w : List (Letter G Unit)) (hc : (a :: w).IsChain Linked) :
    ∀ᶠ i in atTop, ∀ p ∈ gapsD (conj (u i) h) h a w, p.1 ≠ 1 ∧ p.2 ≠ 1 := by
  induction w generalizing a with
  | nil => simp [gapsD]
  | cons b w ih =>
    rw [List.isChain_cons_cons] at hc
    filter_upwards [gapD hu hh a b hc.1, ih b hc.2] with i hi hj p hp
    rw [gapsD, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hi, signD_ne hh b⟩
    · exact hj p hp

private theorem factorsD (d t h : G) (a : Letter G Unit) (w : List (Letter G Unit)) :
    ((a :: w).map (part (fun _ => d * conj t h))).prod =
      beforeD d a * (conj t (signD h a) *
        ((gapsD d h a w).map (fun p => p.1 * conj t p.2)).prod) * lastD d a w := by
  induction w generalizing a with
  | nil => simp [gapsD, lastD, factorD]
  | cons b w ih =>
    rw [List.map_cons, List.prod_cons, factorD, ih, gapsD, lastD,
      List.map_cons, List.prod_cons]
    simp only [mul_assoc]

private abbrev WordTest (G : Type*) := List (Letter G Unit) × G

private def passesD (g : G) (t : WordTest G) : Prop :=
  t.1 ≠ [] → t.1.IsChain Linked → read (fun _ => g) t.2 t.1 ≠ 1

private theorem two_returns (hu : Alternates u) (hh : h ≠ 1) (t : WordTest G) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop, passesD (conj (u i) h * conj (u j) h) t := by
  rcases t with ⟨w, z⟩
  cases w with
  | nil => simp [passesD]
  | cons a w =>
    by_cases hc : (a :: w).IsChain Linked
    · filter_upwards [gapsD_ne hu hh a w hc] with i hi
      let d := conj (u i) h
      filter_upwards [hu (signD h a) (gapsD d h a w)
        (lastD d a w * z * beforeD d a) (signD_ne hh a) hi] with j hj _ _ eq
      apply hj
      change read (fun _ => d * conj (u j) h) z (a :: w) = 1 at eq
      rw [read, factorsD, mul_assoc (beforeD d a), mul_assoc (beforeD d a),
        mul_eq_one_comm] at eq
      simpa only [mul_assoc] using eq
    · simp [passesD, hc]

/-- Every multiplicatively closed set containing a tail of the returning
conjugates contains a sequence eventually avoiding every reduced mixed word. -/
theorem Alternates.free_sequence [Countable G] (hu : Alternates u) (hh : h ≠ 1)
    {S : Set G} (hm : ∀ᶠ n in atTop, conj (u n) h ∈ S)
    (hmul : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) :
    ∃ v : ℕ → G, (∀ n, v n ∈ S) ∧ Separates v := by
  have chooseD (T : Finset (WordTest G)) : ∃ g ∈ S, ∀ t ∈ T, passesD g t := by
    have H : ∀ᶠ i in atTop, ∀ t ∈ T, ∀ᶠ j in atTop,
        passesD (conj (u i) h * conj (u j) h) t :=
      (Finset.eventually_all T).mpr (fun t _ => two_returns hu hh t)
    obtain ⟨i, hi, hT⟩ := (hm.and H).exists
    obtain ⟨j, hj, hjT⟩ := (hm.and ((Finset.eventually_all T).mpr hT)).exists
    exact ⟨_, hmul _ hi _ hj, hjT⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (WordTest G)
  choose v hv ht using fun n => chooseD ((range n).image f)
  refine ⟨v, hv, ?_⟩
  intro w z hw hc
  obtain ⟨k, hk⟩ := hf (w, z)
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  exact ht n (w, z) (mem_image.mpr ⟨k, mem_range.mpr hn, hk⟩) hw hc

/-- A separating sequence discriminates the free product, fixing G. -/
theorem Separates.mixed {v : ℕ → G} (hv : Separates v) :
    Mixed.Separates (fun n (_ : Unit) => v n) := by
  intro g hg
  obtain ⟨_, hc⟩ := Mixed.exists_cost (fun _ => 0) g
  obtain ⟨w, z, hw, rfl, _⟩ := hc.normal rfl (fun _ _ => le_rfl)
  by_cases he : w = []
  · subst w
    refine Eventually.of_forall fun _ h' => hg ?_
    simp only [Mixed.spell, Mixed.subst_inl] at h'
    simp [Mixed.spell, h']
  · simpa only [Mixed.subst_spell] using hv w z he hw

end GroupBetti.MW.Fourier
