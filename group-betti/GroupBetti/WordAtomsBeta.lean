-- group-betti/GroupBetti/WordAtomsBeta.lean
import GroupBetti.WordAtomsScales
import GroupBetti.Directed
import GroupBetti.HeatTransferLength

/-! # Positive first Betti number and actual generating tuples
We discharge the quotient and separation assumptions. For a generating
pair the two given generators themselves serve as the markers.
-/
noncomputable section
namespace GroupBetti.MW.Positive
open Finset Filter Real Overlap FC Marking
open scoped Classical Pointwise
variable {G Ω : Type*} [Group G] [Fintype Ω] {μ : Law Ω} {step : Ω → G}
    {l q : ℕ}

private theorem quotient_nontrivial (h : Conclusion μ step) : ∃ a : Q G, a ≠ 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := h
  obtain ⟨X,hX⟩ := hh.exists_avoid {1} 1 1
  refine ⟨X 0,?_⟩
  simpa [Girth.eval] using (hX.ordinary (by simp))
    [(0,true)] (by simp) (by simp) (by simp)

theorem infinite_quotient (h : Conclusion μ step) : Infinite (Q G) := by
  obtain ⟨a,ha⟩ := quotient_nontrivial h
  apply not_finite_iff_infinite.mp
  intro hf
  exact h.2.1 a ha (Set.toFinite _)

private theorem central (h : Conclusion μ step) {a b : Q G}
    (hg : Subgroup.closure ({a,b} : Set (Q G)) = ⊤)
    (he : a*b = b*a) : a = 1 := by
  by_contra hn
  have hc : Subgroup.closure ({a,b} : Set (Q G)) ≤ Subgroup.centralizer {a} := by
    rw [Subgroup.closure_le]
    intro x hx
    apply Subgroup.mem_centralizer_iff.mpr
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl|rfl <;> simp [he]
  rw [hg] at hc
  apply h.2.1 a hn
  apply (Set.finite_singleton a).subset
  rintro _ ⟨g,rfl⟩
  have hm := Subgroup.mem_centralizer_iff.mp (hc (Subgroup.mem_top g)) a rfl
  change g*a*g⁻¹ = a
  rw [← hm,mul_inv_cancel_right]

theorem pair_separated (h : Conclusion μ step) (a b : G)
    (hg : Subgroup.closure ({a,b} : Set G) = ⊤) :
    proj G a ≠ 1 ∧ proj G b ≠ 1 ∧ proj G a ≠ proj G b := by
  have hp := closure_image_top (φ:=proj G) onto hg
  rw [Set.image_insert_eq,Set.image_singleton] at hp
  have hn : proj G a * proj G b ≠ proj G b * proj G a := by
    intro he
    have ha := central h hp he
    have hb := central h (by rwa [Set.pair_comm]) he.symm
    rw [ha,hb,Set.pair_eq_singleton,Subgroup.closure_singleton_one] at hp
    obtain ⟨z,hz⟩ := quotient_nontrivial h
    exact hz (Subgroup.mem_bot.mp (show z ∈ (⊥ : Subgroup (Q G)) by
      rw [hp]; exact Subgroup.mem_top z))
  exact ⟨fun ha => hn (by simp [ha]),fun hb => hn (by simp [hb]),fun he => hn (by rw [he])⟩

variable [DecidableEq G] [Group.FG G]

/-- Word length for the symmetric hull of the original walk support.
The last conjunct certifies a realizing product at the stated length. -/
def WordMetric (μ : Law Ω) (step : Ω → G) (L : G → ℕ) :=
  Length L ∧ (∀ x, L (step x) ≤ 1) ∧
  ∀ g, g ∈ (HeatTransfer.symmetric (HeatTransfer.push μ step)) ^ L g

omit [Group.FG G] in
theorem metric (hg : Generates μ step) (hp : ∀ x, 0 < μ.w x) :
    ∃ L, WordMetric μ step L := by
  obtain ⟨h1,hs,hgen⟩ := hg.hull
  obtain ⟨L,hL,hst,_,hr⟩ := HeatTransfer.word_length_power h1 hs hgen
  refine ⟨L,hL,fun a => hst _ ?_,hr⟩
  exact mem_insert_of_mem (mem_union_left _
      (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hp a⟩)))

/-- Specialization of Proposition 11 with explicit generating formulas
and exponentially small exceptional probability. -/
theorem growing_girth (h : 0 < Burnside.betaOne G) (hg : Generates μ step)
    (hp : ∀ x, 0 < μ.w x) (s : Fin l → G) (hs : Subgroup.closure (Set.range s) = ⊤) :
    ∃ (L : G → ℕ) (s' : Fin l → G) (B : ℕ) (α b c : ℝ),
      WordMetric μ step L ∧ Subgroup.closure (Set.range s') = ⊤ ∧
      0 < α ∧ 0 < b ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ((μ.iid (Fin n)).iid (Fin (extra α 1 n + 1))).pr (fun ω =>
      ¬Good L (B*n) (exp (b*n))
        (Girth.Triangle.chain s' (fun i => walk step (ω i) n) 2)) ≤ exp (-(c*n)) := by
  obtain ⟨L,hL⟩ := metric hg hp
  have hc := exponential_of_trace h hg hp
  have := infinite_quotient hc
  obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := hc
  obtain ⟨t,ht,hn,hi⟩ := Girth.choose_generators (proj G) onto s hs
  obtain ⟨B,α,hα,b,hb,c,hc,h⟩ :=
    Marking.growing_girth (proj G) hh hL.1 hL.2.1 t ht hn hi
  exact ⟨L,t,B,α,b,c,hL,ht,hα,hb,hc,h⟩

theorem fixed_rank (h : 0 < Burnside.betaOne G) (hg : Generates μ step)
    (hp : ∀ x, 0 < μ.w x) (s : Fin l → G) (hs : Subgroup.closure (Set.range s) = ⊤)
    (m : ℕ) {b : ℝ} (hb : 0 < b) (hm : b < (m:ℝ)+1) :
    ∃ L, WordMetric μ step L ∧ ∀ᶠ R : ℕ in atTop,
      ∃ t : Fin (m+1) ⊕ Fin l → G, Good L R ((R:ℝ)^b) t := by
  obtain ⟨L,hL⟩ := metric hg hp
  have hc := exponential_of_trace h hg hp
  have := infinite_quotient hc
  obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := hc
  exact ⟨L,hL,Marking.fixed_rank (proj G) onto (supply_of_exponential_risk hh)
    zero_lt_one hL.1 hL.2.1 s hs m hb hm⟩

theorem coprime_girth (h : 0 < Burnside.betaOne G) (hg : Generates μ step)
    (hp : ∀ x, 0 < μ.w x) (s : Fin l → G) (hs : Subgroup.closure (Set.range s) = ⊤)
    (hq : l < q) (hcop : ∀ Y : G, Nat.Coprime q (orderOf Y)) :
    ∃ (L : G → ℕ) (s' : Fin l → G) (B : ℕ) (b c : ℝ), WordMetric μ step L ∧
      Subgroup.closure (Set.range s') = ⊤ ∧ 0 < b ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (μ.iid (Fin n)).pr (fun ω => ¬Good L (B*n) (exp (b*n))
        (Girth.shifted s' (walk step ω n) q)) ≤ exp (-(c*n)) := by
  obtain ⟨L,hL⟩ := metric hg hp
  have hc := exponential_of_trace h hg hp
  have := infinite_quotient hc
  obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := hc
  obtain ⟨t,ht,hn,hi⟩ := Girth.choose_generators (proj G) onto s hs
  obtain ⟨B,b,hb,c,hc,h⟩ :=
    Marking.coprime_girth (proj G) hh hL.1 hL.2.1 t ht hn hi hq hcop
  exact ⟨L,t,B,b,c,hL,ht,hb,hc,h⟩

/-- For *any* original generating pair a, b in a torsion 5-group
of positive first Betti number, the triple (Y³, aY, bY²) generates
and has exponential girth with exponentially small failure probability. -/
theorem torsion5 (h : 0 < Burnside.betaOne G) (hg : Generates μ step)
    (hp : ∀ x, 0 < μ.w x) (a b : G) (hab : Subgroup.closure ({a,b} : Set G) = ⊤)
    (ht : ∀ Y : G, ∃ m : ℕ, Y ^ (5 ^ m : ℕ) = 1) :
    ∃ (L : G → ℕ) (B : ℕ) (d c : ℝ), WordMetric μ step L ∧ 0 < d ∧ 0 < c ∧
      ∀ᶠ n : ℕ in atTop,
      (μ.iid (Fin n)).pr (fun ω => ¬Good L (B*n) (exp (d*n))
        (Girth.triple a b (walk step ω n))) ≤ exp (-(c*n)) := by
  obtain ⟨L,hL⟩ := metric hg hp
  have hc := exponential_of_trace h hg hp
  obtain ⟨ha,hb,hne⟩ := pair_separated hc a b hab
  obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := hc
  obtain ⟨B,d,hd,c,hc,h⟩ :=
    Marking.torsion5 (proj G) hh hL.1 hL.2.1 a b hab ha hb hne ht
  exact ⟨L,B,d,c,hL,hd,hc,h⟩

/-- Corollaries 3 and 10 together for the original walk projected to
G/FC(G). All bounds are simultaneous over the indicated input parameters.
The selflessness conclusion is for a genuine group retraction. -/
theorem scales (h : 0 < Burnside.betaOne G) (hg : Generates μ step)
    (hp : ∀ x, 0 < μ.w x) :
    ∃ (len : Q G → ℕ) (D : ℕ), Length len ∧ (∀ x, len (proj G (step x)) ≤ 1) ∧ Balls len D ∧
    (∃ (C c : ℝ) (d : ℕ), 0 < C ∧ 0 < c ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] (m n : ℕ) (z : Q G)
        (w : List (Letter (Q G) I)),
      w ≠ [] → w.IsChain Linked → WordAtoms.total len z w ≤ m → ∀ t : Q G,
      ((μ.iid (Fin n)).iid I).pr (fun ω =>
        read (fun i => proj G (walk step (ω i) n)) z w = t) ≤
          C * (2+(m:ℝ))^d * exp (-(c*n))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ {I : Type*} [Fintype I] (m : ℕ) (u : Mixed.FP (Q G) I),
      u ∈ Mixed.Ball len m → u ≠ 1 → ∃ X : I → Q G, Mixed.subst X u ≠ 1 ∧
      ∀ i, (len (X i):ℝ) ≤ C * log (2+m)) ∧
    (∀ (I : Type*) [Fintype I], ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∃ X : I → Q G,
      (∀ i, (len (X i):ℝ) ≤ C*m) ∧
      (∀ g, Mixed.subst X (Monoid.Coprod.inl g) = g) ∧
      Set.InjOn (Mixed.subst X) (Mixed.Ball len m) ∧
      (∀ u ∈ Mixed.Ball len m, u ≠ 1 → Mixed.subst X u ≠ 1) ∧
      (∀ u ∈ Mixed.Ball len m, (len (Mixed.subst X u):ℝ) ≤ C*(m:ℝ)^2)) := by
  obtain ⟨_,_,len,D,hl,hs,hB,hr,_⟩ := exponential_of_trace h hg hp
  refine ⟨len,D,hl,hs,hB,?_,?_,?_⟩
  · obtain ⟨C,c,d,hC,hc,H⟩ := WordAtoms.atom_spelling hr hl hs zero_lt_one
    refine ⟨C,c,d,hC,hc,?_⟩
    intro I _ _ m n z w hw hred ht t
    simp_rw [map_walk]
    simpa only [Real.rpow_one,Function.comp_def] using H m n z w hw hred ht t
  · simpa only [inv_one,Real.rpow_one] using WordAtoms.individual hr hl hs zero_lt_one
  · intro I _
    simpa only [inv_one,Real.rpow_one,one_add_one_eq_two,Real.rpow_two] using
      WordAtoms.simultaneous hr hl hs zero_lt_one hB I

/-- Corollary 12 for groups whose element orders involve a finite set of
primes, allowing unbounded orders. -/
theorem finite_primes (h : 0 < Burnside.betaOne G) (hg : Generates μ step)
    (hp : ∀ x, 0 < μ.w x) (s : Fin l → G) (hs : Subgroup.closure (Set.range s) = ⊤)
    (hpr : {p : ℕ | Nat.Prime p ∧ ∃ x : G, p ∣ orderOf x}.Finite) :
    ∃ (L : G → ℕ) (s' : Fin l → G) (q B : ℕ) (b c : ℝ), WordMetric μ step L ∧
      Subgroup.closure (Set.range s') = ⊤ ∧ l < q ∧ Nat.Prime q ∧
      0 < b ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (μ.iid (Fin n)).pr (fun ω => ¬Good L (B*n) (exp (b*n))
        (Girth.shifted s' (walk step ω n) q)) ≤ exp (-(c*n)) := by
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (l + hpr.toFinset.sup id + 1)
  have hc (Y : G) : Nat.Coprime q (orderOf Y) := by
    refine hprime.coprime_iff_not_dvd.mpr ?_
    intro hqY
    have hu : q ∈ hpr.toFinset := hpr.mem_toFinset.mpr ⟨hprime,Y,hqY⟩
    have hv : q ≤ hpr.toFinset.sup id := Finset.le_sup (f:=id) hu
    omega
  obtain ⟨L,t,B,b,c,hL,ht,hb,hc',h⟩ := coprime_girth h hg hp s hs (by omega : l < q) hc
  exact ⟨L,t,q,B,b,c,hL,ht,by omega,hprime,hb,hc',h⟩

end GroupBetti.MW.Positive
