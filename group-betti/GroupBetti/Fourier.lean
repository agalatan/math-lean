-- group-betti/GroupBetti/Fourier.lean
import GroupBetti.ChainWord
import GroupBetti.BoundedExponent

/-! # Relative Fourier separation from single-variable mixed avoidance
For this argument a single conjugate of k suffices. Every adjacent pair of
letters in the relevant reduced words is separated by a nonidentity
coefficient. The substitution t k t⁻¹ preserves this even for torsion k. -/
namespace GroupBetti.MW.Fourier
open Filter Finset
open scoped Classical Topology
noncomputable section

variable {ι : Type*} [Preorder ι]
variable {G : Type*} [Group G]

def Separates (t : ι → G) : Prop :=
  ∀ (w : List (Letter G Unit)) (z : G), w ≠ [] → w.IsChain Linked →
    ∀ᶠ n in atTop, read (fun _ => t n) z w ≠ 1

theorem sequence [Countable G]
    (h : ∀ (A : Finset G), 1 ∈ A → ∀ N : ℕ, ∃ X : Unit → G, Avoid X A N) :
    ∃ t : ℕ → G, Separates t := by
  obtain ⟨f,hf⟩ := exists_surjective_nat G
  let A := fun n => insert (1:G) ((range n).image f)
  choose X hX using fun n => h (A n) (by simp [A]) n
  refine ⟨fun n => X n (), ?_⟩
  intro w z hw hc
  have ha (a : G) : ∀ᶠ n in atTop, a ∈ A n := by
    obtain ⟨i,rfl⟩ := hf a
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_range.mpr hn,rfl⟩)
  have he : ∀ᶠ n in atTop, ∀ a ∈ w.toFinset, a.1 ∈ A n :=
    (Finset.eventually_all _).mpr (fun a _ => ha _)
  filter_upwards [he,ha z,eventually_ge_atTop w.length] with n hn hz hl
  exact hX n w z hw hl hc (fun a h => hn a (List.mem_toFinset.mpr h)) hz

/-- Finite dictionaries ordered by inclusion, with an independent length budget. -/
theorem net
    (h : ∀ (A : Finset G), 1 ∈ A → ∀ N : ℕ, ∃ X : Unit → G, Avoid X A N) :
    ∃ t : Finset G × ℕ → G, Separates t := by
  choose X hX using fun i : Finset G × ℕ => h (insert 1 i.1) (by simp) i.2
  refine ⟨fun i => X i (), ?_⟩
  intro w z hw hc
  filter_upwards [eventually_ge_atTop (insert z (w.toFinset.image Prod.fst),w.length)]
    with i hi
  refine hX i w z hw hi.2 hc (fun a ha => ?_) (mem_insert_of_mem (hi.1 (mem_insert_self _ _)))
  exact mem_insert_of_mem (hi.1 (mem_insert_of_mem
    (mem_image_of_mem Prod.fst (List.mem_toFinset.mpr ha))))

def conj (x a : G) := x*a*x⁻¹
def pair (x h l : G) := conj x h * l⁻¹

private def expand (k : G) (l : List (G × G)) : List (Letter G Unit) :=
  l.flatMap fun p => [(p.1,(),true),(k,(),false),(p.2,(),true),(k⁻¹,(),false)]

private def block (u : G) (p : G × G) := p.1 * conj u p.2

private theorem evaluate (k t : G) (l : List (G × G)) :
    ((expand k l).map (part (fun _ => t))).prod = (l.map (block (conj t k))).prod := by
  induction l with
  | nil => simp [expand]
  | cons p l ih =>
    simp only [expand,List.flatMap_cons,List.map_append,List.prod_append] at *
    rw [ih]
    simp [part, signed, block, conj, mul_assoc]

private theorem chain (k h : G) (l : List (G × G)) (hk : k ≠ 1) (hh : h ≠ 1)
    (hl : ∀ a ∈ l, a.1 ≠ 1 ∧ a.2 ≠ 1) :
    (expand k ((1,h)::l)).IsChain Linked := by
  have aux (a : Letter G Unit) : (a :: (expand k l)).IsChain Linked := by
    induction l generalizing a with
    | nil => simp [expand]
    | cons p l ih =>
      have hp := hl p (by simp)
      have hr := ih (fun q hq => hl q (by simp [hq])) (k⁻¹,(),false)
      change List.IsChain Linked (a :: (p.1,(),true) :: (k,(),false) :: (p.2,(),true) ::
        (k⁻¹,(),false) :: expand k l)
      simp only [List.isChain_cons_cons]
      exact ⟨.inl hp.1,.inl hk,.inl hp.2,.inl (inv_ne_one.mpr hk),hr⟩
  change List.IsChain Linked ((1,(),true) :: (k,(),false) :: (h,(),true) ::
    (k⁻¹,(),false) :: expand k l)
  simp only [List.isChain_cons_cons]
  exact ⟨.inl hk,.inl hh,.inl (inv_ne_one.mpr hk),aux _⟩

def Alternates (u : ι → G) : Prop :=
  ∀ (h : G) (l : List (G × G)) (z : G), h ≠ 1 →
    (∀ a ∈ l, a.1 ≠ 1 ∧ a.2 ≠ 1) →
    ∀ᶠ n in atTop, conj (u n) h * (l.map (fun p => p.1 * conj (u n) p.2)).prod * z ≠ 1

theorem Separates.alternates {t : ι → G} (ht : Separates t) {k : G} (hk : k ≠ 1) :
    Alternates (fun n => conj (t n) k) := by
  intro h l z hh hl
  filter_upwards [ht _ z (by simp [expand]) (chain k h l hk hh hl)] with n hn
  rw [read,evaluate,List.map_cons,List.prod_cons] at hn
  unfold block at hn; simpa only [one_mul] using hn

variable {u : ι → G} {g h l : G}

theorem Alternates.escape (hu : Alternates u) (hh : h ≠ 1) (z : G) :
    ∀ᶠ n in atTop, conj (u n) h ≠ z := by
  simpa [mul_inv_eq_one] using hu h [] z⁻¹ hh (by simp)

private theorem right (hu : Alternates u) (hg : g ≠ 1) (hh : h ≠ 1)
    (hl : l ≠ 1) (hne : l ≠ g) (m : ℕ) :
    ∀ᶠ n in atTop, ¬ Commute (pair (u n) g g ^ (m+1)) (pair (u n) h l) := by
  let L : List (G × G) := List.replicate m (g⁻¹,g) ++
    [(g⁻¹,h),(l⁻¹*g,g⁻¹)] ++ List.replicate m (g,g⁻¹) ++ [(l,h⁻¹)]
  have hL : ∀ a ∈ L, a.1 ≠ 1 ∧ a.2 ≠ 1 := by
    intro a ha
    simp only [L,List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with (((⟨_,rfl⟩ | (rfl | rfl)) | ⟨_,rfl⟩) | rfl) <;>
      simp [hg,hh,hl,hne,inv_mul_eq_one]
  filter_upwards [hu g L 1 hg hL] with n hn hc
  let x := u n
  let a := conj x g
  let b := conj x h
  have e (z : G) : conj (u n) z⁻¹ = (conj (u n) z)⁻¹ := by simp [conj,mul_assoc]
  simp only [L,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,e] at hn
  apply hn
  change a * (((g⁻¹ * a)^m * (g⁻¹*b*(l⁻¹*g*a⁻¹))) * (g*a⁻¹)^m * (l*b⁻¹)) = 1
  change (a*g⁻¹)^(m+1)*(b*l⁻¹) = (b*l⁻¹)*(a*g⁻¹)^(m+1) at hc
  calc
    _ = (a*g⁻¹)^(m+1)*(b*l⁻¹) * ((a*g⁻¹)^(m+1))⁻¹ * (b*l⁻¹)⁻¹ := by
      rw [← inv_pow, pow_succ' ((a*g⁻¹)⁻¹),pow_succ (a*g⁻¹)]
      simp only [mul_inv_rev, inv_inv, ← mul_assoc]
      rw [← mul_pow_mul]
    _ = 1 := by rw [hc]; group

theorem noncommute (hu : Alternates u) (hv : Alternates (fun n => (u n)⁻¹))
    (hg : g ≠ 1) (hh : h ≠ 1) (hl : l ≠ 1) (hne : (h,l) ≠ (g,g)) (m : ℕ) :
    ∀ᶠ n in atTop, ¬ Commute (pair (u n) g g ^ (m+1)) (pair (u n) h l) := by
  by_cases hn : l = g
  · have hhg : h ≠ g := by intro e; exact hne (by rw [hn,e])
    filter_upwards [right hv hg hl hh hhg m] with n he hc
    let φ := MulAut.conj (u n)⁻¹
    have e (a b : G) : pair (u n)⁻¹ b a = φ ((pair (u n) a b)⁻¹) := by
      simp [φ,pair,conj,mul_assoc]
    apply he
    rw [e g g,e h l,← map_pow,inv_pow]
    exact (hc.inv_left.inv_right).map φ
  · exact right hu hg hh hl hn m

def orbit (w z : G) (i : ℕ) := conj (w^i) z

private theorem eq_orbit {w z : G} {i j : ℕ} (h : i < j)
    (e : orbit w z i = orbit w z j) : Commute (w^(j-i)) z := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h.le
  subst j
  simp only [orbit,conj,pow_add,mul_inv_rev,mul_assoc] at e
  have ee : z = w^m * z * (w^m)⁻¹ := by
    apply mul_right_cancel (b:= (w^i)⁻¹)
    apply mul_left_cancel (a:=w^i)
    simpa only [mul_assoc] using e
  rw [Nat.add_sub_cancel_left]
  exact (mul_inv_eq_iff_eq_mul.mp ee.symm)

theorem orbit_injective (hu : Alternates u) (hv : Alternates (fun n => (u n)⁻¹))
    (hg : g ≠ 1) (hh : h ≠ 1) (hl : l ≠ 1) (hne : (h,l) ≠ (g,g)) (M : ℕ) :
    ∀ᶠ n in atTop, Set.InjOn (orbit (pair (u n) g g) (pair (u n) h l)) ↑(range M) := by
  have ha : ∀ᶠ n in atTop, ∀ m ∈ range M,
      ¬ Commute (pair (u n) g g ^ (m+1)) (pair (u n) h l) :=
    (Finset.eventually_all _).mpr (fun m _ => noncommute hu hv hg hh hl hne m)
  filter_upwards [ha] with n hn
  intro i hi j hj e
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  rcases lt_trichotomy i j with hij|hij|hij
  · exfalso
    apply hn (j-i-1) (mem_range.mpr (by omega))
    rw [show j-i-1+1 = j-i by omega]
    exact eq_orbit hij e
  · exact hij
  · exfalso
    apply hn (i-j-1) (mem_range.mpr (by omega))
    rw [show i-j-1+1 = i-j by omega]
    exact eq_orbit hij e.symm

end
end GroupBetti.MW.Fourier
