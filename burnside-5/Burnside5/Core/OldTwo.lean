-- Burnside5/Core/OldTwo.lean
import Burnside5.Core.OldWords
import Burnside5.Core.GenFinish

namespace Burnside5

/-!
The four nonzero translates of y induce the same cyclic shift on
the five conjugates of m by powers of the first translate. The fifth
translate is in the subgroup they generate by the norm identity.
-/
namespace Burnside.Old
open Subgroup Residual

variable {G : Type*} [Group G] {x y m u v : G}

private def Moves (m u g : G) : Prop :=
  ∀ k : ℕ, ∃ j : ℕ, cj (cj m (u ^ k)) g = cj m (u ^ j)

private theorem Moves.mul {g g' : G} (a : Moves m u g) (b : Moves m u g') :
    Moves m u (g*g') := by
  intro k
  obtain ⟨i,hi⟩ := a k
  obtain ⟨j,hj⟩ := b i
  refine ⟨j,?_⟩
  rw [show cj (cj m (u ^ k)) (g*g') = cj (cj (cj m (u ^ k)) g) g' by unfold cj; group,
    hi,hj]

private theorem Moves.inv (h : Five G) {g : G} (a : Moves m u g) : Moves m u g⁻¹ := by
  rw [show g⁻¹ = g*g*g*g from inv_eq_of_mul_eq_one_left (by
    simpa only [pow_succ,pow_zero,one_mul] using h g)]
  exact ((a.mul a).mul a).mul a

private theorem shift (h : ∀ k : ℕ, cj m (v ^ k) = cj m (u ^ k)) : Moves m u v := by
  intro k
  refine ⟨k+1,?_⟩
  rw [← h, ← h, pow_succ]
  unfold cj
  group

theorem translate_index (h : Five G)
    (hc : ∀ k : ℕ, cj m ((Normalizer.c x y) ^ k) = cj m ((Normalizer.b x y) ^ k))
    (hf : ∀ k : ℕ, cj m ((Normalizer.f x y) ^ k) = cj m ((Normalizer.b x y) ^ k))
    (he : ∀ k : ℕ, cj m ((Normalizer.e x y) ^ k) = cj m ((Normalizer.b x y) ^ k)) :
    let A := centralizer ({m} : Set G)
    let B := Normalizer.N x y
    A.IsFiniteRelIndex B ∧ A.relIndex B ≤ 5 := by
  intro A B
  let t := Normalizer.b x y
  have b : Moves m t t := shift (fun _ => rfl)
  have c := shift hc
  have f := shift hf
  have e := shift he
  have n : y * t * Normalizer.c x y * Normalizer.f x y * Normalizer.e x y = 1 := by
    calc
      _ = (y * x⁻¹)^5 * x^5 := by
        unfold t Normalizer.b Normalizer.c Normalizer.f Normalizer.e cj
        simp only [pow_succ,pow_zero,one_mul]
        group
      _ = 1 := by rw [h,h,one_mul]
  have a : Moves m t y := by
    have e' : y = (t * Normalizer.c x y * Normalizer.f x y * Normalizer.e x y)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by simpa only [mul_assoc] using n)
    exact e'.symm ▸ (((b.mul c).mul f).mul e).inv h
  have mv (g : G) (hg : g ∈ B) : Moves m t g := by
    induction hg using Subgroup.closure_induction with
    | mem g hm =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl
      · exact a
      · exact b
      · exact c
      · exact f
      · exact e
    | one => exact fun k => ⟨k,by simp [cj]⟩
    | mul _ _ _ _ p q => exact p.mul q
    | inv _ _ p => exact p.inv h
  have ht : t ∈ B := subset_closure (by simp [t])
  let r (i : Fin 5) : B := ⟨(t ^ i.val)⁻¹,B.inv_mem (B.pow_mem ht _)⟩
  have sur : Function.Surjective (fun i => (↑(r i) : B ⧸ A.subgroupOf B)) := by
    intro q
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨j,hj⟩ := mv g.val⁻¹ (B.inv_mem g.property) 0
    rw [pow_zero,show cj m 1 = m by simp [cj]] at hj
    refine ⟨⟨j%5,Nat.mod_lt _ (by decide)⟩,QuotientGroup.eq.mpr ?_⟩
    rw [mem_subgroupOf]
    change ((t ^ (j%5))⁻¹)⁻¹ * g.val ∈ centralizer ({m} : Set G)
    have eq : t ^ (j % 5) = t ^ j := by
      conv_rhs => rw [← Nat.mod_add_div j 5,pow_add,pow_mul,h,one_pow,mul_one]
    rw [inv_inv,eq,mem_centralizer_singleton_iff]
    change t^j * g.val * m = m * (t^j*g.val)
    calc
      _ = t^j * cj m g.val⁻¹ * g.val := by unfold cj; group
      _ = _ := by rw [hj]; unfold cj; group
  refine ⟨isFiniteRelIndex_iff_finiteIndex.mpr
    (finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective _ sur)), ?_⟩
  rw [Subgroup.relIndex,Subgroup.index_eq_card]
  simpa using Nat.card_le_card_of_surjective _ sur

theorem translate_kill (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (rig : Recover.Rigid G)
    (hc : ∀ k : ℕ, cj m ((Normalizer.c x y) ^ k) = cj m ((Normalizer.b x y) ^ k))
    (hf : ∀ k : ℕ, cj m ((Normalizer.f x y) ^ k) = cj m ((Normalizer.b x y) ^ k))
    (he : ∀ k : ℕ, cj m ((Normalizer.e x y) ^ k) = cj m ((Normalizer.b x y) ^ k)) :
    m = 1 := by
  have hN := isFiniteRelIndex_top_iff.mpr (Normalizer.finiteN h x y gen)
  have := isFiniteRelIndex_top_iff.mp ((translate_index h hc hf he).1.trans hN)
  apply rig (centralizer ({m} : Set G))
  exact fun _ ha => Square.cm_eq_one.mpr (mem_centralizer_singleton_iff.mp ha).symm

private def pivot (l z : G) := cj l (z ^ 2) * l⁻¹ * (cj l z⁻¹)⁻¹
private def test (l z y : G) := cj (cm (pivot l z) y) z

private theorem map_test (f : G →* G) (l z y : G) :
    f (test l z y) = test (f l) (f z) (f y) := by
  simp only [test,pivot,cm,cj,map_inv,map_mul,map_pow]

private theorem M_test (h : Five G) (x y : G) (i : ℕ) :
    M x y i = test (L x y) (x ^ i) y := by
  have sq : (x ^ i)^2 = x^(2*i) := by rw [← pow_mul,Nat.mul_comm]
  have inv : x^(4*i) = (x ^ i)⁻¹ := by
    rw [Nat.mul_comm, pow_mul]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact h _
  rw [M,Q,test,pivot,sq,inv]

private theorem test_eq (l z y : G) :
    test l z y = cm (cj (pivot l z) z) (cj y z) := by
  unfold test cm cj
  group

/-- A fixed multiplicative difference between successive values along
the four-step orbit must have order dividing both four and five. -/
private theorem collapse (h : Five G) (r : G →* G) (a b : G)
    (period : r (r (r (r a))) = a) (fixed : r b = b)
    (eq : r a = a*b) : b = 1 := by
  have eq4 : a*b*b*b*b = a := by
    simpa only [eq,map_mul,fixed] using period
  have p : b^4 = 1 := by
    apply mul_left_cancel (a := a)
    simpa only [pow_succ,pow_zero,one_mul,mul_one,mul_assoc] using eq4
  have p5 := h b
  rwa [pow_succ b 4,p,one_mul] at p5

private theorem fixed (h : Five G) (e : Two x y)
    (r s : G →* G) (rx : r x = x^2) (ry : r y = y) (sx : s x = x) (sy : s y = y^2) :
    L x (y^2) = L x y ∧ r (test (L x y) x y) = test (L x y) x y := by
  let l := L x y
  let z := L x (y^2)
  let a := test l x y
  have rl : r l = l := by rw [show l = L x y by rfl,map_L,rx,ry,e.1]
  have rz : r z = z := by
    have h1 : L (x^2) (y^2) = L x (y^2) := by
      -- This follows by applying sigma to the first equality.
      simpa only [map_L,map_pow,sx,sy] using congrArg s e.1
    rw [show z = L x (y^2) by rfl,map_L,rx,map_pow,ry,h1]
  have period : r (r (r (r a))) = a := by
    simp only [map_pow,a,map_test,rl,rx,ry,fourth h,map_inv,inv_inv]
  have em : z * a⁻¹ * r a = l := by
    have eq := e.2
    rw [M_test h,M_test h,pow_one] at eq
    simpa only [a,map_test,rl,rx,ry] using eq
  have step : r a = a*(z⁻¹*l) := by
    rw [← em]
    group
  have p := collapse h r a (z⁻¹*l) period (by rw [map_mul,map_inv,rz,rl]) step
  exact ⟨inv_mul_eq_one.mp p,by rw [step,p,mul_one]⟩

private theorem powers (h : Five G) {l z : G} (s : G →* G)
    (sl : s l = l) (sz : s z = z) (sx : s x = x) (sy : s y = y^2)
    (h1 : test l z y = test l x y) (k : ℕ) :
    test l z (y^k) = test l x (y^k) := by
  have move {u : G} (hu : test l z u = test l x u) : test l z (s u) = test l x (s u) := by
    simpa only [map_test,sl,sz,sx] using congrArg s hu
  have h2 := move h1
  rw [sy] at h2
  have h4 := move h2
  rw [map_pow,sy,fourth h] at h4
  have h3 := move h4
  rw [map_inv,sy] at h3
  have c := Split.power_cases h y (k:ℤ)
  rw [zpow_natCast] at c
  rcases c with a|a|a|a|a
  · simp [a,test,cm,cj]
  · rwa [a]
  · rwa [a]
  · rwa [a]
  · rwa [a]

private theorem conjugate_formula (l z y : G) (k : ℕ) :
    cj (test l z y) ((cj y z)^k) =
      (test l z (y^k))⁻¹ * test l z (y^(k+1)) := by
  have cc (n : ℕ) : cj (y^n) z = (cj y z)^n := by
    simpa [MulAut.conj_apply,cj] using map_pow (MulAut.conj z⁻¹) y n
  rw [test_eq,test_eq,test_eq,cc,cc]
  generalize cj y z = v
  unfold cm cj
  group

private theorem conjugate_eq (h : Five G) {l z : G} (s : G →* G)
    (sl : s l = l) (sz : s z = z) (sx : s x = x) (sy : s y = y^2)
    (h1 : test l z y = test l x y) (k : ℕ) :
    cj (test l x y) ((cj y z)^k) = cj (test l x y) ((cj y x)^k) := by
  have a := conjugate_formula l z y k
  rw [h1,powers h s sl sz sx sy h1,powers h s sl sz sx sy h1,← conjugate_formula] at a
  exact a

private theorem pivot_commute {l z : G} (a : test l z y = 1) : Commute (pivot l z) y := by
  apply Square.cm_eq_one.mp
  calc
    _ = cj (test l z y) z⁻¹ := by unfold test cj; group
    _ = 1 := by rw [a]; simp [cj]

private theorem recover (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (rig : Recover.Rigid G) {l : G}
    (h1 : test l x y = 1) (h2 : test l (x^2) y = 1)
    (h4 : test l x⁻¹ y = 1) (h3 : test l (x^2)⁻¹ y = 1) : l = 1 := by
  let H := centralizer ({y} : Set G)
  have incl (z : G) (a : test l z y = 1) : pivot l z ∈ H :=
    mem_centralizer_singleton_iff.mpr (pivot_commute a)
  have q0 := incl _ h1
  have q1 := incl _ h2
  have q2 := incl _ h3
  have q3 := incl _ h4
  simp only [pivot,fourth h,inv_pow,inv_inv] at q0 q1 q2 q3
  obtain ⟨ha,hb,hc,hf,he⟩ := Generate.recover h x l H q0 q1 q2 q3
  have move (a : G) (hh : cj l a ∈ H) : Commute (cj y a⁻¹) l := by
    have e := Triangle.cj_comm (mem_centralizer_singleton_iff.mp hh).symm a⁻¹
    rwa [show cj (cj l a) a⁻¹ = l by unfold cj; group] at e
  have u := move _ he
  have v := move _ hf
  rw [inv_inv] at u v
  have hn : Normalizer.N x y ≤ centralizer ({l} : Set G) := by
    refine (closure_le _).mpr ?_
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    apply mem_centralizer_singleton_iff.mpr
    rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact (mem_centralizer_singleton_iff.mp ha).symm
    · exact u
    · exact v
    · rw [Normalizer.f,Split.cube h]
      exact move _ hc
    · rw [Normalizer.e,show x ^ 4 = x⁻¹ from by
          apply eq_inv_of_mul_eq_one_left; rw [← pow_succ]; exact h x]
      exact move _ hb
  have := Normalizer.finiteN h x y gen
  apply rig (Normalizer.N x y)
  exact fun a e => Square.cm_eq_one.mpr (mem_centralizer_singleton_iff.mp (hn e)).symm

/-- The two equalities force the auxiliary word L to vanish. -/
theorem two_of_basis (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (lift : GenLaw.BasisMaps x y) (rig : Recover.Rigid G) (e : Two x y) : L x y = 1 := by
  obtain ⟨r,rx,ry⟩ := lift (.square .start)
  obtain ⟨s,sx,sy⟩ := lift (.swap (.square (.swap .start)))
  obtain ⟨sl',fix⟩ := fixed h e r s rx ry sx sy
  let l := L x y
  have sl : s l = l := by unfold l; rw [map_L,sx,sy,sl']
  have rl : r l = l := by unfold l; rw [map_L,rx,ry,e.1]
  have step {z : G} (eq : test l z y = test l x y) : test l (r z) y = test l x y := by
    have rr : test l (r z) y = r (test l z y) := by rw [map_test,rl,ry]
    exact rr.trans ((congrArg r eq).trans fix)
  have hc := step (z:=x) rfl
  rw [rx] at hc
  have he := step hc
  rw [map_pow,rx,fourth h] at he
  have hf := step he
  rw [map_inv,rx] at hf
  have kill : test l x y = 1 := by
    apply translate_kill h gen rig
    · exact conjugate_eq h s sl (by rw [map_pow,sx]) sx sy hc
    · rw [Normalizer.f,Split.cube h]
      exact conjugate_eq h s sl (by rw [map_inv,map_pow,sx]) sx sy hf
    · rw [Normalizer.e,show x ^ 4 = x⁻¹ from by
          apply eq_inv_of_mul_eq_one_left; rw [← pow_succ]; exact h x]
      exact conjugate_eq h s sl (by rw [map_inv,sx]) sx sy he
  exact recover h gen rig kill (hc.trans kill) (he.trans kill) (hf.trans kill)

theorem two (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (lift : PairLifts x y) (rig : Recover.Rigid G) (e : Two x y) : L x y = 1 :=
  two_of_basis h gen (fun p => lift _ _ (basis_generates h gen p)) rig e

end Burnside.Old

end Burnside5
