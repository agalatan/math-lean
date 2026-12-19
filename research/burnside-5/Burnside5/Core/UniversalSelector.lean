-- burnside-5/Burnside5/Core/UniversalSelector.lean
import Burnside5.Core.UniformWord

namespace Burnside5.Burnside.PrimitiveCentralizer
open Subgroup Residual FixedDescent

variable {G : Type} [Group G] {x y : G}

theorem solo_conjugate (s : Solo y) (x : G) : Solo (cj y x) := by
  let e := MulAut.conj x⁻¹
  have a : e y = cj y x := by simp [e,cj]
  rw [← a]
  intro u c
  obtain ⟨v,rfl⟩ := e.surjective u
  have co : Commute v y := e.injective (by rw [map_mul,map_mul];exact c.eq)
  obtain ⟨i,rfl⟩ := s v co
  exact ⟨i,(map_pow e _ _).symm⟩

private theorem adjacent (hx : x^5 = 1) (hy : y^5 = 1) (s : Solo y) (n : ¬ Commute x y) :
    ¬ Commute (cj y x) y := by
  intro c
  obtain ⟨j,e⟩ := s _ c
  let f := MulAut.conj x⁻¹
  have eq : f y = y^j.val := by rw [e]; simp [f,cj]
  have step (i : ℕ) : cj y (x^i) = y^(j.val^i) := by
    induction i with
    | zero => simp [cj]
    | succ i ih =>
      rw [show cj y (x^(i+1)) = f (cj y (x^i)) by
        simp [f,cj,pow_succ,mul_assoc],ih,map_pow,eq,
        ← pow_mul,pow_succ']
  have m : ∀ i : Fin 5, i.val^5 % 5 = i.val := by decide
  have z := step 5
  rw [hx,show cj y 1 = y by simp [cj]] at z
  have r : y^(j.val^5) = y^j.val := by
    calc
      _ = y^(j.val^5%5 + 5*(j.val^5/5)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [m,pow_add,pow_mul,hy,one_pow,mul_one]
  rw [r,e] at z
  exact n (by rw [cj,mul_assoc] at z; exact eq_inv_mul_iff_mul_eq.mp z)

/-- A single residual word must return the acting generator on every
noncommuting input with self-centralizing second entry. -/
def Recognizes (w : Free.B) : Prop :=
  ∀ (D : Type) [Group D] (q : Free.B →* D),
    Solo (q Free.y) → ¬ Commute (q Free.x) (q Free.y) → q w = q Free.y

/-- It suffices to test the commutator of two conjugates, without any
finite quotient computation. -/
theorem conjugate_iff : Terminates ↔
    ∀ (D : Type) [Group D], Five D → ∀ a b : D, Solo b → ¬ Commute a b →
      b ∈ normalClosure ({cm (cj b a) b} : Set D) := by
  constructor
  · intro stop D g h a b s nc
    apply normal_mem stop h s
    intro bot
    have mem : cm (cj b a) b ∈ normalClosure ({cm (cj b a) b} : Set D) :=
      subset_normalClosure (Set.mem_singleton _)
    rw [bot] at mem
    exact adjacent (h a) (h b) s nc (Triangle.cm_one_iff.mp (mem_bot.mp mem))
  · intro force
    by_contra fail
    have miss : ∀ i, Free.x ∉ stage (normalClosure ({Free.x} : Set Free.B)) Free.y i :=
      fun i hi => fail ⟨i,hi⟩
    obtain ⟨D,g,h,_,a,b,gen,ne,fix⟩ := free_iff.mp miss
    let N := normalClosure ({a} : Set D)
    have na : a ∈ N := subset_normalClosure (Set.mem_singleton _)
    have nc : ¬ Commute a b := fun e => ne (fix _ na e)
    have le : normalClosure ({cm (cj b a) b} : Set D) ≤ N := by
      apply normalClosure_le_normal
      apply Set.singleton_subset_iff.mpr
      let q := QuotientGroup.mk' N
      have qa : q a = 1 := (QuotientGroup.eq_one_iff _).mpr na
      apply (QuotientGroup.eq_one_iff _).mp
      change q (cm (cj b a) b) = 1
      simp only [cm,cj,map_inv,map_mul,qa]
      group
    have mb := le (force D h a b (solo_of_free h gen fix) nc)
    exact nc (by rw [fix b mb (Commute.refl b)]; exact Commute.one_right _)

theorem finite_off {w : Free.B} (hw : w ∈ K Free.B)
    (q : Free.B →* G) (c : Commute (q Free.x) (q Free.y)) : q w = 1 := by
  let N := normalClosure ({cm Free.x Free.y} : Set Free.B)
  have : Finite (Free.B ⧸ N) := Engel.quotient Free.five Free.generated 1
  have : N.FiniteIndex := finiteIndex_of_finite_quotient
  have le : N ≤ q.ker := by
    apply normalClosure_le_normal
    apply Set.singleton_subset_iff.mpr
    change q (cm Free.x Free.y) = 1
    simpa only [cm,cj,map_inv,map_mul] using Triangle.cm_one_iff.mpr c
  exact le (K_le N hw)

theorem word_iff : Terminates ↔ ∃ w ∈ K Free.B, Recognizes w := by
  constructor
  · intro stop
    obtain ⟨k,mem,hit⟩ := interpolate stop Free.five Free.generated Free.y
    let r := Free.lift Free.five (cj Free.y Free.x) Free.y
    refine ⟨r k,K_le_comap r mem,?_⟩
    intro D g q s nc
    have a : (q.comp r) Free.x = cj (q Free.y) (q Free.x) := by simp [r,cj]
    have b : (q.comp r) Free.y = q Free.y := by simp [r]
    have p : ¬ Commute ((q.comp r) Free.x) ((q.comp r) Free.y) := by
      rw [a,b]
      exact adjacent (by rw [← map_pow,Free.five,map_one])
        (by rw [← map_pow,Free.five,map_one]) s nc
    exact (hit _ (q.comp r) (by rw [a]; exact solo_conjugate s _)
      (by rw [b]; exact s) p).trans b
  · rintro ⟨w,mem,hit⟩
    apply conjugate_iff.mpr
    intro D g h a b s nc
    let N := normalClosure ({cm (cj b a) b} : Set D)
    let q := QuotientGroup.mk' N
    let f := Free.lift h (cj b a) b
    have e : f w = b := by
      have l := hit D f (by rw [show f Free.y = b from Free.lift_y _ _ _]; exact s)
        (by simpa only [f, Free.lift_x, Free.lift_y] using adjacent (h a) (h b) s nc)
      exact l.trans (Free.lift_y _ _ _)
    have c : q (cm (cj b a) b) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_singleton _))
    apply (QuotientGroup.eq_one_iff _).mp
    change q b = 1
    refine (congrArg q e.symm).trans (finite_off mem (q.comp f) ?_)
    apply Triangle.cm_one_iff.mp
    simpa only [f, MonoidHom.comp_apply, Free.lift_x, Free.lift_y, cm, cj, map_inv, map_mul] using c

end Burnside5.Burnside.PrimitiveCentralizer
