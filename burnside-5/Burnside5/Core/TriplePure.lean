-- Burnside5/Core/TriplePure.lean
import Burnside5.Core.Triple
import Burnside5.Core.FibonacciOrbit

namespace Burnside5

/-! An elementary proof of finite index, independent of the finite coset table. -/
namespace Burnside.Triple
open Subgroup
namespace Elementary

variable {G : Type*} [Group G] {a b c d e y : G}

structure Row (a b c d e y : G) : Prop where
  ab : cj a y = b
  bc : cj b y = c
  cd : cj c y = d
  de : cj d y = e
  ea : cj e y = a

private theorem cmrot (u v g : G) : cj (cm u v) g = cm (cj u g) (cj v g) := by
  unfold cm cj
  group

private theorem second (x y : G) : cj x (y^2) = cj (cj x y) y := by
  simp [pow_two,cj,mul_assoc]

theorem Row.step (r : Row a b c d e y) : Row e b d a c (y^2) := by
  constructor <;> simp only [second,r.ab,r.bc,r.cd,r.de,r.ea]

theorem Row.back (r : Row a b c d e y) : Row e d c b a y⁻¹ := by
  have f (u v : G) (h : cj u y = v) : cj v y⁻¹ = u := by
    rw [←h]
    unfold cj
    group
  exact ⟨f _ _ r.de,f _ _ r.cd,f _ _ r.bc,f _ _ r.ab,f _ _ r.ea⟩

private theorem norm (h : Five G)
    (h1 : cj a y = b) (h2 : cj b y = c) (h3 : cj c y = d) (h4 : cj d y = e) :
    a*b*c*d*e = 1 := by
  rw [←h4,←h3,←h2,←h1]
  calc
    _ = (a*y⁻¹)^5*y^5 := by
      unfold cj
      simp only [pow_succ,pow_zero,one_mul]
      group
    _ = 1 := by rw [h,h,one_mul]

private theorem Row.powers (r : Row a b c d e y) (h : Five G) (i : ℕ) :
    a^i*b^i*c^i*d^i*e^i = 1 := by
  have t (u v : G) (he : cj u y = v) : cj (u^i) y = v^i := by
    rw [←he]
    simpa [MulAut.conj_apply,cj] using (map_pow (MulAut.conj y⁻¹) u i)
  exact norm h (t _ _ r.ab) (t _ _ r.bc) (t _ _ r.cd) (t _ _ r.de)

def tri (a b c : G) := closure ({a,b,c} : Set G)

theorem Row.half (r : Row a b c d e y) (h : Five G) :
    ∀ k : ℤ, cj b (d^k) ∈ tri a b c ∧ cj (e*d) (d^k) ∈ tri a b c := by
  let U := tri a b c
  have ha : a ∈ U := subset_closure (by simp)
  have hb : b ∈ U := subset_closure (by simp)
  have hc : c ∈ U := subset_closure (by simp)
  have p (i : ℕ) : e^i*d^i ∈ U := by
    have s : (e^i*d^i)*(c^i*b^i*a^i) = 1 := by
      simpa only [mul_assoc] using r.back.powers h i
    rw [eq_inv_of_mul_eq_one_left s]
    exact U.inv_mem (U.mul_mem (U.mul_mem (U.pow_mem hc _) (U.pow_mem hb _)) (U.pow_mem ha _))
  have q (i : ℕ) : e^i*b^i*d^i ∈ U := by
    have s : (e^i*b^i*d^i)*(a^i*c^i) = 1 := by
      simpa only [mul_assoc] using r.step.powers h i
    rw [eq_inv_of_mul_eq_one_left s]
    exact U.inv_mem (U.mul_mem (U.pow_mem ha _) (U.pow_mem hc _))
  intro k
  obtain ⟨i,hi,he⟩ : ∃ i : ℕ, i < 5 ∧ d^k = d^i := by
    have p0 := Int.emod_nonneg k (by decide : (5:ℤ) ≠ 0)
    have p1 := Int.emod_lt_of_pos k (by decide : (0:ℤ) < 5)
    refine ⟨(k%5).toNat,by omega,?_⟩
    rw [← zpow_natCast,Int.toNat_of_nonneg p0]
    conv => lhs; arg 2; rw [←Int.emod_add_mul_ediv k 5]
    rw [zpow_add,zpow_mul,show d^(5:ℤ) = 1 by exact_mod_cast h d,one_zpow,mul_one]
  rw [he]
  constructor
  · have hp : (cj b (d^i)) ^ i ∈ U := by
      have eq : (cj b (d^i)) ^ i = cj (b^i) (d^i) := by
        simpa only [MulAut.conj_apply,cj,inv_inv] using (map_pow (MulAut.conj (d^i)⁻¹) b i).symm
      rw [eq,show cj (b^i) (d^i) = (e^i*d^i)⁻¹*(e^i*b^i*d^i) by unfold cj; group]
      exact U.mul_mem (U.inv_mem (p i)) (q i)
    by_cases iz : i = 0
    · simpa [iz,cj] using hb
    obtain ⟨j,k,hj⟩ : ∃ j k : ℕ, i*j=5*k+1 := by
      interval_cases i
      · contradiction
      · exact ⟨1,0,rfl⟩
      · exact ⟨3,1,rfl⟩
      · exact ⟨2,1,rfl⟩
      · exact ⟨4,3,rfl⟩
    have t := U.pow_mem hp j
    rwa [←pow_mul,hj,pow_add,pow_mul,h,one_pow,one_mul,pow_one] at t
  · rw [show cj (e*d) (d^i) = (e^i*d^i)⁻¹*(e^(i+1)*d^(i+1)) by
          unfold cj; rw [pow_succ,pow_succ]; group]
    exact U.mul_mem (U.inv_mem (p i)) (p _)


private theorem transport (s t u w : G) :
    cj (s⁻¹*(w*t)) u = cj w (s*u) * cj (s⁻¹*t) u := by
  unfold cj
  group

private theorem Row.nor (r : Row a b c d e y) (h : Five G) :
    tri e b d ≤ normalizer (tri a b c ⊓ tri e b d : Subgroup G) := by
  let U := tri a b c
  let H := tri a b c ⊓ tri e b d
  have hb : b ∈ tri e b d := subset_closure (by simp)
  have he : e ∈ tri e b d := subset_closure (by simp)
  have hd : d ∈ tri e b d := subset_closure (by simp)
  have eq : tri e b d = closure ({d,b,e*d} : Set G) := by
    apply le_antisymm
    · apply (closure_le _).mpr
      let L := closure ({d,b,e*d} : Set G)
      have md : d ∈ L := subset_closure (by simp)
      have mb : b ∈ L := subset_closure (by simp)
      have me : e ∈ L := by
        simpa only [mul_inv_cancel_right] using L.mul_mem
          (show e*d ∈ L from subset_closure (by simp)) (L.inv_mem md)
      exact Set.insert_subset_iff.mpr ⟨me,Set.pair_subset_iff.mpr ⟨mb,md⟩⟩
    · apply (closure_le _).mpr
      exact Set.insert_subset_iff.mpr ⟨hd,Set.pair_subset_iff.mpr ⟨hb,(tri e b d).mul_mem he hd⟩⟩
  have rep (g : G) (hg : g ∈ tri e b d) :
      ∃ i : ℤ, ∀ k : ℤ, cj ((d^i)⁻¹*g) (d^k) ∈ U := by
    rw [eq] at hg
    induction hg using Subgroup.closure_induction_left with
    | one => exact ⟨0, by simp [cj]⟩
    | mul_left z hz t _ ih =>
      obtain ⟨i,hi⟩ := ih
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl | hz
      · exact ⟨1+i,by rw [zpow_add,zpow_one,mul_inv_rev,mul_assoc,inv_mul_cancel_left]; exact hi⟩
      have aux (n : ℤ) : cj z (d^n) ∈ U := by
        rcases hz with rfl | rfl
        · exact (r.half h n).1
        · exact (r.half h n).2
      refine ⟨i,fun k => ?_⟩
      rw [transport,←zpow_add]
      exact U.mul_mem (aux (i+k)) (hi k)
    | inv_mul_cancel z hz t _ ih =>
      obtain ⟨i,hi⟩ := ih
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl | hz
      · exact ⟨-1+i,by rw [zpow_add,zpow_neg_one,mul_inv_rev,mul_assoc,inv_mul_cancel_left]; exact hi⟩
      have aux (n : ℤ) : cj z (d^n) ∈ U := by
        rcases hz with rfl | rfl
        · exact (r.half h n).1
        · exact (r.half h n).2
      refine ⟨i,fun k => ?_⟩
      rw [transport,←zpow_add,show cj z⁻¹ (d^(i+k)) = (cj z (d^(i+k)))⁻¹ by simp [cj,mul_assoc]]
      exact U.mul_mem (U.inv_mem (aux (i+k))) (hi k)
  have fixed (g : G) (hg : g ∈ H) (k : ℤ) : cj g (d^k) ∈ H := by
    obtain ⟨i,hi⟩ := rep g hg.2
    have hi0 : (d^i)⁻¹*g ∈ U := by simpa [cj] using hi 0
    have mi : d^i ∈ U := by
      simpa only [mul_inv_rev,inv_inv,mul_inv_cancel_left] using U.mul_mem hg.1 (U.inv_mem hi0)
    constructor
    · change cj g (d^k) ∈ U
      have hh := U.mul_mem mi (hi k)
      have he : Commute (d^i) ((d^k)⁻¹) := ((Commute.refl d).zpow_zpow i k).inv_right
      simpa only [cj,←mul_assoc,he.eq,mul_inv_cancel_right] using hh
    · exact (tri e b d).mul_mem ((tri e b d).mul_mem
        ((tri e b d).inv_mem ((tri e b d).zpow_mem hd k)) hg.2) ((tri e b d).zpow_mem hd k)
  have dn : d ∈ normalizer H := by
    apply mem_normalizer_iff.mpr
    intro g
    constructor
    · intro hg
      simpa [cj] using fixed g hg (-1)
    · intro hg
      simpa [cj,mul_assoc] using fixed _ hg 1
  have bn : b ∈ H := ⟨subset_closure (by simp),hb⟩
  have en : e*d ∈ H := ⟨by simpa [cj] using (r.half h 0).2,(tri e b d).mul_mem he hd⟩
  change tri e b d ≤ normalizer H
  rw [eq]
  apply (closure_le _).mpr
  exact Set.insert_subset_iff.mpr ⟨dn,Set.pair_subset_iff.mpr ⟨H.le_normalizer bn,H.le_normalizer en⟩⟩






def fiveRow (a b c d e : G) := closure ({a,b,c,d,e} : Set G)

private theorem Row.kill (r : Row a b c d e y) (h : Five G) :
    cm (cm a d) c * cm (cm b e) d * cm (cm c a) e * cm (cm d b) a * cm (cm e c) b = 1 := by
  apply norm (y := y) h <;> rw [cmrot,cmrot] <;> simp only [r.ab,r.bc,r.cd,r.de,r.ea]

private theorem quotient_finite {Q : Type*} [Group Q] {a b c d e : Q} (h : Five Q)
    (gen : closure ({a,b,c,d,e} : Set Q) = ⊤)
    (hb : b = 1) (hac : c*a = 1) (hed : e*d = 1)
    (zero : cm (cm a d) c * cm (cm b e) d * cm (cm c a) e * cm (cm d b) a * cm (cm e c) b = 1) :
    Finite Q := by
  have hc := eq_inv_of_mul_eq_one_left hac
  have he := eq_inv_of_mul_eq_one_left hed
  have ga : closure ({a,d} : Set Q) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply (closure_le _).mpr
    let S := closure ({a,d} : Set Q)
    have ma : a ∈ S := subset_closure (by simp)
    have md : d ∈ S := subset_closure (by simp)
    intro w hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · exact ma
    · rw [hb]; exact S.one_mem
    · rw [hc]; exact S.inv_mem ma
    · exact md
    · rw [he]; exact S.inv_mem md
  have u (x : Q) : cm 1 x = 1 := by simp [cm,cj]
  have v (x : Q) : cm x 1 = 1 := by simp [cm,cj]
  have w : cm a⁻¹ a = 1 := by unfold cm cj; group
  have m : cm (cm a d) a⁻¹ = 1 := by
    simpa only [hb,hc,u,v,w,mul_one] using zero
  have cmu : Commute a (cm a d) := by
    simpa only [inv_inv] using (Triangle.cm_one_iff.mp m).inv_right.symm
  apply Fibonacci.finite_marked h ga
  rw [show cj a d = a * cm a d by simp [cm]]
  exact (Commute.refl _).mul_right cmu

theorem Row.rel (r : Row a b c d e y) (h : Five G) :
    (tri a b c).IsFiniteRelIndex (fiveRow a b c d e) := by
  let U := tri a b c
  let V := tri e b d
  let N := fiveRow a b c d e
  let H := U ⊓ V
  have ma : a ∈ U := subset_closure (by simp)
  have mb : b ∈ U := subset_closure (by simp)
  have mc : c ∈ U := subset_closure (by simp)
  have nb : b ∈ V := subset_closure (by simp)
  have nd : d ∈ V := subset_closure (by simp)
  have ne : e ∈ V := subset_closure (by simp)
  have nn : N ≤ normalizer H := by
    have i : U ≤ normalizer H := by
      have p := r.step.nor h
      rw [inf_comm,show tri c b a = tri a b c by unfold tri; congr 1; ext u; simp; tauto] at p
      exact p
    have j : V ≤ normalizer H := r.nor h
    apply (closure_le _).mpr
    intro w hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · exact i ma
    · exact i mb
    · exact i mc
    · exact j nd
    · exact j ne
  have hn := normal_subgroupOf_of_le_normalizer nn
  let A : N := ⟨a,subset_closure (by simp)⟩
  let B : N := ⟨b,subset_closure (by simp)⟩
  let C : N := ⟨c,subset_closure (by simp)⟩
  let D : N := ⟨d,subset_closure (by simp)⟩
  let E : N := ⟨e,subset_closure (by simp)⟩
  have g : closure ({A,B,C,D,E} : Set N) = ⊤ := by
    apply map_subtype_inj.mp
    simp only [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton,
      Subgroup.map_top, range_subtype]
    rfl
  let q := QuotientGroup.mk' (H.subgroupOf N)
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have gq := congrArg (Subgroup.map q) g
  simp only [MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton,
    Subgroup.map_top,MonoidHom.range_eq_top.mpr sur] at gq
  have f : Finite (N ⧸ H.subgroupOf N) := by
    apply quotient_finite (Residual.five_of_surjective (fun z : N => Subtype.ext (h z.val)) q sur) gq
    · exact (QuotientGroup.eq_one_iff _).mpr (show b ∈ H from ⟨mb,nb⟩)
    · rw [← map_mul]
      have t : c*a ∈ V := by simpa [cj] using (r.step.half h 0).2
      exact (QuotientGroup.eq_one_iff _).mpr (show c*a ∈ H from ⟨U.mul_mem mc ma,t⟩)
    · rw [← map_mul]
      have t : e*d ∈ U := by simpa [cj] using (r.half h 0).2
      exact (QuotientGroup.eq_one_iff _).mpr (show e*d ∈ H from ⟨t,V.mul_mem ne nd⟩)
    · have t : cm (cm A D) C * cm (cm B E) D * cm (cm C A) E * cm (cm D B) A * cm (cm E C) B = 1 :=
        Subtype.ext (r.kill h)
      simpa only [cm,cj,map_mul,map_inv,map_one] using congrArg q t
  have ff : H.IsFiniteRelIndex N := isFiniteRelIndex_iff_finiteIndex.mpr
    (finiteIndex_iff_finite_quotient.mpr f)
  exact isFiniteRelIndex_of_le_left N (show H ≤ U from inf_le_left)



end Elementary
open Elementary

theorem pure_index {G : Type*} [Group G] {x y : G} (h : Five G)
    (gen : closure ({x,y} : Set G) = ⊤) : (triple x y).FiniteIndex := by
  have row : Row x (cj x y) (cj x (y^2)) (cj x (y^3)) (cj x (y^4)) y := by
    have step (i : ℕ) : cj (cj x (y^i)) y = cj x (y^(i+1)) := by
      simp only [pow_succ,cj,mul_inv_rev,mul_assoc]
    refine ⟨rfl,?_,step 2,step 3,?_⟩
    · simpa only [pow_one] using step 1
    · simpa [h y,cj] using step 4
  have rel : (triple x y).IsFiniteRelIndex (Normalizer.N y x) := row.rel h
  have n := Normalizer.finiteN h y x (by rwa [Set.pair_comm])
  have inc : triple x y ≤ Normalizer.N y x := by
    apply closure_mono
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff,Normalizer.b,Normalizer.c] at *
    rcases hw with rfl|rfl|rfl <;> simp
  apply finiteIndex_iff.mpr
  rw [← relIndex_mul_index inc]
  exact mul_ne_zero (isFiniteRelIndex_iff_relIndex_ne_zero.mp rel) n.index_ne_zero

/-- Finite index for each interval of three translates, including
the two intervals used to compare the two evaluations. -/
theorem pure_shift {G : Type*} [Group G] {x y : G} (h : Five G)
    (gen : closure ({x,y} : Set G) = ⊤) (i : ℕ) :
    (closure ({cj x (y^i), cj x (y^(i+1)), cj x (y^(i+2*1))} : Set G)).FiniteIndex := by
  have g : closure ({cj x (y^i),y} : Set G) = ⊤ := by
    let L := closure ({cj x (y^i),y} : Set G)
    have my : y ∈ L := subset_closure (by simp)
    have mi := L.pow_mem my i
    have m : cj x (y^i) ∈ L := subset_closure (by simp)
    have mx : x ∈ L := by
      simpa only [cj,←mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] using
        L.mul_mem (L.mul_mem mi m) (L.inv_mem mi)
    apply top_unique
    rw [← gen]
    exact (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨mx,my⟩)
  simpa only [triple,cj,pow_add,pow_one,mul_inv_rev,mul_assoc] using pure_index h g

end Burnside.Triple

end Burnside5
