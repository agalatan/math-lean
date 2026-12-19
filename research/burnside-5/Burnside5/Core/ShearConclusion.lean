-- Burnside5/Core/ShearConclusion.lean
import Burnside5.Core.ShearSecond
import Burnside5.Core.Triple

namespace Burnside5

/-! A triple of consecutive conjugates has trivial centralizer in each
just-infinite marked quotient. It kills each successive obstruction. -/
namespace Burnside.Row
open Subgroup Residual Triangle
variable {G : Type*} [Group G] {a b c d e y z : G}

private theorem triple_kill (h : Five G) (gen : closure ({a,y} : Set G) = ⊤)
    (tc : C G = ⊥) (ab : cj a y = b) (bc : cj b y = c)
    (za : Commute z a) (zb : Commute z b) (zc : Commute z c) : z = 1 := by
  have t := (Triple.index h gen).1
  have le : Triple.triple a y ≤ Subgroup.centralizer ({z} : Set G) := by
    apply (closure_le _).mpr
    have e : cj a (y^2) = c := by
      rw [← bc,← ab,pow_two]
      unfold cj
      group
    rw [e,ab]
    intro x hx
    apply mem_centralizer_iff.mpr
    intro w hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  apply mem_bot.mp
  rw [← tc]
  apply mem_centralizer_iff.mpr
  intro k hk
  exact (mem_centralizer_iff.mp (le (K_le _ hk)) z (Set.mem_singleton _)).symm

private theorem Cycle.kill (r : Cycle a b c d e y) (h : Five G)
    (gen : closure ({a,y} : Set G) = ⊤) (tc : C G = ⊥)
    (zb : Commute z b) (zc : Commute z c) (zd : Commute z d) : z = 1 := by
  have gb : closure ({b,y} : Set G) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply (closure_le _).mpr
    apply Set.pair_subset_iff.mpr
    let L := closure ({b,y} : Set G)
    have my : y ∈ L := subset_closure (by simp)
    have mb : b ∈ L := subset_closure (by simp)
    refine ⟨?_,my⟩
    rw [show a = y*b*y⁻¹ by rw [← r.ab]; unfold cj; group]
    exact L.mul_mem (L.mul_mem my mb) (L.inv_mem my)
  exact triple_kill h gb tc r.bc r.cd zb zc zd

theorem Cycle.collapse (r : Cycle a b c d e y) (h : Five G)
    (gen : closure ({a,y} : Set G) = ⊤) (tc : C G = ⊥) : Commute a b := by
  let T := cm (cm a b) (cm b c)
  have f : cj T y = T := by
    dsimp [T]
    rw [cj_cm,cj_cm,cj_cm,r.ab,r.bc,r.cd]
    exact (r.edges h).1.symm
  have tb : Commute T b := by
    have q := (cj_fix r.ub)
    have p : Commute (cm b c) b := by
      have m := cj_comm r.ua y
      rwa [cj_cm,r.ab,r.bc] at m
    apply cm_one_iff.mp
    change T⁻¹ * cj T b = 1
    rw [show cj T b = T by unfold T; rw [cj_cm,q,cj_fix p],inv_mul_cancel]
  have td := cj_comm tb y
  rw [f,r.bc] at td
  have te := cj_comm td y
  rw [f,r.cd] at te
  have ht := r.kill h gen tc tb td te
  have hd := r.second h ht
  have hr := r.kill h gen tc (r.second_b h ht) hd.1 hd.2
  have hc := congrArg (fun z => cj z y) hr
  change cj (cm (cm e a) b) y = cj 1 y at hc
  rw [cj_cm,cj_cm,r.ea,r.ab,r.bc,show cj (1:G) y = 1 by simp [cj]] at hc
  exact cm_one_iff.mp (triple_kill h gen tc r.ab r.bc r.ua r.ub (cm_one_iff.mp hc))

/-- The two adjacent class-two equations force the entire group to be finite. -/
theorem finite_marked {H : Type} [Group H] {x t : H}
    (h : Five H) (gen : closure ({x,t} : Set H) = ⊤)
    (adj : Adm x (cj x t)) : Finite H := by
  by_contra hi
  have : Group.FG H := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  obtain ⟨M,hn,inf,ji⟩ := exists_just_infinite_of_fg hi
  let q := QuotientGroup.mk' M
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective M
  have hh := five_of_surjective h q sur
  have gg := generated_of_surjective gen q sur
  have := (PC.residual_bound_of_step PC.step hh gg).1
  have : Group.FG (H ⧸ M) := Group.fg_of_surjective sur
  have tc := trivial_centralizer_of_ji hh inf ji
  have ad : Adm (q x) (cj (q x) (q t)) := by
    refine ⟨?_,?_⟩
    · simpa only [cm,cj,map_inv,map_mul] using adj.1.map q
    · simpa only [cm,cj,map_inv,map_mul] using adj.2.map q
  let a := q x
  let y := q t
  let b := cj a y
  let c := cj b y
  let d := cj c y
  let e := cj d y
  have cyc : Cycle a b c d e y := by
    refine ⟨rfl,rfl,rfl,rfl,?_,ad.1,ad.2⟩
    calc
      cj e y = cj a (y^5) := by unfold e d c b cj; simp only [pow_succ,pow_zero,one_mul]; group
      _ = a := by rw [hh]; simp [cj]
  exact inf (Fibonacci.finite_marked hh gg (cyc.collapse hh gg tc))

end Burnside.Row

end Burnside5
