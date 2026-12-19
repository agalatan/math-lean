-- burnside-5/Burnside5/Core/PrimitiveCentralizer.lean
import Burnside5.Core.FixedDescent

namespace Burnside5.Burnside.PrimitiveCentralizer
open Subgroup Residual FixedDescent

/-- At a nonidentity element of order five this says its centralizer is cyclic. -/
def Solo {G : Type*} [Group G] (y : G) : Prop :=
  ∀ t, Commute t y → ∃ j : Fin 5, y^j.val = t

def Terminates : Prop :=
  ∃ i, Free.x ∈ stage (normalClosure ({Free.x} : Set Free.B)) Free.y i

variable {G : Type*} [Group G] {x y : G}

private theorem back (h : Five G) {t : G} (ne : t ≠ 1)
    (e : ∃ j : Fin 5, y^j.val = t) : ∃ i : ℕ, t^i = y := by
  obtain ⟨j,rfl⟩ := e
  have inv : ∀ j : Fin 5, j.val ≠ 0 → ∃ i : Fin 5, j.val*i.val%5 = 1 := by decide
  obtain ⟨i,hi⟩ := inv j (fun a => ne (by rw [a,pow_zero]))
  refine ⟨i.val,?_⟩
  rw [← pow_mul]
  calc
    _ = y^(j.val*i.val%5 + 5*(j.val*i.val/5)) := by rw [Nat.mod_add_div]
    _ = _ := by rw [pow_add,pow_mul,h,one_pow,mul_one,hi,pow_one]

/-- Every nontrivial normal subgroup must contain the distinguished element. -/
theorem normal_mem (stop : Terminates) (h : Five G) (s : Solo y)
    (A : Subgroup G) [A.Normal] (ne : A ≠ ⊥) : y ∈ A := by
  by_contra out
  have fixed (v : G) (hv : v ∈ A) (c : Commute v y) : v = 1 := by
    by_contra nv
    obtain ⟨i,rfl⟩ := back h nv (s v c)
    exact out (A.pow_mem hv i)
  obtain ⟨i,hi⟩ := stop
  obtain ⟨v,hv⟩ := ne_bot_iff_exists_ne_one.mp ne
  let q := Free.lift h v.val y
  have le : normalClosure ({Free.x} : Set Free.B) ≤ A.comap q := by
    apply normalClosure_le_normal
    apply Set.singleton_subset_iff.mpr
    change q Free.x ∈ A
    rw [show q Free.x = v.val from Free.lift_x _ _ _]
    exact v.property
  have r := maps q Free.y le i hi
  rw [mem_comap, show q Free.x = v.val from Free.lift_x _ _ _,
    show q Free.y = y from Free.lift_y _ _ _,trivial_stages fixed] at r
  exact hv (Subtype.ext (mem_bot.mp r))

theorem pair_simple (stop : Terminates) (h : Five G) (sx : Solo x) (sy : Solo y)
    (nc : ¬ Commute x y) (gen : closure ({x,y} : Set G) = ⊤) :
    IsSimpleGroup G ∧ ¬ Finite G := by
  have ne : x ≠ 1 := fun e => nc (e.symm ▸ Commute.one_left _)
  have nt : Nontrivial G := ⟨x,1,ne⟩
  have a : IsSimpleGroup G := by
    apply (isSimpleGroup_iff _).mpr
    refine ⟨nt,?_⟩
    intro N normal
    by_cases bot : N = ⊥
    · exact .inl bot
    refine .inr (top_unique ?_)
    rw [← gen]
    exact (closure_le _).mpr (Set.pair_subset_iff.mpr
      ⟨normal_mem stop h sx _ bot,normal_mem stop h sy _ bot⟩)
  refine ⟨a,?_⟩
  intro fin
  have pg : IsPGroup 5 G := fun z => ⟨1,by simpa only [pow_one] using h z⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have := pg.center_nontrivial
  have e := normal_mem stop h sx (center G) ((center G).nontrivial_iff_ne_bot.mp this)
  exact nc (mem_center_iff.mp e y).symm

/-- The diagonal lift of the acting element is self-centralizing. -/
theorem solo_of_free (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    (free : ∀ u ∈ normalClosure ({x} : Set G), Commute u y → u = 1) : Solo y := by
  let N := normalClosure ({x} : Set G)
  let q := QuotientGroup.mk' N
  have le : closure ({x,y} : Set G) ≤ (zpowers (q y)).comap q := by
    apply (closure_le _).mpr
    refine Set.pair_subset_iff.mpr ⟨?_,?_⟩
    · have eq : q x = 1 := (QuotientGroup.eq_one_iff _).mpr
        (subset_normalClosure (Set.mem_singleton _))
      change q x ∈ zpowers (q y)
      rw [eq]
      exact one_mem _
    · exact mem_zpowers _
  intro t c
  rw [gen] at le
  obtain ⟨k,e⟩ := mem_zpowers_iff.mp (show q t ∈ zpowers (q y) from le (mem_top t))
  have mem : t / (y^k) ∈ N := QuotientGroup.eq_iff_div_mem.mp
    (show q t = q (y^k) by rw [map_zpow,e])
  have eq := free _ mem (by rw [div_eq_mul_inv]; exact c.mul_left ((Commute.refl y).zpow_left k).inv_left)
  have n : (0 : ℤ) ≤ k % 5 := Int.emod_nonneg _ (by decide)
  have b : k % 5 < (5 : ℤ) := Int.emod_lt_of_pos _ (by decide)
  refine ⟨⟨(k%5).toNat,by omega⟩,?_⟩
  rw [div_eq_one.mp eq]
  have z : y ^ (5 : ℤ) = 1 := by exact_mod_cast h y
  change y ^ (k%5).toNat = y ^ k
  rw [← zpow_natCast,Int.toNat_of_nonneg n]
  calc
    _ = y ^ (k%5) * (y ^ (5 : ℤ)) ^ (k/5) := by rw [z,one_zpow,mul_one]
    _ = _ := by rw [← zpow_mul,← zpow_add,Int.emod_add_mul_ediv]

end Burnside5.Burnside.PrimitiveCentralizer
