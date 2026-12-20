import Burnside5.Core.EngelCriterion
open scoped commutatorElement

namespace Burnside5.Burnside.Block
open Subgroup Engel
variable {G : Type} [Group G]

private theorem diff4 {D : Type} [CommGroup D] (a b c d e : D)
    (h : Five D) (norm : a*b*c*d*e = 1) :
    let δ (x y : D) := x⁻¹*y
    let Δ (x y z : D) := δ (δ x y) (δ y z)
    δ (δ (Δ a b c) (Δ b c d)) (δ (Δ b c d) (Δ c d e)) = 1 := by
  let f (x y : Additive D) := -x + y
  let g (x y z : Additive D) := f (f x y) (f y z)
  have lin (u v w x y : Additive D) :
      f (f (g u v w) (g v w x)) (f (g v w x) (g w x y)) =
      u+v+w+x+y - (5:ℕ) • v + (5:ℕ) • w - (5:ℕ) • x := by
    unfold g f
    abel
  have zero (u : D) : (5:ℕ) • Additive.ofMul u = 0 := congrArg Additive.ofMul (h u)
  have nn : Additive.ofMul a + Additive.ofMul b + Additive.ofMul c + Additive.ofMul d +
      Additive.ofMul e = 0 := congrArg Additive.ofMul norm
  have q := lin (Additive.ofMul a) (Additive.ofMul b) (Additive.ofMul c)
    (Additive.ofMul d) (Additive.ofMul e)
  rw [zero,zero,zero,nn,sub_zero,add_zero,sub_zero] at q
  exact Additive.ofMul.injective q

theorem four (h : Five G) {H : Subgroup G} (comm : H ≤ centralizer (H : Set G))
    {x y : G} (hx : x ∈ H) (hy : y ∈ normalizer (H : Set G)) : seq x y 4 = 1 := by
  let : CommGroup H := Group.commGroupOfCenterEqTop
    (center_eq_top_iff.mpr (isMulCommutative_iff.mpr fun a b ↦
      Subtype.ext (mem_centralizer_iff.mp (comm b.property) _ a.property)))
  let d (u : H) : H := ⟨cj u.val y, (mem_normalizer_iff''.mp hy _).mp u.property⟩
  let a : H := ⟨x,hx⟩
  let b := d a
  let c := d b
  let w := d c
  let e := d w
  have nx : a*b*c*w*e = 1 := by
    apply Subtype.ext
    change x * cj x y * cj (cj x y) y * cj (cj (cj x y) y) y *
      cj (cj (cj (cj x y) y) y) y = 1
    calc
      _ = (x*y⁻¹)^5*y^5 := by unfold cj; simp only [pow_succ,pow_zero,one_mul]; group
      _ = 1 := by rw [h,h,one_mul]
  have f : Five H := fun z ↦ Subtype.ext (h z.val)
  have t := congrArg Subtype.val (diff4 a b c w e f nx)
  dsimp only [a,b,c,w,e,d,Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_one] at t
  refine Eq.trans ?_ t
  simp only [seq,cm,cj]
  group

theorem abelian_normal (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] :
    ∃ V : Subgroup G, V.Normal ∧ V = centralizer (V : Set G) := by
  let S := {V : Subgroup G | V.Normal ∧ V ≤ centralizer (V : Set G)}
  have init : (⊥ : Subgroup G) ∈ S := ⟨inferInstance,bot_le⟩
  obtain ⟨V,⟨nv,hv⟩,max⟩ := (Set.toFinite S).exists_maximal ⟨⊥,init⟩
  let C := centralizer (V : Set G)
  have nc : C.Normal := inferInstance
  refine ⟨V,nv,le_antisymm hv ?_⟩
  have move (n : ℕ) (hn : C ⊓ lowerCentralSeries ⊤ (n+1) ≤ V) :
      C ⊓ lowerCentralSeries ⊤ n ≤ V := by
    intro x hx
    let T := insert x (V : Set G)
    let L := closure T
    have vl : V ≤ L := fun _ hz ↦ subset_closure (Set.mem_insert_of_mem _ hz)
    have xl : x ∈ L := subset_closure (Set.mem_insert _ _)
    have conj (g : G) : g * x * g⁻¹ ∈ L := by
      have m : ⁅x,g⁆ ∈ C := by
        rw [commutatorElement_def,mul_assoc,mul_assoc]
        exact C.mul_mem hx.1 (by
          simpa only [mul_assoc] using nc.conj_mem _ (C.inv_mem hx.1) g)
      have v : ⁅x,g⁆ ∈ V := hn ⟨m,commutator_mem_commutator hx.2 (mem_top g)⟩
      have e : g * x * g⁻¹ = ⁅x,g⁆⁻¹ * x := by rw [commutatorElement_def]; group
      rw [e]
      exact L.mul_mem (L.inv_mem (vl v)) xl
    have nl : L.Normal := by
      constructor
      intro z hz g
      apply show z ∈ (L.comap (MulAut.conj g).toMonoidHom) → g * z * g⁻¹ ∈ L from id
      suffices L ≤ L.comap (MulAut.conj g).toMonoidHom from this hz
      apply (closure_le _).mpr
      rintro u (rfl | hu)
      · exact conj g
      · exact vl (nv.conj_mem _ hu g)
    have cl : L ≤ centralizer (L : Set G) := by
      rw [centralizer_closure]
      apply (closure_le _).mpr
      intro y hy
      apply mem_centralizer_iff.mpr
      intro z hz
      change y ∈ insert x (V : Set G) at hy
      change z ∈ insert x (V : Set G) at hz
      rcases Set.mem_insert_iff.mp hy with rfl | yy <;>
        rcases Set.mem_insert_iff.mp hz with rfl | zz
      · rfl
      · exact mem_centralizer_iff.mp hx.1 _ zz
      · exact (mem_centralizer_iff.mp hx.1 _ yy).symm
      · exact mem_centralizer_iff.mp (hv yy) _ zz
    exact max (show L ∈ S from ⟨nl,cl⟩) vl xl
  have down (n : ℕ) (hn : C ⊓ lowerCentralSeries ⊤ n ≤ V) : C ≤ V := by
    induction n with
    | zero => simpa only [lowerCentralSeries_zero, inf_top_eq] using hn
    | succ n ih => exact ih (move n hn)
  obtain ⟨n,hn⟩ := nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent G)
  exact down n (by rw [hn,inf_bot_eq]; exact bot_le)

theorem abelian_card (G : Type) [Group G] [Finite G] (V : Subgroup G) [V.Normal]
    (hv : V = centralizer (V : Set G)) : Nat.card G ≤ Nat.card V ^ (Nat.card V + 1) := by
  classical
  let f (g : G) : V → V := fun x ↦ ⟨cj x.val g,(inferInstance : V.Normal).conj_mem' _
    x.property g⟩
  let r (z : V → V) : G := if e : ∃ t, f t = z then e.choose else 1
  have right (g : G) : f (r (f g)) = f g := by
    have e : ∃ t, f t = f g := ⟨g,rfl⟩
    simp only [r,dite_eq_left e,e.choose_spec]
  have diff (g u : G) (a : f u = f g) : g * u⁻¹ ∈ V := by
    rw [hv]
    apply mem_centralizer_iff.mpr
    intro x hx
    have eq : g⁻¹ * x * g = u⁻¹ * x * u :=
      congrArg Subtype.val (congrFun a.symm (⟨x,hx⟩ : V))
    calc
      _ = g * (g⁻¹ * x * g) * u⁻¹ := by group
      _ = _ := by rw [eq]; group
  let c (g : G) : (V → V) × V := (f g,⟨_,diff g _ (right g)⟩)
  have inj : Function.Injective c := by
    intro g u e
    have a : f g = f u := congrArg Prod.fst e
    have b : g * (r (f g))⁻¹ = u * (r (f u))⁻¹ := congrArg Subtype.val (congrArg Prod.snd e)
    rw [a] at b
    exact mul_right_cancel b
  exact (Nat.card_le_card_of_injective c inj).trans (by rw [Nat.card_prod,Nat.card_fun,pow_succ])

#print axioms four
#print axioms abelian_normal
#print axioms abelian_card
end Burnside5.Burnside.Block
