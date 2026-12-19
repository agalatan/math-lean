-- burnside-5/Burnside5/Core/EdgeOrbit.lean
import Burnside5.Core.FiberFinite
import Burnside5.Core.DiagonalRow

namespace Burnside5.Burnside.EdgeOrbit
open Subgroup Residual LF
variable {G : Type} [Group G] {a t : G}

/-- Conjugating one entry by the subgroup on the next two entries
of a consecutive triple generates a subgroup containing the residual. -/
theorem triple_span (h : Five G) (gen : closure ({a,t} : Set G) = ⊤)
    (E : Subgroup G) (hb : cj a t ∈ E) (hc : cj a (t^2) ∈ E) :
    K G ≤ closure (cj a '' (E : Set G)) := by
  let J := closure (cj a '' (E : Set G))
  have aj : a ∈ J := subset_closure ⟨1,E.one_mem,by simp [cj]⟩
  have act (u : G) (hu : u ∈ E) (v : G) (hv : v ∈ J) : u*v*u⁻¹ ∈ J := by
    change v ∈ closure (cj a '' (E : Set G)) at hv
    induction hv using Subgroup.closure_induction with
    | mem w hw =>
      obtain ⟨w,hw,rfl⟩ := hw
      exact subset_closure ⟨w*u⁻¹,E.mul_mem hw (E.inv_mem hu),by unfold cj; group⟩
    | one => simp
    | mul x y _ _ hx hy =>
      rw [show u*(x*y)*u⁻¹ = (u*x*u⁻¹)*(u*y*u⁻¹) by group]
      exact J.mul_mem hx hy
    | inv x _ hx =>
      rw [show u*x⁻¹*u⁻¹ = (u*x*u⁻¹)⁻¹ by group]
      exact J.inv_mem hx
  have el : E ≤ normalizer (J : Set G) := by
    intro u hu
    apply mem_normalizer_iff.mpr
    intro v
    refine ⟨act u hu v,fun hv => ?_⟩
    simpa only [inv_inv,inv_mul_cancel_left,inv_mul_cancel,mul_one,mul_assoc]
      using act _ (E.inv_mem hu) _ hv
  have tri : Triple.triple a t ≤ normalizer (J : Set G) := by
    apply (closure_le _).mpr
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨le_normalizer aj,el hb,el hc⟩
  have := Triple.pure_index h gen
  have kn := (K_le _).trans tri
  conv_lhs => rw [← Fibers.generator h gen]
  apply (closure_le _).mpr
  rintro _ ⟨k,hk,rfl⟩
  apply J.mul_mem (J.inv_mem aj)
  have f := (mem_normalizer_iff.mp (kn ((K G).inv_mem hk)) a).mp aj
  simpa only [cj,inv_inv] using f

private theorem edge_info (h : Five G) {b c : G}
    (E : Subgroup G) (eq : E = closure ({b,c} : Set G)) :
    (K E).FiniteIndex ∧ Group.IsPerfect (K E) := by
  let x : E := ⟨b,by rw [eq];exact subset_closure (by simp)⟩
  let y : E := ⟨c,by rw [eq];exact subset_closure (by simp)⟩
  have gen : closure ({x,y} : Set E) = ⊤ := by
    apply map_subtype_inj.mp
    rw [MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton,Subgroup.map_top,
      range_subtype]
    exact eq.symm
  have : Group.FG E := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have e : Five E := fun g => Subtype.ext (h g.val)
  have i := (PC.residual_bound_of_step PC.step e gen).1
  exact ⟨i,perfect e⟩

private theorem finite_out (h : Five G) (gen : closure ({a,t} : Set G) = ⊤)
    {Q : Type} [Group Q] (q : G →* Q) (sur : Function.Surjective q)
    (E : Subgroup G) (eq : E = closure ({cj a t,cj a (t^2)} : Set G))
    (kill : ∀ k ∈ K E, q (cm a k.val) = 1) : Finite Q := by
  have g := generated_of_surjective gen q sur
  have five := five_of_surjective h q sur
  obtain ⟨idx,per⟩ := edge_info h E eq
  let f := q.comp E.subtype
  let P := (K E).map f
  have pp : Group.IsPerfect P := Group.IsPerfect.map f
  have aa : q a ∈ centralizer (P : Set Q) := by
    apply mem_centralizer_iff.mpr
    rintro _ ⟨k,hk,rfl⟩
    apply cm_eq_one_iff.mp
    simpa only [cm,cj,map_inv,map_mul,f,MonoidHom.comp_apply,Subgroup.subtype_apply] using kill k hk
  have act : E.map q ≤ normalizer (P : Set Q) := by
    rintro _ ⟨k,hk,rfl⟩
    apply le_normalizer_map f
    exact ⟨⟨k,hk⟩,le_normalizer_of_normal (mem_top _),rfl⟩
  have edge : E.map q = closure ({cj (q a) (q t),cj (q a) ((q t)^2)} : Set Q) := by
    rw [eq,MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton]
    simp only [cj,map_mul,map_inv,map_pow]
  have sub : K Q ≤ centralizer (P : Set Q) := by
    apply (triple_span five g (E.map q) (by rw [edge];exact subset_closure (by simp))
      (by rw [edge];exact subset_closure (by simp))).trans
    apply (closure_le _).mpr
    rintro _ ⟨k,hk,rfl⟩
    apply mem_centralizer_iff.mpr
    intro u hu
    have r := mem_centralizer_iff.mp aa _ ((mem_normalizer_iff.mp (act hk) u).mp hu)
    calc
      _ = k⁻¹ * (k*u*k⁻¹ * q a) * k := by unfold cj; group
      _ = _ := by rw [r];unfold cj;group
  have pk : P ≤ K Q := map_le_iff_le_comap.mpr (K_le_comap f)
  have triv : ⁅P,P⁆ = ⊥ := commutator_eq_bot_iff_le_centralizer.mpr (pk.trans sub)
  rw [commutator_eq_self] at triv
  have ker : K E ≤ f.ker := ((K E).map_eq_bot_iff).mp triv
  have := finiteIndex_of_le ker
  have : Finite (E ⧸ f.ker) := finiteIndex_iff_finite_quotient.mp inferInstance
  have ff : Finite (E.map q) := by
    rw [← range_subtype E,MonoidHom.map_range]
    exact Finite.of_surjective _ (QuotientGroup.rangeKerLift_surjective f)
  rw [edge,show cj (q a) ((q t)^2) = cj (cj (q a) (q t)) (q t) by
    rw [pow_two];unfold cj;group] at ff
  have ga : closure ({cj (q a) (q t),q t} : Set Q) = ⊤ := by
    let L := closure ({cj (q a) (q t),q t} : Set Q)
    have ht : q t ∈ L := subset_closure (by simp)
    have hx : cj (q a) (q t) ∈ L := subset_closure (by simp)
    apply top_unique
    rw [← g]
    apply (closure_le _).mpr
    refine Set.pair_subset_iff.mpr ⟨?_,ht⟩
    change q a ∈ L
    simpa only [cj,mul_inv_cancel_left,mul_inv_cancel,mul_one,mul_assoc]
      using L.mul_mem ht (L.mul_mem hx (L.inv_mem ht))
  have fin := (Single.adjacent five _ _).mp ff
  rw [ga] at fin
  exact Finite.of_surjective (⊤ : Subgroup Q).subtype (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

private theorem inside (a : G) (E : Subgroup G) (k : K E) :
    cm a k.val.val ∈ K G :=
  Axis.differences_le a (subset_closure ⟨k.val.val,K_le_comap E.subtype k.property,rfl⟩)

/-- Differences over the residual of the next edge normally generate
the ambient residual, even with conjugations restricted to the latter. -/
theorem internal (h : Five G) (gen : closure ({a,t} : Set G) = ⊤)
    (E : Subgroup G) (eq : E = closure ({cj a t,cj a (t^2)} : Set G)) :
    normalClosure (Set.range fun k : K E =>
      (⟨cm a k.val.val,inside a E k⟩ : K G)) = ⊤ := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have := (PC.residual_bound_of_step PC.step h gen).1
  apply (JI.ambient_iff_internal h _).mp
  apply finite_out h gen _ (QuotientGroup.mk'_surjective _) E eq
  intro k hk
  apply (QuotientGroup.eq_one_iff _).mpr
  exact subset_normalClosure ⟨_,⟨⟨k,hk⟩,rfl⟩,rfl⟩

private theorem eq_of_finite {B D : Type} [Group B] [Group D] [(K B).FiniteIndex]
    (f g : K B →* D) (fin : (Set.range fun k => (f k)⁻¹*g k).Finite) :
    ∀ k, f k = g k := by
  let L := f.eqLocus g
  let tag (u : K B) : Set.range (fun k => (f k)⁻¹*g k) :=
    ⟨(f u⁻¹)⁻¹*g u⁻¹,⟨u⁻¹,rfl⟩⟩
  have same (u v : K B) (e : tag u = tag v) : u⁻¹*v ∈ L := by
    have r := congrArg Subtype.val e
    simp only [tag,map_inv,inv_inv] at r
    change f (u⁻¹*v) = g (u⁻¹*v)
    rw [map_mul,map_mul,map_inv,map_inv]
    calc
      _ = (f u)⁻¹ * (f v*(g v)⁻¹) * g v := by group
      _ = _ := by rw [← r];group
  have := fin.to_subtype
  have : L.FiniteIndex := by
    apply finiteIndex_iff_finite_quotient.mpr
    apply Finite.of_injective (fun z : K B ⧸ L => tag (Quotient.out z))
    intro u v e
    have r := QuotientGroup.eq.mpr (same _ _ e)
    simpa only [Quotient.out_eq] using r
  have top := finiteIndex_eq_top L
  intro k
  exact show k ∈ L from top.symm ▸ mem_top _

/-- Every nontrivial homomorphism of the finite residual takes infinitely
many values on the same restricted set of commutators. -/
theorem infinite_image (h : Five G) (gen : closure ({a,t} : Set G) = ⊤)
    (E : Subgroup G) (eq : E = closure ({cj a t,cj a (t^2)} : Set G))
    {D : Type} [Group D] (u : K G →* D) (ne : u.ker ≠ ⊤) :
    (Set.range fun k : K E => u ⟨cm a k.val.val,inside a E k⟩).Infinite := by
  intro fin
  have := (edge_info h E eq).1
  let i := E.subtype.comp (K E).subtype
  let f := (MulAut.conj a⁻¹).toMonoidHom.comp i
  have m (k : K E) : i k ∈ K G := K_le_comap E.subtype k.property
  have n (k : K E) : f k ∈ K G :=
    (inferInstance : (K G).Normal).conj_mem _ (m k) a⁻¹
  let F := u.comp (f.codRestrict (K G) n)
  let I := u.comp (i.codRestrict (K G) m)
  have w (k : K E) : (F k)⁻¹ * I k = u ⟨cm a k.val.val,inside a E k⟩ := by
    change (u ⟨f k,n k⟩)⁻¹ * u ⟨i k,m k⟩ = _
    rw [← map_inv,← map_mul]
    apply congrArg u
    apply Subtype.ext
    change (a⁻¹*k.val.val*(a⁻¹)⁻¹)⁻¹ * k.val.val = cm a k.val.val
    unfold cm cj
    group
  have e := eq_of_finite F I (by simp_rw [w];exact fin)
  apply ne
  apply top_unique
  rw [← internal h gen E eq]
  apply normalClosure_le_normal
  rintro _ ⟨k,rfl⟩
  exact MonoidHom.mem_ker.mpr ((w k).symm.trans (inv_mul_eq_one.mpr (e k)))

/-- In an infinite group one already gets infinitely many conjugates
using only the finite residual of the next edge. -/
theorem infinite_orbit (h : Five G) (gen : closure ({a,t} : Set G) = ⊤)
    (E : Subgroup G) (eq : E = closure ({cj a t,cj a (t^2)} : Set G))
    (inf : ¬Finite G) :
    (Set.range fun k : K E => cj a k.val.val).Infinite := by
  have := (PC.residual_bound_of_step PC.step h gen).1
  have ne : (K G).subtype.ker ≠ ⊤ := by
    intro e
    apply inf
    apply finite_iff_K_eq_bot.mpr
    apply bot_unique
    intro k hk
    have m : (⟨k,hk⟩ : K G) ∈ (K G).subtype.ker := e.symm ▸ mem_top _
    exact mem_bot.mpr (MonoidHom.mem_ker.mp m)
  intro fin
  apply infinite_image h gen E eq (K G).subtype ne
  apply (fin.image (fun w => a⁻¹*w)).subset
  rintro _ ⟨k,rfl⟩
  exact ⟨_,⟨k,rfl⟩,rfl⟩

end Burnside5.Burnside.EdgeOrbit
