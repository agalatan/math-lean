import Elementary

/-!
For any finite subgroup A of an exponent-five group G with finite centralizer,
there is a largest finite subgroup of G containing A. The centralizer need
only be finite for the subgroup as a whole.
-/
namespace Burnside5.Burnside.Block
open Subgroup Engel
variable {G : Type} [Group G]

private theorem larger (h : Five G) {I U : Subgroup G} (fu : Finite U) (lt : I < U) :
    I < U ⊓ normalizer I := by
  have pg : IsPGroup 5 U := by
    intro g
    exact ⟨1,by rw [pow_one]; exact Subtype.ext (h g.val)⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have := pg.isNilpotent
  have e := Group.normalizerCondition_of_isNilpotent (I.subgroupOf U)
    (lt_top_iff_ne_top.mpr (fun q ↦ lt.not_ge (subgroupOf_eq_top.mp q)))
  rw [← subgroupOf_normalizer_eq lt.le] at e
  refine lt_of_le_not_ge (le_inf lt.le le_normalizer) ?_
  exact fun q ↦ e.not_ge (fun g hg ↦ q (show g.val ∈ U ⊓ normalizer I from ⟨g.property,hg⟩))

private theorem first (x y : G) (n : ℕ) :
    seq x y (n+1) = seq (cm x y) y n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun u ↦ cm u y) ih

private def L (H T : Subgroup G) := H ⊓ centralizer (T : Set G)

private theorem encode {H T : Subgroup G} {y : G}
    (hy : y ∈ normalizer (H : Set G)) (ty : y ∈ normalizer (T : Set G)) (n : ℕ) :
    Nonempty ({x : L H T // seq x.val y n = 1} ↪
      (Fin n → L H (closure (insert y (T : Set G))))) := by
  classical
  induction n with
  | zero =>
    exact ⟨⟨fun _ i ↦ Fin.elim0 i,fun u v _ ↦ Subtype.ext (Subtype.ext
      ((show u.val.val = 1 from u.property).trans (show v.val.val = 1 from v.property).symm))⟩⟩
  | succ n ih =>
    let S := L H T
    let V := L H (closure (insert y (T : Set G)))
    have inside (x : S) : cm x.val y ∈ S := by
      have g : y⁻¹ * x.val * y ∈ centralizer (T : Set G) := by
        apply mem_centralizer_iff.mpr
        intro z hz
        have e := mem_centralizer_iff.mp x.property.2 _
          ((mem_normalizer_iff.mp ty z).mp hz)
        calc
          _ = y⁻¹ * (y * z * y⁻¹ * x.val) * y := by group
          _ = _ := by rw [e]; group
      exact S.mul_mem (S.inv_mem x.property)
        ⟨(mem_normalizer_iff''.mp hy _).mp x.property.1,g⟩
    let d (x : S) : S := ⟨cm x.val y,inside x⟩
    let f (z : S) : S := if e : ∃ t, d t = z then e.choose else 1
    have right (x : S) : d (f (d x)) = d x := by
      have e : ∃ t, d t = d x := ⟨x,rfl⟩
      simp only [f,dite_eq_left e,e.choose_spec]
    have diff (x u : S) (e : d u = d x) : x.val * u.val⁻¹ ∈ V := by
      have w : x.val⁻¹ * y * x.val = u.val⁻¹ * y * u.val := by
        have q := congrArg (fun z : S ↦ y * z.val⁻¹) e.symm
        simpa [d,cm,cj,mul_assoc] using q
      refine ⟨H.mul_mem x.property.1 (H.inv_mem u.property.1),?_⟩
      rw [centralizer_closure]
      apply mem_centralizer_iff.mpr
      intro t ht
      rcases Set.mem_insert_iff.mp ht with rfl | ht
      · calc
          _ = x.val * (x.val⁻¹ * t * x.val) * u.val⁻¹ := by group
          _ = _ := by rw [w]; group
      · exact mem_centralizer_iff.mp (S.mul_mem x.property (S.inv_mem u.property)).2 _ ht
    let o (x : S) : V := ⟨_,diff x _ (right x)⟩
    obtain ⟨c⟩ := ih
    let R := {x : S // seq x.val y (n+1) = 1}
    let g (x : R) : {x : S // seq x.val y n = 1} :=
      ⟨d x.val,(first x.val.val y n).symm.trans x.property⟩
    refine ⟨⟨fun x ↦ Fin.cons (o x.val) (c (g x)),?_⟩⟩
    intro x z eq
    have a : d x.val = d z.val := congrArg Subtype.val (c.injective (show c (g x) = c (g z)
      from funext fun i ↦ by simpa using congrFun eq i.succ))
    have b : x.val.val * (f (d x.val)).val⁻¹ = z.val.val * (f (d z.val)).val⁻¹ :=
      congrArg Subtype.val (show o x.val = o z.val by simpa using congrFun eq 0)
    rw [a] at b
    exact Subtype.ext (Subtype.ext (mul_right_cancel b))

private def bounded (A T : Subgroup G) :=
  ∃ n : ℕ, ∀ H : Subgroup G, Finite H → H ≤ centralizer (H : Set G) →
      A ≤ normalizer (H : Set G) → Nat.card (L H T) ≤ n

private theorem propagate (h : Five G) {A T : Subgroup G} {y : G}
    (hy : y ∈ A) (ty : y ∈ normalizer (T : Set G))
    (p : bounded A (closure (insert y (T : Set G)))) : bounded A T := by
  obtain ⟨n,b⟩ := p
  refine ⟨n^4,fun H fH comm ah ↦ ?_⟩
  let S := L H T
  let V := L H (closure (insert y (T : Set G)))
  have : Finite V := Finite.of_injective _ (inclusion_injective
    (show V ≤ H from inf_le_left))
  have g (x : S) : seq x.val y 4 = 1 := four h comm x.property.1 (ah hy)
  obtain ⟨c⟩ := encode (ah hy) ty 4
  have bound : Nat.card S ≤ Nat.card (Fin 4 → V) :=
    Nat.card_le_card_of_injective (fun x ↦ c ⟨x,g x⟩)
      (fun x z e ↦ congrArg Subtype.val (c.injective e))
  exact bound.trans (by
    rw [Nat.card_fun,Nat.card_fin]
    exact Nat.pow_le_pow_left (b H fH comm ah) 4)

theorem abelian_bound (h : Five G) (A : Subgroup G) [Finite A]
    [Finite (centralizer (A : Set G))] :
    ∃ n : ℕ, ∀ H : Subgroup G, Finite H → H ≤ centralizer (H : Set G) →
      A ≤ normalizer (H : Set G) → Nat.card H ≤ n := by
  have base : bounded A A := by
    refine ⟨Nat.card (centralizer (A : Set G)),fun H _ _ _ ↦ ?_⟩
    exact Nat.card_le_card_of_injective _ (inclusion_injective
      (show L H A ≤ centralizer (A : Set G) from inf_le_right))
  suffices bounded A ⊥ by
    obtain ⟨n,b⟩ := this
    have u : centralizer ((⊥ : Subgroup G) : Set G) = ⊤ :=
      centralizer_eq_top_iff_subset.mpr (fun x hx ↦ (bot_le : (⊥ : Subgroup G) ≤ center G) hx)
    exact ⟨n, fun H fH co ah ↦ by simpa only [L,u,inf_top_eq] using b H fH co ah⟩
  by_contra fail
  let B := {T : Subgroup G | T ≤ A ∧ ¬ bounded A T}
  have fin : B.Finite := by
    have fa : (A : Set G).Finite := (inferInstance : Finite A)
    exact Set.Finite.of_injOn (f := fun T : Subgroup G ↦ (T : Set G))
      (fun _ ht ↦ ht.1) (fun _ _ _ _ e ↦ SetLike.coe_injective e) fa.powerset
  obtain ⟨T,⟨ta,nt⟩,maxT⟩ := fin.exists_maximal ⟨⊥,bot_le,fail⟩
  have lt : T < A := lt_of_le_of_ne ta (by rintro rfl; exact nt base)
  obtain ⟨y,⟨hy,ty⟩,ny⟩ := IsConcreteLE.exists_of_lt (larger h inferInstance lt)
  let U := closure (insert y (T : Set G))
  have ua : U ≤ A := (closure_le _).mpr (Set.insert_subset hy ta)
  have tu : T ≤ U := fun _ ht ↦ subset_closure (Set.mem_insert_of_mem _ ht)
  exact ny (maxT (show U ∈ B from ⟨ua,fun b ↦ nt (propagate h hy ty b)⟩)
    tu (subset_closure (Set.mem_insert _ _)))

theorem overgroup_bound (h : Five G) (A : Subgroup G) [Finite A]
    [Finite (centralizer (A : Set G))] :
    ∃ n : ℕ, ∀ H : Subgroup G, Finite H → A ≤ H → Nat.card H ≤ n := by
  obtain ⟨n,b⟩ := abelian_bound h A
  refine ⟨n^(n+1),fun H fH ah ↦ ?_⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have pg : IsPGroup 5 H := fun g ↦ ⟨1,by rw [pow_one]; exact Subtype.ext (h g.val)⟩
  have := pg.isNilpotent
  obtain ⟨V,nv,ev⟩ := abelian_normal H
  let W := V.map H.subtype
  let e : V ≃* W := V.equivMapOfInjective H.subtype H.subtype_injective
  have fw : Finite W := Finite.of_equiv _ e.toEquiv
  have wc : W ≤ centralizer (W : Set G) := by
    intro x hx
    apply mem_centralizer_iff.mpr
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
    exact congrArg H.subtype (mem_centralizer_iff.mp (ev.le ha) _ hw)
  have aw : A ≤ normalizer (W : Set G) := by
    intro a ha
    let u : H := ⟨a,ah ha⟩
    apply mem_normalizer_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨r,hr,rfl⟩ := mem_map.mp hx
      exact mem_map.mpr ⟨_,nv.conj_mem _ hr u,rfl⟩
    · intro hx
      obtain ⟨r,hr,eq⟩ := mem_map.mp hx
      refine mem_map.mpr ⟨_,nv.conj_mem' _ hr u,?_⟩
      rw [map_mul,map_mul,eq,map_inv]
      change a⁻¹ * (a*x*a⁻¹) * a = x
      group
  have l : Nat.card V ≤ n := (Nat.card_congr e.toEquiv).le.trans (b W fw wc aw)
  exact (abelian_card H V ev).trans ((Nat.pow_le_pow_right Nat.card_pos
    (Nat.succ_le_succ l)).trans (Nat.pow_le_pow_left l _))

private theorem smallNorm {A I : Subgroup G} [Finite I]
    [Finite (centralizer (A : Set G))] (ai : A ≤ I) : Finite (normalizer (I : Set G)) := by
  have : Finite (centralizer (I : Set G)) :=
    Finite.of_injective _ (inclusion_injective (centralizer_le ai))
  have : Finite I.normalizerMonoidHom.ker := by
    rw [normalizerMonoidHom_ker]
    exact Finite.of_equiv _ (subgroupOfEquivOfLe (centralizer_le_normalizer (I : Set G))).symm.toEquiv
  have : Finite (normalizer (I : Set G) ⧸ I.normalizerMonoidHom.ker) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange I.normalizerMonoidHom).symm.toEquiv
  exact Finite.of_equiv _ (groupEquivQuotientProdSubgroup
    (s := I.normalizerMonoidHom.ker)).symm

private theorem maxOver (h : Five G) {A : Subgroup G} [Finite A]
    [Finite (centralizer (A : Set G))] (P : Subgroup G → Prop)
    (se : ∃ I, P I) (good : ∀ I, P I → Finite I ∧ A ≤ I) :
    ∃ I, P I ∧ ∀ J, P J → ¬ I < J := by
  classical
  obtain ⟨n,b⟩ := overgroup_bound h A
  let R (m : ℕ) := ∃ I, P I ∧ Nat.card I = m
  have bound (I : Subgroup G) (p : P I) := b I (good I p).1 (good I p).2
  obtain ⟨T,pt⟩ := se
  have top : R (Nat.findGreatest R n) :=
    Nat.findGreatest_spec (bound T pt) ⟨T,pt,rfl⟩
  obtain ⟨I,pi,hi⟩ := top
  refine ⟨I,pi,fun J pj lt ↦ ?_⟩
  have fJ : (J : Set G).Finite := (good J pj).1
  have l : Nat.card I < Nat.card J := by
    change Nat.card (I : Set G) < Nat.card (J : Set G)
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard lt fJ
  rw [hi] at l
  exact l.not_ge (Nat.le_findGreatest (bound J pj) ⟨J,pj,rfl⟩)

theorem finite_join (h : Five G) {A : Subgroup G} [Finite A]
    [Finite (centralizer (A : Set G))] {P Q : Subgroup G} (fp : Finite P) (fq : Finite Q)
    (ap : A ≤ P) (aq : A ≤ Q) : Finite (↥(P ⊔ Q)) := by
  by_contra nf
  let bad (I : Subgroup G) := ∃ U V : Subgroup G, Finite U ∧ Finite V ∧ A ≤ I ∧
    I = U ⊓ V ∧ ¬ Finite (↥(U ⊔ V))
  have start : ∃ I, bad I := ⟨P ⊓ Q,P,Q,fp,fq,le_inf ap aq,rfl,nf⟩
  have good (I : Subgroup G) (p : bad I) : Finite I ∧ A ≤ I := by
    obtain ⟨U,_,fU,_,ai,eq,_⟩ := p
    exact ⟨Finite.of_injective _ (inclusion_injective (show I ≤ U from eq.le.trans inf_le_left)),ai⟩
  obtain ⟨I,bi,maxI⟩ := maxOver h bad start good
  have fi := (good I bi).1
  obtain ⟨U,V,fu,fv,ai,eqI,fail⟩ := bi
  have iu : I ≤ U := eqI.le.trans inf_le_left
  have iv : I ≤ V := eqI.le.trans inf_le_right
  let N := normalizer (I : Set G)
  have fn : Finite N := smallNorm ai
  have combine {R S : Subgroup G} (fr : Finite R) (fs : Finite S) (lt : I < R ⊓ S) :
      Finite (↥(R ⊔ S)) := by
    by_contra e
    exact maxI (R ⊓ S) ⟨R,S,fr,fs,ai.trans lt.le,rfl,e⟩ lt
  have lu : I < U := lt_of_le_of_ne iu (by
    intro e
    have le : U ≤ V := e ▸ iv
    rw [sup_of_le_right le] at fail
    exact fail fv)
  have lv : I < V := lt_of_le_of_ne iv (by
    intro e
    have le : V ≤ U := e ▸ iu
    rw [sup_of_le_left le] at fail
    exact fail fu)
  have grow : I < U ⊓ N := larger h fu lu
  have d : I < (U ⊔ N) ⊓ (V ⊔ N) :=
    grow.trans_le (inf_le_right.trans (le_inf le_sup_right le_sup_right))
  have big := combine (combine fu fn grow) (combine fv fn (larger h fv lv)) d
  have le : U ⊔ V ≤ (U ⊔ N) ⊔ (V ⊔ N) := sup_le_sup le_sup_left le_sup_left
  exact fail (Finite.of_injective _ (inclusion_injective le))

theorem largest (h : Five G) (A : Subgroup G) [Finite A]
    [Finite (centralizer (A : Set G))] :
    ∃ M : Subgroup G, Finite M ∧ A ≤ M ∧ (∀ U : Subgroup G, Finite U → A ≤ U → U ≤ M)
      ∧ normalizer (M : Set G) = M := by
  obtain ⟨M,⟨fm,am⟩,maxM⟩ := maxOver h (A := A) (fun I ↦ Finite I ∧ A ≤ I)
    ⟨A,inferInstance,le_rfl⟩ (fun _ z ↦ z)
  have le (U : Subgroup G) (fu : Finite U) (au : A ≤ U) : U ≤ M := by
    have q := maxM (M ⊔ U) ⟨finite_join h fm fu am au,am.trans le_sup_left⟩
    exact le_sup_right.trans (Classical.byContradiction fun ng ↦ q (lt_of_le_not_ge le_sup_left ng))
  exact ⟨M,fm,am,le,le_antisymm (le _ (smallNorm am) (am.trans le_normalizer)) le_normalizer⟩

#print axioms largest
end Burnside5.Burnside.Block

#print axioms Burnside5.Burnside.Block.abelian_bound
#print axioms Burnside5.Burnside.Block.overgroup_bound
#print axioms Burnside5.Burnside.Block.finite_join
