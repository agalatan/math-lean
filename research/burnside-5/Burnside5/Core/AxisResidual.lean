-- Burnside5/Core/AxisResidual.lean
import Burnside5.Core.AxisClass
import Burnside5.Core.TwoRows
import Burnside5.Core.JIWord

namespace Burnside5

namespace Burnside.Axis
open Subgroup Residual LF TwoRows
open scoped commutatorElement
variable {G : Type} [Group G] {x y : G}

abbrev N (z : G) := normalClosure ({z} : Set G)

theorem mem (z : G) : z ∈ N z := subset_normalClosure (Set.mem_singleton _)

theorem bound {z : G} (hz : z ∈ (⊤ : Subgroup G).lowerCentralSeries 3) :
    ⁅N z,N z⁆ ≤ (⊤ : Subgroup G).lowerCentralSeries 8 := by
  let L := (⊤ : Subgroup G).lowerCentralSeries 8
  let f := QuotientGroup.mk' L
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective _
  have small : N z ≤ (centralizer ({f z} : Set _)).comap f := by
    apply (closure_le _).mpr
    intro u hu
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hu
    obtain ⟨hv',e⟩ := Set.mem_iUnion.mp hv
    have hvv : v = z := Set.mem_singleton_iff.mp hv'
    subst v
    obtain ⟨a,rfl⟩ := isConj_iff.mp e
    have hh : cm z (cj z a⁻¹) ∈ L :=
      (Depth.At.conj_self (i:=3) (a:=z) hz (Depth.at_zero a⁻¹)).reindex (j:=8) rfl
    have he : f (cm z (cj z a⁻¹)) = 1 := (QuotientGroup.eq_one_iff _).mpr hh
    apply mem_centralizer_singleton_iff.mpr
    apply Commute.symm
    apply Square.cm_eq_one.mp
    simpa only [cm,cj,inv_inv,map_inv,map_mul] using he
  have hn : ((N z).map f).Normal := (inferInstance : (N z).Normal).map f sur
  have eq : f.ker = L := QuotientGroup.ker_mk' _
  change ⁅N z,N z⁆ ≤ L
  rw [← eq,← Subgroup.map_eq_bot_iff,Subgroup.map_commutator,
    Subgroup.commutator_eq_bot_iff_le_centralizer,map_le_iff_le_comap]
  apply normalClosure_le_normal
  apply Set.singleton_subset_iff.mpr
  apply mem_centralizer_iff.mpr
  rintro _ ⟨a,ha,rfl⟩
  exact (mem_centralizer_singleton_iff.mp (show f a ∈ centralizer ({f z} : Set _)
    from small ha))

theorem upper (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    {z : G} (hz : z ∈ (⊤ : Subgroup G).lowerCentralSeries 3) :
    ⁅⁅N z,N z⁆,N z⁆ ≤ K G := by
  rw [residual_gamma h gen]
  exact (commutator_mono (bound hz)
    (normalClosure_le_normal (Set.singleton_subset_iff.mpr hz))).trans
      (Depth.lower_comm G 8 3)

theorem errors_upper (z : G) {H : Subgroup G} (le : H ≤ N z) :
    errors z H ⊆ (⁅⁅N z,N z⁆,N z⁆ : Subgroup G) := by
  rintro _ ⟨a,ha,rfl⟩
  change cm z (cj z a) ∈ ⁅⁅N z,N z⁆,N z⁆
  rw [Depth.self_cj,commutator_comm ⁅N z,N z⁆ (N z)]
  have he (u v : G) : cm u v = ⁅u⁻¹,v⁻¹⁆ := by simp [cm,cj,commutatorElement_def,mul_assoc]
  rw [he z (cm z a),he z a]
  exact commutator_mem_commutator (inv_mem (mem z))
    (inv_mem (commutator_mem_commutator (inv_mem (mem z)) (inv_mem (le ha))))

end Burnside.Axis

namespace Burnside.Axis
open Subgroup Residual LF TwoRows
variable {G : Type} [Group G] {x y : G}

theorem mw {J : Type} [Group J] (f : G →* J) (i : Bool) (x y : G) :
    f (w i x y) = w i (f x) (f y) := by
  cases i <;> simp [w,word,TC.eval,TC.letter,TC.localMap]

theorem finite_of_local (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    {i : Bool} (he : w i x y ∈ radical G) : Finite G := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  let f := QuotientGroup.mk' (radical G)
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective _
  apply finite_of_quotient
  apply finite (five_of_surjective h f sur) (generated_of_surjective gen f sur) (i:=i)
  rw [← mw]
  exact (QuotientGroup.eq_one_iff _).mpr he

theorem finite_mod (h : Five G) (gen : closure ({x,y} : Set G) = ⊤)
    {i : Bool} {H : Subgroup G} (s : H.IsSubnormal) (m : w i x y ∈ H) :
    Finite (G ⧸ normalClosure (errors (w i x y) H)) := by
  let P := normalClosure (errors (w i x y) H)
  let f := QuotientGroup.mk' P
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective _
  apply finite_of_local (five_of_surjective h f sur) (generated_of_surjective gen f sur) (i:=i)
  rw [← mw]
  exact errors_quotient s m (fun _ hz => subset_normalClosure hz) h

end Burnside.Axis

end Burnside5
