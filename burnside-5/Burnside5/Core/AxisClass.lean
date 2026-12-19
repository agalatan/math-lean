-- Burnside5/Core/AxisClass.lean
import Burnside5.Core.AxisTrace
import Burnside5.Core.Main

namespace Burnside5

namespace Burnside.Axis
open TC TC.Validation Subgroup Residual
variable {G : Type*} [Group G]
theorem fivefold (h : Five G) {i : Bool} {x y : G} (e : w i x y = 1) :
    ∀ a ∈ ({x,y} : Set G), ∀ b ∈ ({x,y} : Set G), ∀ c ∈ ({x,y} : Set G),
      cm (cm (cm (cm x y) a) b) c = 1 := by
  obtain ⟨D,ok⟩ := cert i
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨hr,hs⟩,hn⟩,ht⟩ := ok
  let f := localMap x y
  have base : ∀ u ∈ [word i], eval f u = 1 := by simpa [f,w] using e
  have hp : Premises D f ⊥ := by
    refine ⟨hr,fun u hu => allowed_sound h f base (hs u ?_),by simp [hn]⟩
    simpa using hu
  have pick (a : G) (ha : a ∈ ({x,y} : Set G)) : ∃ u ∈ both, eval f u = a := by
    rcases Set.mem_insert_iff.mp ha with rfl|ha
    · exact ⟨[0],by simp [both],(ev_single f _).trans rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp ha
      exact ⟨[2],by simp [both],(ev_single f _).trans rfl⟩
  intro a ha b hb c hc
  obtain ⟨u,hu,rfl⟩ := pick _ ha
  obtain ⟨v,hv,rfl⟩ := pick _ hb
  obtain ⟨r,hr',rfl⟩ := pick _ hc
  have hm : compress false (commW (commW (commW (commW [0] [2]) u) v) r) ∈ targets D := by
    rw [ht]
    exact List.mem_flatMap.mpr ⟨u,hu,List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨r,hr',rfl⟩⟩⟩
  have hit := mem_bot.mp (targets_sound hp _ hm)
  rw [ev_compress h,ev_comm,ev_comm,ev_comm,ev_comm,ev_single,ev_single] at hit
  exact hit

private theorem next_term {a b z : G} {n : ℕ}
    (gen : closure ({a,b} : Set G) = ⊤)
    (ha : Burnside.cm z a ∈ upperCentralSeries G n)
    (hb : Burnside.cm z b ∈ upperCentralSeries G n) :
    z ∈ upperCentralSeries G (n+1) := by
  let H := upperCentralSeries G n
  let q := QuotientGroup.mk' H
  have hq := generated_of_surjective gen q (QuotientGroup.mk'_surjective H)
  have hc (w : G) (hw : Burnside.cm z w ∈ H) : q w * q z = q z * q w := by
    apply cm_eq_one_iff.mp
    have e : q (Burnside.cm z w) = 1 := (QuotientGroup.eq_one_iff _).mpr hw
    simpa only [Burnside.cm,Burnside.cj,map_inv,map_mul] using e
  have he : q z ∈ centralizer ({q a,q b} : Set (G ⧸ H)) := by
    apply mem_centralizer_iff.mpr
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact hc _ ha
    · obtain rfl := Set.mem_singleton_iff.mp ht
      exact hc _ hb
  rw [← centralizer_closure, hq, coe_top, centralizer_univ] at he
  apply mem_upperCentralSeries_succ_iff.mpr
  intro t
  apply (QuotientGroup.eq_one_iff (N := H) _).mp
  change q _ = 1
  rw [commutatorElement_def,map_mul,map_mul,map_mul,map_inv,map_inv,
    ← mem_center_iff.mp he (q t)]
  group

theorem class_bound (h : Five G) {i : Bool} {x y : G}
    (gen : closure ({x,y} : Set G) = ⊤) (e : w i x y = 1) :
    (⊤ : Subgroup G).lowerCentralSeries 4 = ⊥ := by
  have hx : x ∈ ({x,y} : Set G) := by simp
  have hy : y ∈ ({x,y} : Set G) := by simp
  have b2 (a : G) (ha : a ∈ ({x,y} : Set G)) (b : G) (hb : b ∈ ({x,y} : Set G)) :
      cm (cm (cm x y) a) b ∈ upperCentralSeries G 1 := by
    apply next_term (n:=0) gen
    · rw [fivefold h e a ha b hb x hx]; exact one_mem _
    · rw [fivefold h e a ha b hb y hy]; exact one_mem _
  have b1 (a : G) (ha : a ∈ ({x,y} : Set G)) : cm (cm x y) a ∈ upperCentralSeries G 2 :=
    next_term gen (b2 a ha x hx) (b2 a ha y hy)
  have hc : cm x y ∈ upperCentralSeries G 3 := next_term gen (b1 x hx) (b1 y hy)
  have m (a : G) : cm a a ∈ upperCentralSeries G 3 := by
    rw [show cm a a = 1 by unfold cm cj; group]; exact one_mem _
  apply lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mpr
  apply top_of_contains_pair gen
  · exact next_term gen (m _) hc
  · apply next_term gen _ (m _)
    rw [show cm y x = (cm x y)⁻¹ by unfold cm cj; group]
    exact inv_mem hc

theorem finite (h : Five G) {i : Bool} {x y : G}
    (gen : closure ({x,y} : Set G) = ⊤) (e : w i x y = 1) : Finite G := by
  have : Group.FG G := Group.fg_iff.mpr ⟨_,gen,by simp⟩
  have hi := PC.lower_finite_index h 4
  rw [class_bound h gen e] at hi
  exact (finite_iff_finite_and_finiteIndex (⊥ : Subgroup G)).mpr ⟨inferInstance,hi⟩

end Burnside.Axis

end Burnside5
