-- codex-2f29. The ordinary group and pairs in a group with central fifth powers.
import Nineteen
import Burnside5.Core.PCClass
import Burnside5.Core.FortyTwo

namespace Fifth.Small
open Subgroup Burnside5.Burnside Residual
variable {E : Type*} [Group E] {x y : E}

theorem generator_pair (x y : E) :
    let A := closure ({x,y} : Set E)
    let a : A := ⟨x,subset_closure (Set.mem_insert _ _)⟩
    let b : A := ⟨y,subset_closure (by simp)⟩
    closure ({a,b} : Set A) = ⊤ := by
  intro A a b
  apply map_injective A.subtype_injective
  rw [MonoidHom.map_closure,Subgroup.map_top,A.subtype_range,Set.image_pair]
  rfl

theorem central_five (h : ∀ a z : E, Commute (a^5) z) : Five (E ⧸ center E) := by
  intro z
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective (center E) z
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (mem_center_iff.mpr (fun u => (h v u).eq.symm))

theorem class13_of_finite_center (h : ∀ a z : E, Commute (a^5) z)
    (gen : closure ({x,y} : Set E) = ⊤) (fin : Finite (E ⧸ center E)) : L E 13 = ⊥ := by
  let Q := E ⧸ center E
  let q := QuotientGroup.mk' (center E)
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
  have g := generated_of_surjective gen q sur
  have b : K Free.B = L Free.B 12 := PC.residual_eq_of_step PC.step Free.five Free.generated
  have small : L Q 12 = ⊥ := by
    have e : K Q = L Q 12 := PC.residual_eq_of_free b (central_five h) g
    rw [← e]
    exact le_bot_iff.mp (by simpa using (finite_image_kills_K (MonoidHom.id Q)))
  have eq : (L E 12).map q = ⊥ := by
    rw [L,map_lowerCentralSeries,Subgroup.map_top,MonoidHom.range_eq_top_of_surjective _ sur]
    exact small
  have le : L E 12 ≤ center E := by
    rw [Subgroup.map_eq_bot_iff] at eq
    simpa only [q,QuotientGroup.ker_mk'] using eq
  exact lowerCentralSeries_succ_eq_bot _ le

theorem class13_of_word (h : ∀ a z : E, Commute (a^5) z)
    (gen : closure ({x,y} : Set E) = ⊤)
    (hw : FortyTwo.word x y ∈ center E) : L E 13 = ⊥ := by
  apply class13_of_finite_center h gen
  let q := QuotientGroup.mk' (center E)
  have z : FortyTwo.word (q x) (q y) = 1 := by
    rw [← FortyTwo.naturality]
    exact (QuotientGroup.eq_one_iff _).mpr hw
  have f := FortyTwo.finite_of_zero (central_five h) z
  rw [generated_of_surjective gen q (QuotientGroup.mk'_surjective _)] at f
  exact Finite.of_surjective _ (Subgroup.topEquiv (G := E ⧸ center E)).surjective

theorem class13_of_B (h : ∀ a z : E, Commute (a^5) z)
    (gen : closure ({x,y} : Set E) = ⊤) (fin : Finite Free.B) : L E 13 = ⊥ := by
  apply class13_of_finite_center h gen
  let q := QuotientGroup.mk' (center E)
  let f := Free.lift (central_five h) (q x) (q y)
  have sur : f.range = ⊤ :=
    (Free.range_lift _ _ _).trans (generated_of_surjective gen q (QuotientGroup.mk'_surjective _))
  exact Finite.of_surjective f (MonoidHom.range_eq_top.mp sur)

theorem power25_of_B (h : ∀ a z : E, Commute (a^5) z)
    (fin : Finite Free.B) (x y : E) : (x*y)^25 = x^25*y^25 := by
  let A := closure ({x,y} : Set E)
  let a : A := ⟨x,subset_closure (Set.mem_insert _ _)⟩
  let b : A := ⟨y,subset_closure (by simp)⟩
  have g : closure ({a,b} : Set A) = ⊤ := generator_pair x y
  have hc : ∀ t u : A, Commute (t^5) u := fun t u => Subtype.ext (h t.val u.val).eq
  have r : L A 13 = ⊥ := class13_of_B hc g fin
  have s : L A 19 = ⊥ := le_bot_iff.mp
    ((lowerCentralSeries_antitone _ (by decide : 13 ≤ 19)).trans r.le)
  exact congrArg Subtype.val (classNineteen hc s a b)

theorem infinite_of_failure (h : ∀ a z : E, Commute (a^5) z)
    (fail : (x*y)^25 ≠ x^25*y^25) : ¬Finite Free.B :=
  fun fin => fail (power25_of_B h fin x y)

#print axioms generator_pair
#print axioms central_five
#print axioms class13_of_finite_center
#print axioms class13_of_word
#print axioms class13_of_B
#print axioms power25_of_B
#print axioms infinite_of_failure
end Fifth.Small
