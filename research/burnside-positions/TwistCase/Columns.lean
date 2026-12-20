-- codex-2f29. Three columns generate an exact fibre product.
import Copies
import Burnside5.Core.TriplePure

namespace Burnside5.Burnside.TwistCase
open Subgroup TwistRow Residual InfinitePermAndTwistRow

variable {G : Type*} [Group G] {a u : G} {k : ℕ}

def shiftC (a u : G) (i : Fin 5) : G :=
  let b := cj a u
  cj (cj b u) (b^i.val)⁻¹

def columns (a u : G) : Subgroup (Fin 5 → G) :=
  closure ({fun _ => a, fun _ => cj a u, shiftC a u} : Set (Fin 5 → G))

def pack (h : Five G) (a u : G) : Free.B →* (Fin 5 → G) where
  toFun w i := shear h a u i w
  map_one' := funext fun i => map_one (shear h a u i)
  map_mul' w v := funext fun i => map_mul (shear h a u i) w v

theorem pack_triple (h : Five G) (a u : G) :
    (Triple.triple Free.x Free.y).map (pack h a u) = columns a u := by
  have x : pack h a u Free.x = (fun _ => a) := by
    funext i
    exact Free.lift_x h _ _
  have y (i : Fin 5) : pack h a u Free.y i = (a ^ i.val)⁻¹ * u := Free.lift_y h _ _
  have b : pack h a u (cj Free.x Free.y) = (fun _ => cj a u) := by
    unfold cj
    rw [map_mul,map_mul,map_inv,x]
    funext i
    simp only [Pi.mul_apply,Pi.inv_apply,y]
    group
  have c : pack h a u (cj Free.x (Free.y ^ 2)) = shiftC a u := by
    rw [show cj Free.x (Free.y ^ 2) = cj (cj Free.x Free.y) Free.y by
      unfold cj; rw [pow_two]; group]
    rw [show cj (cj Free.x Free.y) Free.y = Free.y⁻¹ * (cj Free.x Free.y) * Free.y from rfl,
      map_mul,map_mul,map_inv,b]
    funext i
    have e (n : ℕ) : (cj a u) ^ n = u⁻¹ * a ^ n * u := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,ih,pow_succ]; unfold cj; group
    simp only [Pi.mul_apply,Pi.inv_apply,y,shiftC,e]
    unfold cj
    group
  rw [Triple.triple,MonoidHom.map_closure,Set.image_insert_eq,Set.image_insert_eq,
    Set.image_singleton,x,b,c,columns]

theorem allColumns (h : Five G) (gen : closure ({a,u} : Set G) = ⊤)
    (hk : k = 2 ∨ k = 3) (ht : Twist a u k)
    (v : Fin 5 → G) (hv : ∀ i, v i ∈ K G) : v ∈ columns a u := by
  have := Triple.pure_index Free.five Free.generated
  obtain ⟨w,hw,all⟩ := prescribed h gen hk ht (Triple.triple Free.x Free.y).normalCore
    (fun i => ⟨v i,hv i⟩)
  rw [← pack_triple h]
  exact mem_map.mpr ⟨w,normalCore_le _ hw,funext all⟩

def triple (a u : G) := closure ({a,cj a u,cj (cj a u) u} : Set G)

theorem at_zero (a u : G) : shiftC a u 0 = cj (cj a u) u := by simp [shiftC,cj]

theorem constant_mod (h : Five G) (gen : closure ({a,u} : Set G) = ⊤)
    (ht : Twist a u k) {v : Fin 5 → G} (hv : v ∈ columns a u) (i : Fin 5) :
    QuotientGroup.mk' (K G) (v i) = QuotientGroup.mk' (K G) (v 0) := by
  let q := QuotientGroup.mk' (K G)
  have he : Commute (q a) (cj (q a) (q u)) := by
    have e : cm a (cj a u) ∈ K G := by
      rw [← (twist_normal_generator h gen k (marked ht)).1]
      exact subset_normalClosure (Set.mem_singleton _)
    have z : q (cm a (cj a u)) = 1 := (QuotientGroup.eq_one_iff _).mpr e
    apply Triangle.cm_one_iff.mp
    simpa only [cm,cj,map_inv,map_mul] using z
  change q (v i) = q (v 0)
  induction hv using Subgroup.closure_induction with
  | mem v hv =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · rfl
    · rfl
    rw [at_zero]
    have r := ((Triangle.cj_comm he (q u)).symm.pow_right i.val).inv_right
    simpa only [shiftC,cj,map_inv,map_pow,map_mul] using Triangle.cj_fix r
  | one => rfl
  | mul _ _ _ _ hv hw => simp only [Pi.mul_apply,map_mul,hv,hw]
  | inv _ _ hv => simp only [Pi.inv_apply,map_inv,hv]

theorem at_zero_image (a u : G) : (columns a u).map (Pi.evalMonoidHom _ 0) = triple a u := by
  simp only [columns,MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton,
    Pi.evalMonoidHom_apply,at_zero,triple]

theorem exact_columns (h : Five G) (gen : closure ({a,u} : Set G) = ⊤)
    (hk : k = 2 ∨ k = 3) (ht : Twist a u k) (v : Fin 5 → G) :
    v ∈ columns a u ↔ v 0 ∈ triple a u ∧
      ∀ i, QuotientGroup.mk' (K G) (v i) = QuotientGroup.mk' (K G) (v 0) := by
  constructor
  · intro hv
    refine ⟨?_,constant_mod h gen ht hv⟩
    rw [← at_zero_image]
    exact mem_map.mpr ⟨v,hv,rfl⟩
  · rintro ⟨hz,he⟩
    rw [← at_zero_image] at hz
    obtain ⟨w,hw,eq⟩ := mem_map.mp hz
    change w 0 = v 0 at eq
    have m : v * w⁻¹ ∈ columns a u := by
      apply allColumns h gen hk ht
      intro i
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' (K G) (v i * (w i)⁻¹) = 1
      rw [map_mul,map_inv,he i,constant_mod h gen ht hw i,eq,mul_inv_cancel]
    simpa using (columns a u).mul_mem m hw

def prodFive (v : Fin 5 → G) := v 0 * v 1 * v 2 * v 3 * v 4

/-- Every residual value is a single ordered product. No generated closure is taken. -/
theorem norms (h : Five G) (gen : closure ({a,u} : Set G) = ⊤)
    (hk : k = 2 ∨ k = 3) (ht : Twist a u k) :
    prodFive '' (columns a u : Set (Fin 5 → G)) = (K G : Set G) := by
  ext g
  constructor
  · rintro ⟨v,hv,rfl⟩
    have e := constant_mod h gen ht hv
    let q := QuotientGroup.mk' (K G)
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (K G) (prodFive v) = 1
    unfold prodFive
    rw [map_mul,map_mul,map_mul,map_mul,e 1,e 2,e 3,e 4]
    simpa only [pow_succ,pow_zero,one_mul] using
      five_of_surjective h q (QuotientGroup.mk'_surjective _) (q (v 0))
  · intro hg
    let v : Fin 5 → G := fun i => if i = 0 then g else 1
    refine ⟨v,allColumns h gen hk ht v ?_,?_⟩
    · intro i
      unfold v
      split
      · exact hg
      · exact (K G).one_mem
    · simp [prodFive,v]

theorem finite_iff_norms (h : Five G) (gen : closure ({a,u} : Set G) = ⊤)
    (hk : k = 2 ∨ k = 3) (ht : Twist a u k) :
    Finite G ↔ ∀ v ∈ columns a u, prodFive v = 1 := by
  have := (twist_normal_generator h gen k (marked ht)).2
  rw [finite_iff_K_eq_bot]
  constructor
  · intro f v hv
    have mem : prodFive v ∈ K G := by
      change prodFive v ∈ (K G : Set G)
      rw [← norms h gen hk ht]
      exact ⟨v,hv,rfl⟩
    rwa [f,Subgroup.mem_bot] at mem
  · intro f
    apply bot_unique
    intro g hg
    change g ∈ (K G : Set G) at hg
    rw [← norms h gen hk ht] at hg
    obtain ⟨v,hv,rfl⟩ := hg
    exact Subgroup.mem_bot.mpr (f v hv)

end Burnside5.Burnside.TwistCase
