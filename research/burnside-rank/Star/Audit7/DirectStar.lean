import Audit7.Overlap

/-! A direct comparison with the first Star pair using two products of partners. -/
namespace Wheel125.DirectStar
open BurnsideFrontier Subgroup Wheel125.One Wheel125.Polygon Wheel125.Ordinary
variable {G : Type*} [Group G]

def turn (q t : G) := t⁻¹ * q * t
def block (q t : G) := turn q t * turn (turn q t) t * turn q t
def center (q t : G) := turn q t * q⁻¹ * turn q t⁻¹

theorem norm (h : IsExponentFive G) (q t : G) :
    q * turn q t * turn (turn q t) t * turn (turn q t⁻¹) t⁻¹ * turn q t⁻¹ = 1 := by
  calc
    _ = (q * t⁻¹)^3 * t^5 * (q * t⁻¹)^2 := by
      unfold turn; simp only [pow_succ,pow_zero]; group
    _ = 1 := by rw [h t,mul_one,← pow_add]; exact h _

theorem twoBlocks (h : IsExponentFive G) (q t : G) :
    block q (q⁻¹ * t) * block q (q * t⁻¹) = center q t := by
  calc
    _ = turn q t * q⁻¹ *
        (q * turn q t * turn (turn q t) t * turn (turn q t⁻¹) t⁻¹ * turn q t⁻¹) *
        turn q t⁻¹ := by unfold block turn; group
    _ = center q t := by rw [norm h,mul_one]; rfl

theorem centerBracket (q t : G) : q⁻¹ * center q t = comm (turn t q) t⁻¹ := by
  unfold center turn One.comm
  group

theorem step (q t : G) : (center q t)⁻¹ * center q (q * t) = comm (turn q t⁻¹) q⁻¹ := by
  unfold center turn One.comm
  group

private theorem starMap (h : IsExponentFive G) (q t : G) :
    let b := turn q t
    let e := turn q t⁻¹
    e * V (t^3) b 0 * e⁻¹ = q⁻¹ * (block q t)⁻¹ ∧
    e * V (t^3) b 1 * e⁻¹ = (block q t)⁻¹ * q⁻¹ := by
  intro b e
  have l : t^3*b*(t^3)⁻¹ = turn (turn q t⁻¹) t⁻¹ := by
    unfold b turn; simp only [pow_succ,pow_zero]; group
  have r : (t^3)⁻¹*b*t^3 = e := by
    have m : t^4 = t⁻¹ := by apply eq_inv_of_mul_eq_one_left; rw [← pow_succ]; exact h _
    calc
      _ = turn q (t^4) := by unfold b turn;group
      _ = e := by rw [m]
  have n := norm h q t
  have nr := norm h q t⁻¹
  rw [inv_inv] at nr
  have f : q * e * turn (turn q t⁻¹) t⁻¹ * turn (turn q t) t * b = 1 := nr
  have g : q * b * turn (turn q t) t * turn (turn q t⁻¹) t⁻¹ * e = 1 := n
  rw [literal h,literal h,l,r]
  simp only [Nat.zero_add,pow_zero,pow_one,one_mul,inv_one]
  constructor
  · have aux : e * turn (turn q t⁻¹) t⁻¹ = q⁻¹ * (turn (turn q t) t * b)⁻¹ := by
      calc
        _ = q⁻¹ * (q * e * turn (turn q t⁻¹) t⁻¹ * turn (turn q t) t * b) *
            (turn (turn q t) t * b)⁻¹ := by group
        _ = _ := by rw [f,mul_one]
    change e * (turn (turn q t⁻¹) t⁻¹ * b⁻¹ * e) * e⁻¹ =
      q⁻¹ * (b * turn (turn q t) t * b)⁻¹
    rw [← mul_assoc,← mul_assoc,aux]
    group
  · have aux : turn (turn q t⁻¹) t⁻¹ * e = (q*b*turn (turn q t) t)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      simpa only [mul_assoc] using g
    change e * (e⁻¹ * b⁻¹ * turn (turn q t⁻¹) t⁻¹ * (b*b⁻¹) * e^(1+1)) * e⁻¹ =
      (b * turn (turn q t) t * b)⁻¹ * q⁻¹
    calc
      _ = b⁻¹ * (turn (turn q t⁻¹) t⁻¹ * e) := by group
      _ = _ := by rw [aux];group


theorem map_pair {u w : B} (f : B →* G) (h : Finite (pair u w)) :
    Finite (pair (f u) (f w)) := by
  unfold pair
  rw [← Set.image_pair,← MonoidHom.map_closure]
  exact Finite.of_surjective _ (fun z ↦ by
    obtain ⟨z,l,m,rfl⟩ := z
    exact ⟨(⟨l,m⟩ : ↥(pair u w)),rfl⟩ : Function.Surjective
      (fun z : ↥(pair u w) ↦
        (⟨f z,Subgroup.mem_map.mpr ⟨z,z.property,rfl⟩⟩ : ↥((pair u w).map f))))

theorem block_pair (h : IsExponentFive G) (q t : G) (l : Finite (pair (v 0) (v 1))) :
    Finite (pair q (block q t)) := by
  let c := turn q t⁻¹
  let p := turn q t
  let r := q⁻¹ * (block q t)⁻¹
  let f := (MulAut.conj c).toMonoidHom.comp (burnside25Lift h (t^3) p)
  have vf (j : ℕ) : f (v j) = c * V (t^3) p j * c⁻¹ := by
    change c * (burnside25Lift h (t^3) p (v j)) * c⁻¹ = _
    simp only [v,
      literal h,literal burnside25_exponent_five,map_mul,map_inv,map_pow,x,y,burnside25Lift_a,
      burnside25Lift_b]
  have i := map_pair f l
  obtain ⟨e0,e1⟩ := starMap h q t
  have g : (block q t)⁻¹ * q⁻¹ = (q⁻¹)⁻¹ * r * q⁻¹ := by unfold r;group
  rw [vf,vf,e0,e1,g] at i
  have ft : Finite (pair r q⁻¹) := (exponent_five_adjacent_finite_iff h r q⁻¹).mp i
  obtain ⟨a,b⟩ := genpair r q⁻¹
  have eq : pair q (block q t) ≤ pair r q⁻¹ := by
    apply pair_le
    · exact inv_mem_iff.mp b
    · rw [show block q t = r⁻¹ * q⁻¹ by unfold r; group]
      exact (pair r _).mul_mem ((pair r _).inv_mem a) b
  exact Finite.of_injective _ (Subgroup.inclusion_injective eq)

/-- A fixed first mark suffices. -/
def Closed (q : G) : Prop :=
  ∀ s t : G, Finite (pair q s) → Finite (pair q t) → Finite (pair q (s⁻¹*t))

private theorem inverse (q t : G) (l : Finite (pair q t)) : Finite (pair q t⁻¹) := by
  obtain ⟨i,j⟩ := genpair q t
  exact Finite.of_injective _ (Subgroup.inclusion_injective (pair_le i ((pair q t).inv_mem j)))

theorem from_center (h : IsExponentFive G) (q t : G)
    (l : Finite (pair q ((center q t)⁻¹ * center q (q*t)))) : Finite (pair q t) := by
  rw [step,flipPair] at l
  let e := turn q t⁻¹
  have k : Finite (pair e q⁻¹) := (reducePair h e q⁻¹).mp (inverse _ _ l)
  have j := inverse _ _ k
  rw [inv_inv,flipPair] at j
  have r := inverse _ _ ((exponent_five_adjacent_finite_iff h q t⁻¹).mp j)
  rwa [inv_inv] at r

theorem finite_if_closed (h : IsExponentFive G) (q t : G) (c : Closed q)
    (l : Finite (pair (v 0) (v 1))) : Finite (pair q t) := by
  have centerFin (s : G) : Finite (pair q (center q s)) := by
    have j := c _ _ (inverse _ _ (block_pair h q (q⁻¹*s) l)) (block_pair h q (q*s⁻¹) l)
    rwa [inv_inv,twoBlocks h] at j
  exact from_center h q t (c _ _ (centerFin t) (centerFin (q*t)))

theorem ordinary (c : Closed x) (l : Finite (pair (v 0) (v 1))) : Finite B := by
  have i : Finite (closure ({x,y} : Set B)) := finite_if_closed burnside25_exponent_five x y c l
  rw [burnside25_closure_ab] at i
  exact Finite.of_surjective (⊤ : Subgroup B).subtype (fun g ↦ ⟨⟨g,mem_top g⟩,rfl⟩)

theorem ordinary_word (c : Closed x) (l : U = 1) : Finite B := ordinary c (firstPair_of_word l)

/-- Only two fixed multiplication implications are required at the free marks. -/
def first : Prop :=
  Finite (pair x (block x (x⁻¹*y))) → Finite (pair x (block x (x*y⁻¹))) →
  Finite (pair x (block x (x⁻¹*y)*block x (x*y⁻¹)))

def second : Prop :=
  Finite (pair x (center x y)) → Finite (pair x (center x (x*y))) →
  Finite (pair x ((center x y)⁻¹*center x (x*y)))

theorem one (s : second) (j : Finite (pair x (center x y))) : Finite B := by
  have k := map_pair (burnside25Lift burnside25_exponent_five x (x*y)) j
  have d : Finite (pair x (center x (x*y))) := by
    simpa only [center,turn,map_mul,map_inv,x,y,burnside25Lift_a,burnside25Lift_b] using k
  have i : Finite (closure ({x,y} : Set B)) := from_center burnside25_exponent_five x y (s j d)
  rw [burnside25_closure_ab] at i
  exact Finite.of_surjective (⊤ : Subgroup B).subtype (fun g ↦ ⟨⟨g,mem_top g⟩,rfl⟩)

theorem two (f : first) (s : second) (l : Finite (pair (v 0) (v 1))) : Finite B := by
  have j := f (block_pair burnside25_exponent_five x _ l)
    (block_pair burnside25_exponent_five x _ l)
  rw [twoBlocks burnside25_exponent_five] at j
  exact one s j

theorem base_mark (s : second) (j : Finite (pair y (v 0))) : Finite B := by
  apply one s
  have k := map_pair (burnside25Lift burnside25_exponent_five y⁻¹ x) j
  simpa only [v,literal burnside25_exponent_five,center,turn,map_mul,map_inv,map_pow,
    x,y,burnside25Lift_a,burnside25Lift_b,inv_inv,Nat.zero_add,pow_zero,pow_one,
    inv_one,one_mul] using k

#print axioms base_mark
#print axioms centerBracket
#print axioms one
#print axioms block_pair
#print axioms ordinary
#print axioms ordinary_word
#print axioms two
end Wheel125.DirectStar
