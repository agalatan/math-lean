-- codex-2f29
import RootLabels

namespace Burnside5.Burnside.RootLabels
open Subgroup
variable {G P Q : Type} [Group G] [Group P] [Group Q]

def powRoot (x : G) : N G := ⟨x ^ 5, power x⟩

private def push (f : N G →* Q) (g : G) : N G →* Q :=
  f.comp (MulAut.conjNormal g).toMonoidHom

private theorem push_pow (f : N G →* Q) (g x : G) :
    push f g (powRoot x) = f (powRoot (g * x * g⁻¹)) := by
  apply congrArg f
  apply Subtype.ext
  change g * x ^ 5 * g⁻¹ = (g * x * g⁻¹) ^ 5
  exact map_pow (MulAut.conj g) x 5

private theorem push_eq (π : G →* P) (f : N G →* Q)
    (visible : ∀ a b, π a = π b → f (powRoot a) = f (powRoot b))
    (g h : G) (eq : π g = π h) (z : N G) : push f g z = push f h z := by
  let D := (push f g).eqLocus (push f h)
  have gen : N G ≤ D.map (N G).subtype := by
    refine (closure_le _).mpr ?_
    rintro _ ⟨a, _, rfl⟩
    refine ⟨powRoot a, ?_, rfl⟩
    change push f g (powRoot a) = push f h (powRoot a)
    rw [push_pow, push_pow]
    apply visible
    simp only [map_mul, map_inv, eq]
  obtain ⟨w, hw, e⟩ := gen z.property
  exact (show w = z from Subtype.ext e) ▸ hw

/-- Finite profiles of fifth-power products. No conjugation-invariance of
the original kernel is assumed. The label group need not be a 5-group. -/
theorem profile [Finite P] [Finite Q] (π : G →* P) (f : N G →* Q)
    (p : IsPGroup 5 Q) (H : Subgroup G) (gen : H ⊔ _root_.commutator G = ⊤)
    (visible : ∀ a b, π a = π b → f (powRoot a) = f (powRoot b)) (z : N G) :
    ∃ w : N G, (w : G) ∈ fifths H ∧ f w = f z := by
  classical
  choose r hr using π.rangeRestrict_surjective
  let F : N G →* (π.range → Q) :=
    MonoidHom.pi (f := fun _ : π.range => Q) (fun i => push f (r i))
  let K := F.ker.map (N G).subtype
  have eq (z : N G) : (z : G) ∈ K ↔ ∀ g, push f g z = 1 := by
    constructor
    · rintro ⟨w, hw, e⟩ g
      have m : F w = 1 := hw
      have j : π (r (π.rangeRestrict g)) = π g := congrArg Subtype.val (hr _)
      rw [← (show w = z from Subtype.ext e), ← push_eq π f visible _ _ j]
      exact congrFun m (π.rangeRestrict g)
    · intro a
      exact ⟨z, MonoidHom.mem_ker.mpr (funext fun i => a (r i)), rfl⟩
  have norm : K.Normal := by
    constructor
    rintro _ ⟨z,hz,rfl⟩ g
    apply (eq (MulAut.conjNormal g z)).mpr
    intro h
    change f (MulAut.conjNormal h (MulAut.conjNormal g z)) = 1
    rw [← MulAut.mul_apply, ← map_mul]
    exact (eq z).mp ⟨z,hz,rfl⟩ (h*g)
  have vk (a b : G) (e : π a = π b) : (a ^ 5)⁻¹ * b ^ 5 ∈ K := by
    apply (eq ((powRoot a)⁻¹ * powRoot b)).mpr
    intro g
    rw [map_mul, map_inv, push_pow, push_pow,
      visible _ (g*b*g⁻¹) (by simp only [map_mul,e]), inv_mul_cancel]
  have sub : K.subgroupOf (N G) = F.ker := by
    apply map_subtype_inj.mp
    rw [subgroupOf_map_subtype, inf_eq_left.mpr (show K ≤ N G from map_subtype_le _)]
  have p' : IsPGroup 5 (π.range → Q) := by
    obtain ⟨k, hk⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp p
    intro m
    exact ⟨k, funext fun i => hk (m i)⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (p'.to_subgroup F.range)
  have idx : K.relIndex (N G) = 5 ^ n := by
    change (K.subgroupOf (N G)).index = _
    rw [sub, index_ker, hn]
  obtain ⟨w,hw,k,hk,e⟩ := mem_sup_of_normal_right.mp (fill π H K gen vk n idx z.property)
  obtain ⟨a,ha,rfl⟩ := hk
  let t := z * a⁻¹
  have et : (t : G) = w := by
    change (z : G) * (a : G)⁻¹ = w
    rw [← e]
    exact mul_inv_cancel_right _ _
  refine ⟨t, et.symm ▸ hw, ?_⟩
  have m : f a = 1 := by
    have e₁ := (eq a).mp ⟨a,ha,rfl⟩ 1
    change f (MulAut.conjNormal (1 : G) a) = 1 at e₁
    simpa using e₁
  simp only [t, map_mul, map_inv, m, inv_one, mul_one]

#print axioms profile
end Burnside5.Burnside.RootLabels
