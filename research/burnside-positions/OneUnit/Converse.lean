-- codex-2f29. The second coefficient forces centrality of the commutator.
import CentralUnit

namespace Burnside5.Burnside.TwoUnits
open CubeBase Free Subgroup
noncomputable section

private def IsCentralPair (u t : B) : Prop :=
  Commute (cm u t) u ∧ Commute (cm u t) t

private theorem fixed_cyclic (t d : B) (j : ℕ) (e : t*d*t⁻¹ = d^j) :
    Commute d t := by
  have p (i : ℕ) : t^i*d*(t^i)⁻¹ = d^(j^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        _ = t*(t^i*d*(t^i)⁻¹)*t⁻¹ := by rw [pow_succ']; group
        _ = _ := by rw [ih, ← conj_pow, e, ← pow_mul, ← pow_succ']
  have m (n : ℕ) : d^n = d^(n%5) := by
    calc
      _ = d^(n%5 + 5*(n/5)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,five,one_pow,mul_one]
  have z : j^5%5 = j%5 := by
    rw [Nat.pow_mod]
    have h := Nat.mod_lt j (show 0<5 by decide)
    generalize j%5 = n at h ⊢
    interval_cases n <;> decide
  have q := p 5
  rw [five,one_mul,inv_one,mul_one,m,z,← m] at q
  exact (mul_inv_eq_iff_eq_mul.mp (e.trans q.symm)).symm

private theorem recover (i k r : ℕ) (e : i*k=5*r+1) (a : B) :
    (a^i)^k=a := by
  rw [← pow_mul,e,pow_add,pow_mul,five,one_pow,one_mul,pow_one]

private theorem collision (u t : B) (C : Commute u (t*u*t⁻¹))
    (i k r : ℕ) (e : i*k=5*r+1)
    (w : t*u*t⁻¹*t^2 = (u^i)⁻¹*(u*t^2)*u^i) : IsCentralPair u t := by
  let b := t*u*t⁻¹
  let c := t*b*t⁻¹
  let d := u⁻¹*b
  have bc : Commute b c := C.conj t
  have l : c^i = u⁻¹ * (u^i * b) := by
    calc
      _ = t^2 * u^i * (t^2)⁻¹ := by unfold c b; rw [conj_pow,conj_pow,sq]; group
      _ = u⁻¹ * (u^i * ((u^i)⁻¹*(u*t^2)*u^i) * (t^2)⁻¹) := by group
      _ = _ := by rw [← w]; unfold b; group
  have conj : t*d*t⁻¹ = b⁻¹*c := by unfold d c b; group
  have s : (t*d*t⁻¹)^i = d^(4*i+1) := by
    have d4 : d^4 = d⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ,five]
    rw [conj,bc.inv_left.mul_pow,l,pow_add,pow_mul,d4,pow_one]
    have d' : d⁻¹ = b⁻¹*u := by unfold d; group
    rw [d',(show Commute b⁻¹ u from C.symm.inv_left).mul_pow]
    unfold d
    rw [((Commute.refl u).pow_left i).inv_right.symm.left_comm, mul_assoc (b⁻¹ ^ i)]
  have dt : Commute d t := by
    apply fixed_cyclic t d ((4*i+1)*k)
    rw [pow_mul,← s,recover _ _ _ e]
  have du : Commute d u := (Commute.refl u).inv_left.mul_left C.symm
  have cm_eq : cm u t = d⁻¹ := by
    calc
      _ = t⁻¹*d⁻¹*t := by unfold cm cj d b; group
      _ = _ := by rw [dt.inv_left.inv_right.symm.eq, mul_assoc, inv_mul_cancel, mul_one]
  unfold IsCentralPair
  rw [cm_eq]
  exact ⟨du.inv_left,dt.inv_left⟩

private def line (t : B) : A := 1 + f t + f t^2 + f t^3 + f t^4
private def delta (u t : B) : A := (f t-1)*f u*line t

variable {G : Type} [Group G] (φ : B →* G) (u t : B)
    (comm : Commute (φ u) (φ t))
    (sep : ∀ i j k l : ℕ, φ u ^ i * φ t ^ j = φ u ^ k * φ t ^ l →
      i % 5 = k % 5 ∧ j % 5 = l % 5)
include comm sep

open scoped Classical in
private theorem slice_two (v : B) (hv : φ v = φ u * φ t^2) :
    (delta u t).coeff v =
      (if t*u*t⁻¹*t^2 = v then 1 else 0) - (if u*t^2 = v then 1 else 0) := by
  have ct : φ (t*u*t⁻¹) = φ u := by
    rw [map_mul,map_mul,map_inv,comm.symm.eq,mul_inv_cancel_right]
  have proj (a : B) (ha : φ a = φ u) :
      (f a * line t).coeff v = if a*t^2 = v then 1 else 0 := by
    have ne (i : ℕ) (n : i % 5 ≠ 2) : a*t^i ≠ v := by
      intro e
      have l : φ u ^ 1 * φ t ^ i = φ u ^ 1 * φ t ^ 2 := by
        rw [pow_one,← ha,← map_pow,← map_mul,e,hv,ha]
      exact n (sep _ _ _ _ l).2
    have n0 : a ≠ v := by simpa only [pow_zero,mul_one] using ne 0 (by decide)
    have n1 : a*t ≠ v := by simpa only [pow_one] using ne 1 (by decide)
    simp only [line,mul_add,mul_one,← map_pow,← map_mul]
    simp only [MonoidAlgebra.coeff_add,Finsupp.add_apply,f,MonoidAlgebra.of_apply,
      MonoidAlgebra.coeff_single,Finsupp.single_apply,n0,n1,ne 3 (by decide),
      ne 4 (by decide),ite_false,add_zero,zero_add]
  have stable : f t * line t = line t := by
    have e : f t ^ 5 = 1 := by rw [← map_pow,five,map_one]
    have s : f t * line t = line t + (f t^5-1) := by unfold line; noncomm_ring
    rw [s,e,sub_self,add_zero]
  have ht : f t⁻¹ * line t = line t := by
    calc
      _ = f t⁻¹ * (f t * line t) := by rw [stable]
      _ = _ := by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  have form : delta u t = f (t*u*t⁻¹) * line t - f u * line t := by
    rw [delta,map_mul,map_mul,mul_assoc _ (f t⁻¹),ht,sub_mul,one_mul,sub_mul]
  rw [form,MonoidAlgebra.coeff_sub,Finsupp.sub_apply,proj _ ct,proj _ rfl]

omit comm sep in
private theorem pair_of_commute (e : Commute u t) : IsCentralPair u t := by
  have k : cm u t = 1 := by
    rw [cm, cj, mul_assoc t⁻¹, e.eq, inv_mul_cancel_left, inv_mul_cancel]
  unfold IsCentralPair
  rw [k]
  exact ⟨Commute.one_left _, Commute.one_left _⟩

private theorem zero_term (C : Commute u (t*u*t⁻¹)) (nc : ¬ IsCentralPair u t)
    (i j k r : ℕ) (e : i*k=5*r+1) (p : u^3=u^i*u^j) :
    (f u ^ i * delta u t * f u ^ j).coeff (u*t^2*u^3) = 0 := by
  classical
  let w := (u^i)⁻¹ * (u*t^2) * u^i
  have l : (u^i)⁻¹ * (u*t^2*u^3 * (u^j)⁻¹) = w := by unfold w; rw [p]; group
  have ew : φ w = φ u * φ t^2 := by
    unfold w
    have m := ((Commute.refl (φ u)).mul_right (comm.pow_right 2)).pow_left i
    rw [map_mul,map_mul,map_inv,map_mul,map_pow,map_pow,mul_assoc,← m.eq,inv_mul_cancel_left]
  have z : t*u*t⁻¹*t^2 ≠ w := fun m => nc (collision u t C i k r e m)
  have v : u*t^2 ≠ w := by
    intro m
    have a : Commute (u^i) (u*t^2) := by
      change u^i * (u*t^2) = u*t^2 * u^i
      calc
        _ = u^i * w := by rw [← m]
        _ = _ := by unfold w; group
    have b : Commute u (u*t^2) := by
      simpa only [recover _ _ _ e] using a.pow_left k
    have c : Commute u (t^2) := by
      change u*t^2 = t^2*u
      apply mul_left_cancel (a:=u)
      rw [b.eq, mul_assoc]
    exact nc (pair_of_commute u t
      (by simpa only [recover 2 3 1 (by decide)] using c.pow_right 3))
  rw [← map_pow,← map_pow]
  simp only [f,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_mul_single_apply,
    MonoidAlgebra.coeff_single_mul_apply,mul_one,one_mul,l]
  rw [slice_two φ u t comm sep w ew]
  simp [z,v]

theorem class_of_linear (C : Commute u (t*u*t⁻¹))
    (h : L (f u) ((f t-1)*f u*(1 + f t + f t^2 + f t^3 + f t^4)) = 0) :
    Commute (cm u t) u ∧ Commute (cm u t) t := by
  classical
  change IsCentralPair u t
  by_contra nc
  have w : t*u*t⁻¹*t^2 ≠ u*t^2 := by
    intro e
    have s := mul_inv_eq_iff_eq_mul.mp (mul_right_cancel e)
    exact nc (pair_of_commute u t s.symm)
  have f1 : (delta u t * f u^3).coeff (u*t^2*u^3) = -1 := by
    rw [← map_pow]
    simp only [f,MonoidAlgebra.of_apply,MonoidAlgebra.coeff_mul_single_apply,
      mul_one,mul_inv_cancel_right]
    rw [slice_two φ u t comm sep _ (by rw [map_mul,map_pow])]
    simp [w]
  have f2 := zero_term φ u t comm sep C nc 1 2 1 0 (by decide) (by rw [← pow_add])
  have f3 := zero_term φ u t comm sep C nc 2 1 3 1 (by decide) (by rw [← pow_add])
  have f4 := zero_term φ u t comm sep C nc 4 4 4 3 (by decide)
    (by rw [← pow_add,show (4:ℕ)+4 = 5+3 by decide,pow_add,five,one_mul])
  have f5 := zero_term φ u t comm sep C nc 3 0 2 1 (by decide) (by rw [← pow_add])
  simp only [pow_one,pow_zero,mul_one] at f2 f3 f5
  have q : (L (f u) (delta u t)).coeff (u*t^2*u^3) = -1 := by
    simp only [L,MonoidAlgebra.coeff_add,Finsupp.add_apply,f1,f2,f3,f4,f5,add_zero]
  change L (f u) (delta u t) = 0 at h
  rw [h,MonoidAlgebra.coeff_zero,Finsupp.zero_apply] at q
  exact (by decide : (0:ZMod 5) ≠ -1) q

#print axioms class_of_linear
end
end Burnside5.Burnside.TwoUnits
