-- group-betti/GroupBetti/OrderBlocks.lean
import GroupBetti.OrderRegular

/-! # Exact deletion of identity blocks
The recursion is valid for arbitrary real functions on the group. It allows
a deterministic residual block without conditioning on a rare binomial event. -/
namespace GroupBetti.MW.Order
open Finset Real Overlap
open scoped Classical
noncomputable section

variable {G Ω Ξ : Type*} [Group G] [Fintype Ω] [Fintype Ξ]
    {μ : Law Ω} {ν : Law Ξ} {X : Ω → G} {Y : Ξ → G}
    {d : ℕ} {a : ℝ}

def avg (μ : Law Ω) (X : Ω → G) (n : ℕ) (f : G → ℝ) :=
  Visible.expect (μ.iid (Fin n)) (fun ω => f (endpt X n ω))

def mark (E : G → Prop) (x : G) : ℝ := if E x then 1 else 0

theorem avg_mark (μ : Law Ω) (X : Ω → G) (n : ℕ) (E : G → Prop) :
    avg μ X n (mark E) = (μ.iid (Fin n)).pr (fun ω => E (endpt X n ω)) := by
  simp only [avg,Visible.expect,mark,mul_ite,mul_one,mul_zero,Law.pr]

theorem avg_mono (μ : Law Ω) (X : Ω → G) (n : ℕ) {f g : G → ℝ} (h : ∀ x, f x ≤ g x) :
    avg μ X n f ≤ avg μ X n g :=
  sum_le_sum (fun _ _ => mul_le_mul_of_nonneg_left (h _) ((μ.iid _).pos _))

theorem avg_zero (μ : Law Ω) (X : Ω → G) (f : G → ℝ) : avg μ X 0 f = f 1 := by
  simp [avg,Visible.expect,Law.iid,walk,endpt]

theorem avg_const (μ : Law Ω) (X : Ω → G) (n : ℕ) (c : ℝ) :
    avg μ X n (fun _ => c) = c := by
  simp only [avg,Visible.expect,←sum_mul,Law.total,one_mul]

theorem avg_add (μ : Law Ω) (X : Ω → G) (n m : ℕ) (f : G → ℝ) :
    avg μ X (n+m) f = avg μ X n (fun x => avg μ X m (fun y => f (x*y))) := by
  let L := endpt X (n+m)
  let R (p : (Fin n → Ω) × (Fin m → Ω)) := endpt X n p.1 * endpt X m p.2
  let E := univ.image L ∪ univ.image R
  let M := joint (μ.iid (Fin n)) (μ.iid (Fin m))
  have h : avg μ X (n+m) f = Visible.expect M (fun p => f (R p)) := by
    rw [avg, Visible.expect_image _ L f E (fun ω => mem_union_left _ (mem_image_of_mem _ (mem_univ ω))),
      Visible.expect_image _ R f E (fun p => mem_union_right _ (mem_image_of_mem _ (mem_univ p)))]
    apply sum_congr rfl
    intro x _
    rw [split_walk μ X n m (fun y => y = x)]
  rw [h]
  simp only [M,Visible.expect,joint,Fintype.sum_prod_type,R,avg,mul_assoc,mul_sum]

theorem avg_one (μ : Law Ω) (X : Ω → G) (f : G → ℝ) :
    avg μ X 1 f = Visible.expect μ (fun x => f (X x)) := by
  let E := univ.image X
  have he (ω : Fin 1 → Ω) : endpt X 1 ω = X (ω 0) := by simp [endpt,walk]
  rw [avg,Visible.expect_image _ (endpt X 1) f E
    (fun ω => by rw [he]; exact mem_image_of_mem _ (mem_univ _)),
    Visible.expect_image _ X f E (fun x => mem_image_of_mem _ (mem_univ _))]
  apply sum_congr rfl
  intro z _
  simp only [he]
  rw [μ.marginal (0 : Fin 1) (fun x => X x = z)]

theorem avg_linear (μ : Law Ω) (X : Ω → G) (n : ℕ) (a b : ℝ) (f g : G → ℝ) :
    avg μ X n (fun x => a*f x + b*g x) = a*avg μ X n f + b*avg μ X n g := by
  simp only [avg,Visible.expect,mul_add,sum_add_distrib,mul_sum]
  simp only [mul_left_comm a,mul_left_comm b]

/-- Equality in law of a d-step endpoint and the lazy version of Y. -/
def Deleted (μ : Law Ω) (X : Ω → G) (ν : Law Ξ) (Y : Ξ → G) (d : ℕ) (a : ℝ) :=
  ∀ f : G → ℝ, avg μ X d f = a*f 1 + (1-a)*avg ν Y 1 f

def mixed (μ : Law Ω) (X : Ω → G) (ν : Law Ξ) (Y : Ξ → G) (j n : ℕ) (f : G → ℝ) :=
  avg ν Y j (fun y => avg μ X n (fun x => f (y*x)))

theorem mixed_zero (μ : Law Ω) (X : Ω → G) (ν : Law Ξ) (Y : Ξ → G) (n : ℕ)
    (f : G → ℝ) : mixed μ X ν Y 0 n f = avg μ X n f := by
  simp [mixed,avg_zero]

theorem mixed_comm (μ : Law Ω) (X : Ω → G) (ν : Law Ξ) (Y : Ξ → G) (j n : ℕ)
    (f : G → ℝ) : mixed μ X ν Y j n f =
    avg μ X n (fun x => avg ν Y j (fun y => f (y*x))) := by
  simp only [mixed,avg,Visible.expect,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro _ _
  apply sum_congr rfl
  intro _ _
  ring

theorem Deleted.recursion (hd : Deleted μ X ν Y d a) (j n : ℕ) (f : G → ℝ) :
    mixed μ X ν Y j (d+n) f =
      a*mixed μ X ν Y j n f + (1-a)*mixed μ X ν Y (j+1) n f := by
  have he (y : G) : avg μ X (d+n) (fun x => f (y*x)) =
      a * avg μ X n (fun x => f (y*x)) +
      (1-a) * avg ν Y 1 (fun z => avg μ X n (fun x => f (y*z*x))) := by
    rw [avg_add,hd]
    simp only [one_mul,mul_assoc]
  simp only [mixed,he,avg_linear]
  rw [avg_add ν Y j 1]

/-- Binomial integration of a sum of two geometrically decreasing envelopes.
The proof never divides by the probability of a particular block count. -/
theorem Deleted.envelope (hd : Deleted μ X ν Y d a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (s : ℕ) (f : G → ℝ) (D E q r : ℝ)
    (h : ∀ j, mixed μ X ν Y j s f ≤ D*q^j + E*r^j) (N : ℕ) :
    avg μ X (d*N+s) f ≤ D * (a+(1-a)*q)^N + E * (a+(1-a)*r)^N := by
  have he (j : ℕ) : mixed μ X ν Y j (d*N+s) f ≤
      D*q^j*(a+(1-a)*q)^N + E*r^j*(a+(1-a)*r)^N := by
    induction N generalizing j with
    | zero => simpa using h j
    | succ N ih =>
      rw [show d*(N+1)+s=d+(d*N+s) by ring,hd.recursion]
      apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih j) ha)
        (mul_le_mul_of_nonneg_left (ih (j+1)) (sub_nonneg.mpr ha')))
      apply le_of_eq
      ring
  simpa only [mixed_zero,pow_zero,mul_one] using he 0

end
end GroupBetti.MW.Order
