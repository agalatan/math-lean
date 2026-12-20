-- codex-2f29, #164. Noncommutative edge elimination over a two-generator quotient.
import TwistTwoResidualAndQuotients

namespace Fifth.Grid
open Subgroup

variable {G Q : Type} [Group G] [Group Q]

/-- Difference of the two vertex lifts at the edge q. -/
def edge (sx sy : Q → G) (q : Q) : G := sx q * (sy q)⁻¹

/-- Syllables first use y, then x. -/
def eval (x y : G) (l : List (ℕ × ℕ)) : G :=
  (l.map fun r ↦ y ^ r.1 * x ^ r.2).prod

/-- Edge labels in traversal order. The endpoint is not repeated. -/
def walk (u v q : Q) : List (ℕ × ℕ) → List Q
  | [] => []
  | (m,n) :: l => q :: q * v^m :: walk u v (q * v^m * u^n) l

variable {φ : G →* Q} {x y : G} {sx sy : Q → G} {H : Subgroup G}

private theorem step_pow {s : Q → G} {a : G} {b : Q} (h : ∀ q, s (q*b) = s q*a)
    (q : Q) (m : ℕ) : s (q*b^m) = s q*a^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,pow_succ,← mul_assoc,h,ih,mul_assoc]

/-- A path telescopes even when neither the target group nor H is abelian. -/
theorem telescope (hx : ∀ q, sx (q * φ x) = sx q * x)
    (hy : ∀ q, sy (q * φ y) = sy q * y) (q : Q) (l : List (ℕ × ℕ)) :
    ((walk (φ x) (φ y) q l).map (edge sx sy)).alternatingProd =
      sx q * eval x y l * (sx (q * φ (eval x y l)))⁻¹ := by
  induction l generalizing q with
  | nil => simp [walk,eval]
  | cons a l ih =>
    obtain ⟨m,n⟩ := a
    have e : eval x y ((m,n)::l) = y^m * x^n * eval x y l := rfl
    rw [walk,List.map_cons,List.map_cons,List.alternatingProd_cons_cons',ih,e,
      map_mul,map_mul,map_pow,map_pow]
    unfold edge
    rw [step_pow hy,step_pow hx]
    simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]

omit [Group Q] in
private theorem all_mem {f : Q → G} {l : List Q} (h : ∀ a ∈ l, f a ∈ H) :
    (l.map f).alternatingProd ∈ H := by
  match l with
  | [] => exact H.one_mem
  | [a] => exact h a (by simp)
  | a::b::l =>
    rw [List.map_cons,List.map_cons,List.alternatingProd_cons_cons']
    apply H.mul_mem (H.mul_mem (h a (by simp)) (H.inv_mem (h b (by simp))))
    exact all_mem (fun z hz ↦ h z (by simp [hz]))

omit [Group Q] in
private theorem solve [DecidableEq Q] {f : Q → G} {p : Q} {l : List Q}
    (h : (l.map f).alternatingProd ∈ H) (once : l.count p = 1)
    (rest : ∀ a ∈ l, a ≠ p → f a ∈ H) : f p ∈ H := by
  match l with
  | [] => simp at once
  | [a] =>
    by_cases e : a = p
    · subst a; exact h
    · rw [List.count_cons_of_ne e] at once; simp at once
  | a::b::l =>
    rw [List.map_cons,List.map_cons,List.alternatingProd_cons_cons'] at h
    by_cases e : a = p
    · subst a
      rw [List.count_cons_self,Nat.add_left_inj] at once
      have miss := List.count_eq_zero.mp once
      rw [List.mem_cons,not_or] at miss
      have t : (l.map f).alternatingProd ∈ H :=
        all_mem (fun z hz ↦ rest z (by simp [hz]) (fun r ↦ miss.2 (r ▸ hz)))
      have u := rest b (by simp) (Ne.symm miss.1)
      exact (H.mul_mem_cancel_right (H.inv_mem u)).mp ((H.mul_mem_cancel_right t).mp h)
    rw [List.count_cons_of_ne e] at once
    have u := rest a (by simp) e
    by_cases d : b = p
    · subst b
      rw [List.count_cons_self,Nat.add_left_inj] at once
      have miss := List.count_eq_zero.mp once
      have t : (l.map f).alternatingProd ∈ H :=
        all_mem (fun z hz ↦ rest z (by simp [hz]) (fun r ↦ miss (r ▸ hz)))
      exact H.inv_mem_iff.mp ((H.mul_mem_cancel_left u).mp ((H.mul_mem_cancel_right t).mp h))
    rw [List.count_cons_of_ne d] at once
    have v := rest b (by simp) d
    exact solve ((H.mul_mem_cancel_left (H.mul_mem u (H.inv_mem v))).mp h) once
      (fun z hz ↦ rest z (by simp [hz]))

/-- One unknown edge on a relation loop can be eliminated, with its sign respected. -/
theorem force [DecidableEq Q] (hx : ∀ q, sx (q * φ x) = sx q * x)
    (hy : ∀ q, sy (q * φ y) = sy q * y) {q p : Q} {l : List (ℕ × ℕ)}
    (loop : φ (eval x y l) = 1) (rel : sx q * eval x y l * (sx q)⁻¹ ∈ H)
    (once : (walk (φ x) (φ y) q l).count p = 1)
    (rest : ∀ a ∈ walk (φ x) (φ y) q l, a ≠ p → edge sx sy a ∈ H) :
    edge sx sy p ∈ H := by
  apply solve _ once rest
  rwa [telescope hx hy,loop,mul_one]

/-- If every edge belongs to H, H contains the entire kernel as an ordinary subgroup. -/
theorem ker_le (gen : closure ({x,y} : Set G) = ⊤) (sx1 : sx 1 = 1)
    (hx : ∀ q, sx (q * φ x) = sx q * x) (hy : ∀ q, sy (q * φ y) = sy q * y)
    (all : ∀ q, edge sx sy q ∈ H) : φ.ker ≤ H := by
  have tower (g : G) (hg : g ∈ closure ({x,y} : Set G)) :
      ∀ q, sx q * g * (sx (q * φ g))⁻¹ ∈ H := by
    induction hg using Subgroup.closure_induction with
    | mem a ha =>
      intro q
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · rw [hx,mul_inv_cancel]; exact H.one_mem
      · rw [Set.mem_singleton_iff.mp ha]
        have e := H.mul_mem (all q) (H.inv_mem (all (q * φ y)))
        unfold edge at e
        rw [hy] at e
        simpa only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using e
    | one => intro q; simp
    | mul a b _ _ ha hb =>
      intro q
      have e := H.mul_mem (ha q) (hb (q * φ a))
      simpa only [map_mul,mul_assoc,inv_mul_cancel_left] using e
    | inv a _ ha =>
      intro q
      have e := H.inv_mem (ha (q * (φ a)⁻¹))
      simpa only [map_inv,inv_mul_cancel,mul_one,mul_inv_rev,inv_inv,mul_assoc] using e
  intro g hg
  have t := tower g (by rw [gen]; exact mem_top _) 1
  simpa only [MonoidHom.mem_ker.mp hg,sx1,one_mul,inv_one,mul_one] using t

#print axioms telescope
#print axioms force
#print axioms ker_le
end Fifth.Grid
