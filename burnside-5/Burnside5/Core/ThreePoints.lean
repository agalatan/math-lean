-- Burnside5/Core/ThreePoints.lean
import Burnside5.Core.Base
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Group.Subgroup.Ker

namespace Burnside5

namespace Burnside.ThreePoints
variable {S G Q : Type*} [Group S] [Group G] [Group Q]
variable (f g : S →* G)

def Good (s : S) := Commute (f s) (g s)

private lemma reduce5 {a : S} (ha : a^5 = 1) (m : ℕ) :
    a^(m % 5) = a^m := by
  conv_rhs => rw [← Nat.mod_add_div m 5,pow_add,pow_mul,ha,one_pow,mul_one]

private lemma add5 {a : S} (ha : a^5 = 1) (i j : Fin 5) :
    a^(i+j).val = a^i.val * a^j.val := by rw [Fin.val_add,reduce5 ha,pow_add]

/-- Along an arithmetic progression, equality of L and R at three successive
points gives equality of two successive multiplicative differences. Each
difference sequence evolves by conjugation. Since the conjugators commute,
the next differences agree as well. -/
private lemma step {a : S} (ha : a^5 = 1) (ga : Good f g a) (t : S) (i j : Fin 5) :
    Good f g (a^i.val * t) → Good f g (a^(i+j).val * t) →
    Good f g (a^(i+j+j).val * t) → Good f g (a^(i+j+j+j).val * t) := by
  let L := fun k : Fin 5 => cj (f t) ((g a)^k.val)
  let R := fun k : Fin 5 => cj (g t) ((f a)^k.val) * f t * (g t)⁻¹
  have eq (k : Fin 5) : Good f g (a^k.val * t) ↔ L k = R k := by
    unfold Good
    rw [map_mul,map_mul,map_pow,map_pow]
    change _ * _ * (_ * _) = _ * _ * (_ * _) ↔ _
    have c := (Commute.pow_pow ga k.val k.val).eq
    have ll : (f a)^k.val * (g a)^k.val * L k * g t = (f a)^k.val * f t * ((g a)^k.val * g t) := by unfold L cj; group
    have rr : (f a)^k.val * (g a)^k.val * R k * g t = (g a)^k.val * g t * ((f a)^k.val * f t) := by rw [c]; unfold R cj; group
    rw [← ll,← rr,mul_right_cancel_iff,mul_left_cancel_iff]
  simp only [eq]
  let d := fun (F : Fin 5 → G) k => F (k+j) * (F k)⁻¹
  have dl (k : Fin 5) : d L (k+j) = cj (d L k) ((g a)^j.val) := by
    unfold d L cj
    rw [add5 (a:=g a) (by rw [← map_pow,ha,map_one]),add5 (a:=g a) (by rw [← map_pow,ha,map_one])]
    group
  have dr (k : Fin 5) : d R (k+j) = cj (d R k) ((f a)^j.val) := by
    unfold d R cj
    rw [add5 (a:=f a) (by rw [← map_pow,ha,map_one]),add5 (a:=f a) (by rw [← map_pow,ha,map_one])]
    group
  intro h0 h1 h2
  have e0 : d L i = d R i := by unfold d; rw [h0,h1]
  have e1 : d L (i+j) = d R (i+j) := by unfold d; rw [h1,h2]
  have e2 : d L (i+j+j) = d R (i+j+j) := by
    rw [dl,e1,dr i,dr,← e1,dl i,e0]
    unfold cj
    have c := (Commute.pow_pow ga j.val j.val).eq
    simp only [mul_assoc]
    rw [c,← mul_assoc,← mul_inv_rev,c,mul_inv_rev,mul_assoc]
  unfold d at e2
  rw [h2] at e2
  exact mul_right_cancel e2

set_option maxHeartbeats 1500000 in
private theorem ap (i j k : Fin 5) (d : i ≠ j) (e : i ≠ k) (p : j ≠ k) :
    i+(j-i)+(j-i) = k ∨ i+(k-i)+(k-i) = j ∨ j+(i-j)+(i-j) = k := by
  decide +revert

set_option maxHeartbeats 1500000 in
private theorem cycle (i h l : Fin 5) (e : i ≠ i+h) :
    l=i ∨ l=i+h ∨ l=i+h+h ∨ l=i+h+h+h ∨ l=i+h+h+h+h := by decide +revert

/-- Three good points in distinct residue classes force every point to be
good. No exponent assumption on the target or on the whole source is needed. -/
theorem three_good {a : S} (ha : a^5 = 1) (ga : Good f g a) (t : S)
    (i j k : Fin 5) (d : i ≠ j) (e : i ≠ k) (p : j ≠ k)
    (hi : Good f g (a^i.val*t)) (hj : Good f g (a^j.val*t)) (hk : Good f g (a^k.val*t))
    (l : Fin 5) : Good f g (a^l.val*t) := by
  have aux (r s u : Fin 5) (ne : r ≠ s) (h : r+(s-r)+(s-r)=u)
      (x : Good f g (a^r.val*t)) (y : Good f g (a^s.val*t))
      (z : Good f g (a^u.val*t)) : Good f g (a^l.val*t) := by
    have q : r+(s-r)=s := (by decide : ∀ i j : Fin 5, i+(j-i)=j) r s
    have ne' : r ≠ r+(s-r) := by rw [q]; exact ne
    rw [← q] at y
    rw [← h] at z
    have w := step f g ha ga t r (s-r) x y z
    have v := step f g ha ga t (r+(s-r)) (s-r) y z w
    rcases cycle r (s-r) l ne' with H|H|H|H|H <;> rw [H] <;> assumption
  rcases ap i j k d e p with h|h|h
  · exact aux i j k d h hi hj hk
  · exact aux i k j e h hi hk hj
  · exact aux j i k d.symm h hj hi hk

theorem two_bad {a : S} (ha : a^5 = 1) (ga : Good f g a) (t : S) (bad : ¬ Good f g t) :
    ∃ i j : Fin 5, i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧
      ¬ Good f g (a^i.val*t) ∧ ¬ Good f g (a^j.val*t) := by
  let P (i : Fin 5) := Good f g (a^i.val*t)
  have no3 (i j k : Fin 5) (d : i ≠ j) (e : i ≠ k) (p : j ≠ k)
      (x : P i) (y : P j) (z : P k) : False := by
    have H := three_good f g ha ga t i j k d e p x y z 0
    exact bad (by simpa using H)
  by_cases h1 : P 1
  · by_cases h2 : P 2
    · exact ⟨3,4,by decide,by decide,by decide,
        no3 1 2 3 (by decide) (by decide) (by decide) h1 h2,
        no3 1 2 4 (by decide) (by decide) (by decide) h1 h2⟩
    by_cases h3 : P 3
    · exact ⟨2,4,by decide,by decide,by decide,h2,
        no3 1 3 4 (by decide) (by decide) (by decide) h1 h3⟩
    exact ⟨2,3,by decide,by decide,by decide,h2,h3⟩
  by_cases h2 : P 2
  · by_cases h3 : P 3
    · exact ⟨1,4,by decide,by decide,by decide,h1,
        no3 2 3 4 (by decide) (by decide) (by decide) h2 h3⟩
    exact ⟨1,3,by decide,by decide,by decide,h1,h3⟩
  exact ⟨1,2,by decide,by decide,by decide,h1,h2⟩

private theorem residue_inverse (i : Fin 5) (hi : i ≠ 0) : ∃ n : Fin 5, n*i = 1 := by
  decide +revert

private theorem extract (h : Five S) (q : S →* Q) (t a : S) (ht : q t = 1)
    (i : Fin 5) (hi : i ≠ 0) (bad : ¬ Good f g (a^i.val*t)) :
    ∃ b : S, q b = q a ∧ ¬ Good f g b ∧ b^i.val = a^i.val*t := by
  obtain ⟨n,hn⟩ := residue_inverse i hi
  have inv (s : S) : (s^n.val)^i.val=s := by
    rw [← pow_mul,← reduce5 (h s),← Fin.val_mul,hn]
    simp
  let b := (a^i.val*t)^n.val
  have eb : b^i.val = a^i.val*t := inv _
  refine ⟨b,?_,?_,eb⟩
  · unfold b
    rw [map_pow,map_mul,ht,mul_one,← map_pow,← pow_mul,Nat.mul_comm,pow_mul,inv]
  · intro gb
    apply bad
    rw [← eb]
    unfold Good
    rw [map_pow f b i.val,map_pow g b i.val]
    exact Commute.pow_pow gb _ _

private theorem order_pair (i j : Fin 5) (ne : i ≠ j) :
    i=j+1 ∨ i=j+3 ∨ j=i+1 ∨ j=i+3 := by decide +revert

/-- If the kernel contains a bad element then every a in a fiber of q
is a product of at most four powers of bad elements in that same fiber.
The product even has the form (b^m * c^n)^d with d = 1 or 2. -/
theorem four_powers (h : Five S) (q : S →* Q) (t : S) (ht : q t = 1)
    (bad : ¬ Good f g t) (a : S) :
    ∃ b c : S, q b = q a ∧ q c = q a ∧ ¬ Good f g b ∧ ¬ Good f g c ∧
      ∃ m n d : ℕ, (d=1 ∨ d=2) ∧ a = (b^m * c^n)^d := by
  by_cases ga : Good f g a
  swap
  · exact ⟨a,a,rfl,rfl,ga,ga,1,0,1,Or.inl rfl,by simp⟩
  obtain ⟨i,j,hi,hj,ne,bi,bj⟩ := two_bad f g (h a) ga t bad
  obtain ⟨b,qb,nb,eb⟩ := extract f g h q t a ht i hi bi
  obtain ⟨c,qc,nc,ec⟩ := extract f g h q t a ht j hj bj
  have aux {i j : Fin 5} {b c : S} (eb : b^i.val = a^i.val*t) (ec : c^j.val = a^j.val*t)
      (r : i=j+1 ∨ i=j+3) : ∃ m n d : ℕ, (d=1 ∨ d=2) ∧ a = (b^m * c^n)^d := by
    have E (k : Fin 5) (hk : i=j+k) : b^i.val * c^(j.val*4) = a^k.val := by
      have u : (c^j.val)^4 = (c^j.val)⁻¹ := by
        apply mul_right_cancel (b:=c^j.val)
        rw [← pow_succ,h,inv_mul_cancel]
      rw [pow_mul,u,eb,ec,hk,add5 (h a), (Commute.refl a).pow_pow j.val k.val |>.eq]
      group
    rcases r with r|r
    · exact ⟨i.val,j.val*4,1,Or.inl rfl,by rw [E 1 r]; simp⟩
    · refine ⟨i.val,j.val*4,2,Or.inr rfl,?_⟩
      rw [E 3 r,← pow_mul,← reduce5 (h a)]
      exact (pow_one a).symm
  rcases order_pair i j ne with r|r|r|r
  · exact ⟨b,c,qb,qc,nb,nc,aux eb ec (.inl r)⟩
  · exact ⟨b,c,qb,qc,nb,nc,aux eb ec (.inr r)⟩
  · exact ⟨c,b,qc,qb,nc,nb,aux ec eb (.inl r)⟩
  · exact ⟨c,b,qc,qb,nc,nb,aux ec eb (.inr r)⟩

theorem fiber_to_kernel (h : Five S) (q : S →* Q) (a : S)
    (all : ∀ b : S, q b = q a → Good f g b) (t : S) (ht : q t = 1) : Good f g t := by
  by_contra bad
  obtain ⟨b,_,e,_,nb,_⟩ := four_powers f g h q t ht bad a
  exact nb (all b e)

open Subgroup

/-- Bad elements of one fiber generate the subgroup generated by that fiber,
provided the kernel contains a bad element. -/
theorem generate (h : Five S) (q : S →* Q) (t : S) (ht : q t = 1)
    (bad : ¬ Good f g t) (a : S) :
    closure {b : S | q b = q a ∧ ¬ Good f g b} =
      closure (insert a (q.ker : Set S)) := by
  let D := {b : S | q b = q a ∧ ¬ Good f g b}
  let U := closure (insert a (q.ker : Set S))
  have ha : a ∈ U := subset_closure (Set.mem_insert _ _)
  apply le_antisymm
  · apply (closure_le _).mpr
    intro b hb
    have e : q b = q a := hb.1
    have hker : a⁻¹*b ∈ q.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]
    have hm : a⁻¹*b ∈ U := subset_closure (Set.mem_insert_of_mem _ hker)
    simpa using U.mul_mem ha hm
  · have all (x : S) (e : q x = q a) : x ∈ closure D := by
      obtain ⟨b,c,hb,hc,nb,nc,m,n,d,_,eq⟩ := four_powers f g h q t ht bad x
      have pb : b ∈ closure D := subset_closure (show b ∈ D from ⟨hb.trans e,nb⟩)
      have pc : c ∈ closure D := subset_closure (show c ∈ D from ⟨hc.trans e,nc⟩)
      rw [eq]
      exact pow_mem (mul_mem (pow_mem pb m) (pow_mem pc n)) d
    apply (closure_le _).mpr
    intro b hb
    rcases Set.mem_insert_iff.mp hb with rfl|hb
    · exact all _ rfl
    have eq : q b = 1 := MonoidHom.mem_ker.mp hb
    have p := all (a*b) (by rw [map_mul,eq,mul_one])
    simpa using (closure D).mul_mem ((closure D).inv_mem (all a rfl)) p

end Burnside.ThreePoints

end Burnside5
