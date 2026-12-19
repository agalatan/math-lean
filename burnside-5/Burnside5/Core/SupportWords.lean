-- burnside-5/Burnside5/Core/SupportWords.lean
import Burnside5.Core.SupportDescent
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic

namespace Burnside5.Burnside.SupportDescent
open Finset
variable {G : Type*} [Group G]

abbrev Letter := Fin 5 × Bool

/-- All signed lists of at most the indicated length. -/
def words : ℕ → Finset (List Letter)
  | 0 => {[]}
  | n+1 => insert [] (((univ : Finset Letter) ×ˢ words n).image (fun p => p.1 :: p.2))

theorem word_count (d : ℕ) : (words (d+1)).card = 10 * (words d).card + 1 := by
  have inj : Function.Injective (fun p : Letter × List Letter => p.1 :: p.2) := by
    rintro ⟨a,w⟩ ⟨b,v⟩ eq
    simpa using eq
  have n : (univ : Finset Letter).card = 10 := by decide
  rw [words,card_insert_of_notMem (by simp),card_image_of_injective _ inj,card_product,n]

theorem mem_words (w : List Letter) (d : ℕ) : w ∈ words d ↔ w.length ≤ d := by
  induction d generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons l w => simp [words, ih]

def read (x y : G) : List Letter → G
  | [] => 1
  | (n,b)::w => cj (if b then x else x⁻¹) (y^n.val) * read x y w

private theorem join (x y : G) (v w : List Letter) :
    read x y (v ++ w) = read x y v * read x y w := by
  induction v with
  | nil => simp [read]
  | cons l v ih => simp [read,ih,mul_assoc]

private theorem inverse (x y : G) (v : List Letter) :
    ∃ w : List Letter, w.length = v.length ∧ read x y w = (read x y v)⁻¹ := by
  induction v with
  | nil => exact ⟨[],rfl,(inv_one.symm)⟩
  | cons l v ih =>
    obtain ⟨w,hw,e⟩ := ih
    obtain ⟨n,b⟩ := l
    refine ⟨w ++ [(n,!b)],by simp [hw],?_⟩
    rw [join,e]
    cases b <;> simp [read,cj,mul_assoc]

private theorem act {y : G} (h : y^5 = 1) (x : G) (v : List Letter) :
    ∃ w : List Letter, w.length = v.length ∧ read x y w = cj (read x y v) y := by
  induction v with
  | nil => exact ⟨[],rfl,by simp [cj,read]⟩
  | cons l v ih =>
    obtain ⟨w,hw,e⟩ := ih
    obtain ⟨n,b⟩ := l
    have step : ∃ t : Fin 5, y^t.val = y^n.val * y := by
      by_cases last : n.val + 1 = 5
      · exact ⟨0,by rw [← pow_succ,last,h]; exact pow_zero _⟩
      exact ⟨⟨n.val+1,by omega⟩,pow_succ y n.val⟩
    obtain ⟨t,ht⟩ := step
    refine ⟨(t,b)::w,by simp [hw],?_⟩
    rw [read,e,ht,read]
    unfold cj
    group

private theorem shift_cost {x y u : G} (a : Cost x y u 1) (n : ℕ) :
    Cost x y (cj u (y^n)) 1 := by
  induction n with
  | zero => simpa [cj] using a
  | succ n ih =>
    rw [show cj u (y^(n+1)) = cj (cj u (y^n)) y by rw [pow_succ]; unfold cj; group]
    exact ih.shift

theorem read_cost (x y : G) (w : List Letter) :
    Cost x y (read x y w) w.length := by
  induction w with
  | nil => exact .one
  | cons l w ih =>
    obtain ⟨n,b⟩ := l
    rw [read,List.length_cons,Nat.add_comm]
    exact .mul (shift_cost (by cases b; exact Cost.seed.inv; exact .seed) _) ih

theorem realize {x y z : G} (h : y^5 = 1) {d : ℕ} (a : Cost x y z d) :
    ∃ w ∈ words d, read x y w = z := by
  simp only [mem_words]
  induction a with
  | one => exact ⟨[],Nat.le_refl _,rfl⟩
  | seed => exact ⟨[(0,true)],Nat.le_refl _,by simp [read,cj]⟩
  | inv _ ih =>
    obtain ⟨v,hv,rfl⟩ := ih
    obtain ⟨w,hw,e⟩ := inverse x y v
    exact ⟨w,hw.le.trans hv,e⟩
  | shift _ ih =>
    obtain ⟨v,hv,rfl⟩ := ih
    obtain ⟨w,hw,e⟩ := act h x v
    exact ⟨w,hw.le.trans hv,e⟩
  | mul _ _ ih jh =>
    obtain ⟨v,hv,rfl⟩ := ih
    obtain ⟨w,hw,rfl⟩ := jh
    exact ⟨v ++ w,by rw [List.length_append]; exact Nat.add_le_add hv hw,join _ _ _ _⟩
  | weaken _ e ih =>
    obtain ⟨w,hw,rfl⟩ := ih
    exact ⟨w,hw.trans e,rfl⟩

private theorem map_read {H : Type*} [Group H] (q : G →* H) (x y : G) (w : List Letter) :
    q (read x y w) = read (q x) (q y) w := by
  induction w with
  | nil => exact map_one q
  | cons l w ih =>
    obtain ⟨n,b⟩ := l
    cases b <;> simp [read,cj,ih]

/-- A sufficiently small product that passes the long test has one
coordinate passing the short test at a (possibly different) first entry. -/
theorem localize {I : Type*} {H : I → Type*} [∀ i, Group (H i)]
    (q : ∀ i, G →* H i) (S : Finset I) {d k : ℕ} (hd : 0 < d)
    {x y : G} (h : y^5 = 1)
    (det : ∀ t : G, t ≠ 1 → ∃ i ∈ S, q i t ≠ 1)
    (nx : x ≠ 1) (test : Valid x y ((2*d)^k*d))
    (small : S.card*((words d).card-1)^k < (words d).card^k) :
    ∃ z, Cost x y z ((2*d)^k) ∧ ∃ i ∈ S, q i z ≠ 1 ∧ Valid (q i z) (q i y) d := by
  classical
  let T := S.filter fun i => q i x ≠ 1
  have keep (u : G) (n : ℕ) (a : Cost x y u n) (ne : u ≠ 1) : ∃ i ∈ T, q i u ≠ 1 := by
    obtain ⟨i,hi,e⟩ := det u ne
    exact ⟨i,mem_filter.mpr ⟨hi,fun b => e (a.kill (q i) b)⟩,e⟩
  have few := lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_filter_le S (fun i => q i x ≠ 1))) small
  have hw : (words d).Nonempty := ⟨[],(mem_words _ _).mpr (Nat.zero_le _)⟩
  obtain ⟨z,l,i,hi,nz,c⟩ := extract q T (words d) (fun w z => read z y w) hw hd
    (fun w b t => (read_cost t y w).weaken ((mem_words w d).mp b))
    keep (fun _ a => (mem_filter.mp a).2) nx test few
  refine ⟨z,l,i,(mem_filter.mp hi).1,nz,?_⟩
  intro u a nu
  have hy : (q i y)^5 = 1 := by rw [← map_pow,h,map_one]
  obtain ⟨w,hw,rfl⟩ := realize hy a
  rw [← map_read] at nu ⊢
  exact c w hw nu

end Burnside5.Burnside.SupportDescent
