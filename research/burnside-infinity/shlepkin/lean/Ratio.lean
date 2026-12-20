import Shlepkin

/-! Any three distinct positions in one row or column of the interleaving
array generate an infinite subgroup whenever the input pair does. The fixed
factor may be arbitrary. The only Burnside descent used is Single.adjacent. -/
namespace Burnside5.Burnside.Shlepkin.Ratio

open Subgroup
variable {G : Type*} [Group G]

def orbit (x y : G) (i : ℤ) := y^i * x * (y^i)⁻¹
def row (x y z : G) (i : ℤ) := z * (orbit x y i)⁻¹

private theorem smaller {H : Subgroup G} (f : Finite H) {u v : G}
    (hu : u ∈ H) (hv : v ∈ H) : Finite (closure ({u,v} : Set G)) := by
  have le : closure ({u,v} : Set G) ≤ H :=
    (closure_le _).mpr (Set.pair_subset_iff.mpr ⟨hu,hv⟩)
  exact Finite.of_injective _ (Subgroup.inclusion_injective le)

private theorem mod5 (h : Five G) (y : G) (n : ℤ) : y^(n % 5) = y^n := by
  have e : y^(5 : ℤ) = 1 := by exact_mod_cast h y
  calc
    _ = y^(n % 5 + 5 * (n / 5)) := by rw [zpow_add,zpow_mul,e,one_zpow,mul_one]
    _ = _ := by rw [Int.emod_add_mul_ediv]

private theorem recover (h : Five G) (y : G) {d : ℤ} (hd : d % 5 ≠ 0)
    {H : Subgroup G} (ht : y^d ∈ H) : y ∈ H := by
  have ex : ∃ n : ℤ, (d % 5 * n) % 5 = 1 := by
    have e : d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
    rcases e with e | e | e | e
    · exact ⟨1,by rw [e]; decide⟩
    · exact ⟨3,by rw [e]; decide⟩
    · exact ⟨2,by rw [e]; decide⟩
    · exact ⟨4,by rw [e]; decide⟩
  obtain ⟨n,hn⟩ := ex
  have v := H.zpow_mem ht n
  rw [← mod5 h y d,← zpow_mul,← mod5 h y (d % 5 * n),hn,zpow_one] at v
  exact v

/-- Two consecutive quotients of row entries suffice for descent. -/
theorem ratios (h : Five G) (x y z : G) (i d : ℤ) (hd : d % 5 ≠ 0)
    {H : Subgroup G} (f : Finite H)
    (r₀ : (row x y z i)⁻¹ * row x y z (i+d) ∈ H)
    (r₁ : (row x y z (i+d))⁻¹ * row x y z (i+d+d) ∈ H) :
    Finite (closure ({x,y} : Set G)) := by
  let t := y^d
  let u := orbit x y i
  let r := u * t * u⁻¹ * t⁻¹
  have step (j : ℤ) : orbit x y (j+d) = t * orbit x y j * t⁻¹ := by
    unfold orbit t
    rw [add_comm j d,zpow_add]
    group
  have mr : r ∈ H := by
    rw [show r = (row x y z i)⁻¹ * row x y z (i+d) by
      unfold row r u
      rw [step]
      group]
    exact r₀
  have ms : cj r t⁻¹ ∈ H := by
    rw [show cj r t⁻¹ = (row x y z (i+d))⁻¹ * row x y z (i+d+d) by
      unfold cj row r u
      rw [step (i+d),step i]
      group]
    exact r₁
  let L := closure ({r,t⁻¹} : Set G)
  have fL : Finite L := (Single.adjacent h r t⁻¹).mp (smaller f mr ms)
  have mt : t ∈ L := by
    have e : t⁻¹ ∈ L := subset_closure (by simp)
    exact (L.inv_mem_iff).mp e
  have mc : cj t u⁻¹ ∈ L := by
    rw [show cj t u⁻¹ = r * t by unfold cj r; group]
    exact L.mul_mem (subset_closure (by simp)) mt
  let K := closure ({t,u⁻¹} : Set G)
  have fK : Finite K := (Single.adjacent h t u⁻¹).mp (smaller fL mt mc)
  have my : y ∈ K := recover h y hd (subset_closure (by simp [t]))
  have mu : u ∈ K := (K.inv_mem_iff).mp (subset_closure (by simp))
  have mx : x ∈ K := by
    rw [show x = (y^i)⁻¹ * u * y^i by unfold u orbit; group]
    exact K.mul_mem (K.mul_mem (K.inv_mem (K.zpow_mem my _)) mu) (K.zpow_mem my _)
  exact smaller fK mx my

theorem progression (h : Five G) (x y z : G) (i d : ℤ) (hd : d % 5 ≠ 0)
    {H : Subgroup G} (f : Finite H) (a : row x y z i ∈ H)
    (b : row x y z (i+d) ∈ H) (c : row x y z (i+d+d) ∈ H) :
    Finite (closure ({x,y} : Set G)) :=
  ratios h x y z i d hd f (H.mul_mem (H.inv_mem a) b) (H.mul_mem (H.inv_mem b) c)

private theorem three :
    ∀ i j k : Fin 5, i ≠ j → j ≠ k → i ≠ k →
    (2*(j.val : ℤ)-i.val)%5 = k.val ∨
    (2*(i.val : ℤ)-j.val)%5 = k.val ∨
    (2*(k.val : ℤ)-i.val)%5 = j.val := by decide

private theorem residue (i : ℤ) : ∃ t : Fin 5, (t.val : ℤ) = i % 5 :=
  ⟨⟨(i % 5).toNat,by omega⟩,by simp; omega⟩

private theorem any_progression (i j k : ℤ)
    (ij : i % 5 ≠ j % 5) (jk : j % 5 ≠ k % 5) (ik : i % 5 ≠ k % 5) :
    (2*j-i)%5 = k%5 ∨ (2*i-j)%5 = k%5 ∨ (2*k-i)%5 = j%5 := by
  obtain ⟨a,ha⟩ := residue i
  obtain ⟨b,hb⟩ := residue j
  obtain ⟨c,hc⟩ := residue k
  have t := three a b c (by omega) (by omega) (by omega)
  rw [ha,hb,hc] at t
  omega

/-- All triples of distinct residues occur as three consecutive terms
of some arithmetic progression in F₅. -/
theorem descent (h : Five G) (x y z : G) (i j k : ℤ)
    (ij : i % 5 ≠ j % 5) (jk : j % 5 ≠ k % 5) (ik : i % 5 ≠ k % 5)
    {H : Subgroup G} (f : Finite H) (a : row x y z i ∈ H)
    (b : row x y z j ∈ H) (c : row x y z k ∈ H) :
    Finite (closure ({x,y} : Set G)) := by
  have go (r s t : ℤ) (rs : r % 5 ≠ s % 5) (e : (2*s-r)%5 = t%5)
      (u : row x y z r ∈ H) (v : row x y z s ∈ H) (w : row x y z t ∈ H) :
      Finite (closure ({x,y} : Set G)) := by
    apply progression h x y z r (s-r) (by omega) f u
    · rwa [show r+(s-r)=s by omega]
    · have eq : y^(r+(s-r)+(s-r)) = y^t := by
        rw [show r+(s-r)+(s-r) = 2*s-r by omega,← mod5 h y (2*s-r),e,mod5 h]
      unfold row orbit
      rw [eq]
      exact w
  rcases any_progression i j k ij jk ik with e | e | e
  · exact go i j k ij e a b c
  · exact go j i k (Ne.symm ij) e b a c
  · exact go i k j ik e a c b

theorem row_infinite (h : Five G) (x y z : G) (i j k : ℤ)
    (ij : i % 5 ≠ j % 5) (jk : j % 5 ≠ k % 5) (ik : i % 5 ≠ k % 5)
    (inf : Infinite (closure ({x,y} : Set G))) :
    Infinite (closure ({row x y z i, row x y z j, row x y z k} : Set G)) := by
  apply not_finite_iff_infinite.mp
  intro f
  apply not_finite_iff_infinite.mpr inf
  exact descent h x y z i j k ij jk ik f (subset_closure (by simp))
    (subset_closure (by simp)) (subset_closure (by simp))

theorem column_infinite (h : Five G) (x y z : G) (i j k : ℤ)
    (ij : i % 5 ≠ j % 5) (jk : j % 5 ≠ k % 5) (ik : i % 5 ≠ k % 5)
    (inf : Infinite (closure ({x,y} : Set G))) :
    Infinite (closure ({orbit x y i * z⁻¹, orbit x y j * z⁻¹, orbit x y k * z⁻¹} : Set G)) := by
  apply not_finite_iff_infinite.mp
  intro f
  apply not_finite_iff_infinite.mpr inf
  apply descent h x y z i j k ij jk ik f
  all_goals
    apply (Subgroup.inv_mem_iff _).mp
    rw [row,mul_inv_rev,inv_inv]
    exact subset_closure (by simp)

/-- The two neighboring pairs x,y and z,y are both infinite on an infinite
marking a,b. -/
theorem neighbors (h : Five G) (a b : G)
    (inf : Infinite (closure ({a,b} : Set G))) :
    Infinite (closure ({b, a*b*a⁻¹} : Set G)) ∧
    Infinite (closure ({a^2*b*(a^2)⁻¹, a*b*a⁻¹} : Set G)) := by
  let y := a*b*a⁻¹
  have e : y = cj b a⁻¹ := by unfold y cj; group
  have g : a^2*b*(a^2)⁻¹ = cj y a⁻¹ := by simp [y,cj,pow_two,mul_assoc]
  constructor
  · apply not_finite_iff_infinite.mp
    change ¬Finite (closure ({b,y} : Set G))
    rw [e, Single.adjacent h]
    intro f
    apply not_finite_iff_infinite.mpr inf
    exact smaller f ((Subgroup.inv_mem_iff _).mp (subset_closure (by simp)))
      (subset_closure (by simp))
  · apply not_finite_iff_infinite.mp
    rw [g,Set.pair_comm,Single.adjacent h]
    intro f
    let H := closure ({y,a⁻¹} : Set G)
    have ha : a ∈ H := (H.inv_mem_iff).mp (subset_closure (by simp))
    have hb : b ∈ H := by
      rw [show b = a⁻¹*y*a by unfold y; group]
      exact H.mul_mem (H.mul_mem (H.inv_mem ha) (subset_closure (by simp))) ha
    exact not_finite_iff_infinite.mpr inf (smaller f ha hb)

def entry (a b : G) (i j : ℤ) :=
  orbit (a^2*b*(a^2)⁻¹) (a*b*a⁻¹) i * (orbit b (a*b*a⁻¹) j)⁻¹

/-- Each row and each column of M has the stated property, for arbitrary
distinct positions modulo five. -/
theorem array_infinite (h : Five G) (a b : G)
    (inf : Infinite (closure ({a,b} : Set G)))
    (s i j k : ℤ) (ij : i % 5 ≠ j % 5) (jk : j % 5 ≠ k % 5) (ik : i % 5 ≠ k % 5) :
    Infinite (closure ({entry a b s i, entry a b s j, entry a b s k} : Set G)) ∧
    Infinite (closure ({entry a b i s, entry a b j s, entry a b k s} : Set G)) := by
  obtain ⟨l,r⟩ := neighbors h a b inf
  exact ⟨row_infinite h b (a*b*a⁻¹) (orbit (a^2*b*(a^2)⁻¹) (a*b*a⁻¹) s) i j k ij jk ik l,
    column_infinite h (a^2*b*(a^2)⁻¹) (a*b*a⁻¹) (orbit b (a*b*a⁻¹) s) i j k ij jk ik r⟩

#print axioms array_infinite
end Burnside5.Burnside.Shlepkin.Ratio
