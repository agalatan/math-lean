-- codex-2f29. Every nontrivial quotient of the finite residual sees an infinite path.
import MorseResidual
namespace Burnside5.Burnside.Morse
open Free Subgroup Residual

/-- Prefix words in the two tiles of length 32. -/
def mark (v : List Bool) : B := ev (stage x y 5).1 (stage x y 5).2 v

private theorem eq_pow {D : Type} [Group D] (a b : D) (e : a = b) (w : List Bool) :
    ev a b w = a^w.length := by
  induction w with
  | nil => simp [ev]
  | cons i w ih =>
    change (if i then b else a) * ev a b w = _
    rw [ih,List.length_cons,pow_succ',← e,ite_self]

theorem aligned_mem (v : List Bool) (hv : 5 ∣ v.length) : mark v ∈ K B := by
  apply mem_K_iff_normal.mpr
  intro L _ _
  let q := QuotientGroup.mk' L
  have law := five_of_surjective five q (QuotientGroup.mk'_surjective L)
  apply (QuotientGroup.eq_one_iff _).mp
  change q (ev _ _ v) = 1
  have t := congrArg q (read x y v 5)
  rw [ev_map,read] at t
  rw [← t,eq_pow _ _ (finite_mark PC.step law _ _)]
  obtain ⟨k,hk⟩ := hv
  rw [hk,pow_mul,law,one_pow]

/-- These are exactly the multiples of 160 in the nested path, including the origin. -/
def path : Set (K B) :=
  {z | ∃ n v w, word n = v ++ w ∧ 5 ∣ v.length ∧ mark v = z.val}

private theorem short (k : ℕ) : {v : List Bool | v.length ≤ k}.Finite := by
  induction k with
  | zero =>
    exact (Set.finite_singleton []).subset (by intro v; simp)
  | succ k ih =>
    apply ((Set.finite_singleton []).union
      (((Set.finite_univ (α := Bool)).prod ih).image fun t => t.1 :: t.2)).subset
    rintro (_|⟨c,v⟩) h
    · exact Or.inl rfl
    · exact Or.inr ⟨(c,v),⟨Set.mem_univ _,Nat.le_of_succ_le_succ h⟩,rfl⟩

private theorem finite_of_image (D : Subgroup B) [D.Normal]
    (fin : ((QuotientGroup.mk' D ∘ (K B).subtype) '' path).Finite) :
    Finite (B ⧸ D) := by
  let q := QuotientGroup.mk' D
  let a := q (stage x y 5).1
  let b := q (stage x y 5).2
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective D
  have h := five_of_surjective five q sur
  have pm : (allPrefixes a b).Finite := by
    refine ((fin.prod (short 4)).image (fun t => t.1 * ev a b t.2)).subset ?_
    rintro z ⟨n,v,w,e,rfl⟩
    let j := v.length / 5 * 5
    let u := v.take j
    let r := v.drop j
    have split : u ++ r = v := List.take_append_drop ..
    have hu : 5 ∣ u.length := by
      rw [show u.length = min j v.length by simp [u],min_eq_left (show j ≤ v.length by unfold j;omega)]
      exact dvd_mul_left _ _
    have hr : r.length ≤ 4 := by simp only [r,List.length_drop,j];omega
    let p : K B := ⟨mark u,aligned_mem u hu⟩
    have hp : p ∈ path :=
      ⟨n,u,r++w,by rw [← List.append_assoc,split,e],hu,rfl⟩
    refine ⟨(q (mark u),r),⟨⟨p,hp,rfl⟩,hr⟩,?_⟩
    change q (ev _ _ u) * ev a b r = ev a b v
    rw [ev_map,← split,cat]
  have f := (prefix_criterion h a b).mp pm
  have t := congrArg q (read x y [false] 5)
  have s := congrArg q (read x y [true] 5)
  rw [ev_map,read] at t s
  simp only [ev,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    Bool.false_eq_true,ite_true,ite_false] at t s
  change Small (q _) (q _) at f
  rw [← t,← s] at f
  have g := descend h 5 f
  unfold Small at g
  rw [generated_of_surjective generated q sur] at g
  exact Finite.of_surjective (⊤ : Subgroup (B ⧸ D)).subtype
    (fun z => ⟨⟨z,mem_top z⟩,rfl⟩)

theorem path_survives (N : Subgroup (K B)) [N.Normal] (ne : N ≠ ⊤) :
    ((QuotientGroup.mk' N) '' path).Infinite := by
  have := restricted_bound.1
  let D := normalClosure ((K B).subtype '' (N : Set (K B)))
  let q := (QuotientGroup.mk' D).comp (K B).subtype
  have sub : N ≤ q.ker := by
    intro z hz
    exact MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff _).mpr
      (subset_normalClosure ⟨z,hz,rfl⟩))
  let p := QuotientGroup.lift N q sub
  intro fin
  have f : ((QuotientGroup.mk' D ∘ (K B).subtype) '' path).Finite := by
    apply (fin.image p).subset
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,⟨z,hz,rfl⟩,rfl⟩
  have full := (JI.ambient_iff_internal five (N : Set (K B))).mp (finite_of_image D f)
  apply ne
  exact top_unique (full.ge.trans (normalClosure_le_normal (show (N : Set (K B)) ⊆ N from le_rfl)))

#print axioms aligned_mem
#print axioms path_survives
end Burnside5.Burnside.Morse
